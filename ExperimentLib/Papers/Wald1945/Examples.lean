module

public import ExperimentLib.Papers.Wald1945.Model
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Wald (1945): the binomial and normal examples

The exact computations behind Wald's binomial and normal examples ([wald1945] §3.5, §4.2,
§4.4, §5.2, §5.4 and §6.1).

## Main results

* `bernoulli_lintegral_exp`, `bernoulli_lintegral_exp_one`: the moment generating function of
  the binomial `z`, and its root `h = 1` under `H₀` (the hypothesis of `oc_identity`).
* `bernoulliLLR_pos_iff`: for `p₁ > p₀`, `z > 0` exactly on a success (the step behind
  (3.49)–(3.52) and (4.15), (4.16)).
* `bernoulli_delta_eta_of_pos`, `bernoulli_delta_eta_of_neg`: Wald's `δ`, `η` ((3.38), (3.39))
  for the binomial, (3.49)–(3.52).
* `bernoulli_xi_eq`: Wald's largest expected overshoots `ξ`, `ξ'` ((4.9), (4.10)) for the
  binomial, (4.15), (4.16).
* `binomial_sprt`: the binomial SPRT in terms of the number of defectives, (5.2)–(5.5).
* `binomial_reject_iff`, `binomial_accept_iff`: Wald's acceptance and rejection numbers,
  (5.6)–(5.10).
* `binomial_oc_param`, `binomial_root_iff`: the parametric form (5.13) of the binomial OC curve;
  `h` solves (5.12) at `p` if and only if `p` is given by (5.13).
* `doubleDichotomy_lt_half_iff`, `doubleDichotomy_eq_half_iff`: the reduction of the double
  dichotomy to a binomial test of `p = 1/2` ((5.17), (5.18)).
* `integral_exp_normalLLR`: the moment generating function of the normal `z` ((3.56)).
* `integral_exp_normalLLR_root`: its root `h = (θ₁ + θ₀ - 2θ)/(θ₁ - θ₀)` ((3.57), (5.37)).
* `normal_mgf_root`: for normal `z`, `E e^{hz} = 1` at `h = -2 E z / var z` ((4.39)).
* `twoPoint_ratio_eq`, `twoPoint_ratio_lt_iff`: the `k = 1` case of Wald's §6.1 test, the
  ratio `exp(-n d²/2) cosh(d S)` and its strict monotonicity in `|S|` ((6.15), (6.12)).

## References

* [wald1945]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Finset

open ExperimentLib.Probability.StoppingRule
open ExperimentLib.Statistics.Sequential

namespace ExperimentLib
namespace Wald1945

/-! ### Binomial -/

/-- The binomial moment generating function: `∫⁻ e^{t z} d(bernoulli p) = p e^{t z(1)} +
(1 - p) e^{t z(0)}` (the function `φ(t)` of §3.5). -/
theorem bernoulli_lintegral_exp (p t : ℝ) (z : Bool → ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (t * z x)) ∂bernoulli p =
      ENNReal.ofReal p * ENNReal.ofReal (Real.exp (t * z true)) +
        ENNReal.ofReal (1 - p) * ENNReal.ofReal (Real.exp (t * z false)) := by
  rw [bernoulli, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac, lintegral_dirac]
  rfl

/-- `φ(1) = 1` under `H₀`: `p₀ · (p₁/p₀) + q₀ · (q₁/q₀) = 1`, so `h = 1` is the nonzero root
of `φ(h) = 1` when the true law is `H₀` (and `h = -1` under `H₁`, by symmetry). -/
theorem bernoulli_lintegral_exp_one {p₀ p₁ : ℝ} (h0 : 0 < p₀) (h0' : p₀ < 1) (h1 : 0 < p₁)
    (h1' : p₁ < 1) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (1 * bernoulliLLR p₀ p₁ x)) ∂bernoulli p₀ = 1 := by
  rw [bernoulli_lintegral_exp]
  simp only [one_mul, bernoulliLLR]
  rw [Real.exp_log (div_pos h1 h0), Real.exp_log (div_pos (by linarith) (by linarith)),
    ← ENNReal.ofReal_mul h0.le, ← ENNReal.ofReal_mul (by linarith),
    mul_div_cancel₀ _ h0.ne', mul_div_cancel₀ _ (by linarith : (1 - p₀) ≠ 0),
    ← ENNReal.ofReal_add h1.le (by linarith)]
  simp

/-- `φ(-1) = 1` under `H₁`. -/
theorem bernoulli_lintegral_exp_neg_one {p₀ p₁ : ℝ} (h0 : 0 < p₀) (h0' : p₀ < 1) (h1 : 0 < p₁)
    (h1' : p₁ < 1) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (-1 * bernoulliLLR p₀ p₁ x)) ∂bernoulli p₁ = 1 := by
  rw [bernoulli_lintegral_exp]
  simp only [neg_one_mul, bernoulliLLR, Real.exp_neg]
  rw [Real.exp_log (div_pos h1 h0), Real.exp_log (div_pos (by linarith) (by linarith)),
    inv_div, inv_div, ← ENNReal.ofReal_mul h1.le, ← ENNReal.ofReal_mul (by linarith),
    mul_div_cancel₀ _ h1.ne', mul_div_cancel₀ _ (by linarith : (1 - p₁) ≠ 0),
    ← ENNReal.ofReal_add h0.le (by linarith)]
  simp

/-- The step behind (3.49)–(3.52) and (4.15), (4.16): for `p₀ < p₁`, `z > 0` exactly on a
success. The values of `δ`, `η` and `ξ`, `ξ'` are `bernoulli_delta_eta_of_pos`,
`bernoulli_delta_eta_of_neg` and `bernoulli_xi_eq`. -/
theorem bernoulliLLR_pos_iff {p₀ p₁ : ℝ} (h0 : 0 < p₀) (h01 : p₀ < p₁) (h1' : p₁ < 1)
    (x : Bool) : 0 < bernoulliLLR p₀ p₁ x ↔ x = true := by
  cases x
  · simp only [bernoulliLLR, Bool.false_eq_true, iff_false, not_lt]
    exact (Real.log_nonpos (div_nonneg (by linarith) (by linarith))
      ((div_le_one (by linarith)).2 (by linarith)))
  · simp only [bernoulliLLR, iff_true]
    exact Real.log_pos ((one_lt_div h0).2 h01)

/-! ### Wald's `δ`, `η`, `ξ`, `ξ'` for the binomial -/

/-- The values `ρ E(e^{hz} | e^{hz} ≥ 1/ρ)`, `0 < ρ < 1`, whose least upper bound is Wald's `δ`
(3.39). Values of `ρ` for which the conditioning event is null are left out: the conditional
expectation is not defined there. -/
def deltaValues {α : Type*} [MeasurableSpace α] (μ : Measure α) (h : ℝ) (z : α → ℝ) : Set ℝ :=
  {v | ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, μ {x | ρ⁻¹ ≤ Real.exp (h * z x)} ≠ 0 ∧
    v = ρ * ∫ x, Real.exp (h * z x) ∂ProbabilityTheory.cond μ {x | ρ⁻¹ ≤ Real.exp (h * z x)}}

/-- The values `ζ E(e^{hz} | e^{hz} ≤ 1/ζ)`, `ζ > 1`, whose greatest lower bound is Wald's `η`
(3.38). Values of `ζ` for which the conditioning event is null are left out. -/
def etaValues {α : Type*} [MeasurableSpace α] (μ : Measure α) (h : ℝ) (z : α → ℝ) : Set ℝ :=
  {v | ∃ ζ, 1 < ζ ∧ μ {x | Real.exp (h * z x) ≤ ζ⁻¹} ≠ 0 ∧
    v = ζ * ∫ x, Real.exp (h * z x) ∂ProbabilityTheory.cond μ {x | Real.exp (h * z x) ≤ ζ⁻¹}}

/-- The expected overshoots `E(z - r | z ≥ r)`, `r ≥ 0`, whose maximum is Wald's `ξ` (4.9).
Values of `r` for which the conditioning event is null are left out. -/
def xiValues {α : Type*} [MeasurableSpace α] (μ : Measure α) (z : α → ℝ) : Set ℝ :=
  {v | ∃ r, 0 ≤ r ∧ μ {x | r ≤ z x} ≠ 0 ∧
    v = ∫ x, (z x - r) ∂ProbabilityTheory.cond μ {x | r ≤ z x}}

/-- The expected undershoots `E(z + r | z + r ≤ 0)`, `r ≥ 0`, whose minimum is Wald's `ξ'` (4.10).
Values of `r` for which the conditioning event is null are left out. -/
def xiPrimeValues {α : Type*} [MeasurableSpace α] (μ : Measure α) (z : α → ℝ) : Set ℝ :=
  {v | ∃ r, 0 ≤ r ∧ μ {x | z x + r ≤ 0} ≠ 0 ∧
    v = ∫ x, (z x + r) ∂ProbabilityTheory.cond μ {x | z x + r ≤ 0}}

/-- Conditioning on a single outcome of positive probability evaluates at that outcome. -/
theorem integral_cond_singleton {μ : Measure Bool} [IsFiniteMeasure μ] {s : Bool}
    (hs : μ {s} ≠ 0) (f : Bool → ℝ) : ∫ x, f x ∂ProbabilityTheory.cond μ {s} = f s := by
  rw [ProbabilityTheory.cond, Measure.restrict_singleton, integral_smul_measure,
    integral_smul_measure, integral_dirac, smul_smul, ENNReal.toReal_inv, inv_mul_cancel₀,
    one_smul]
  exact ENNReal.toReal_ne_zero.2 ⟨hs, measure_ne_top _ _⟩

/-- A set of outcomes that contains `s` and not the other outcome is `{s}`. -/
theorem setOf_eq_singleton {q : Bool → Prop} {s : Bool} (h1 : q s) (h2 : ¬ q (!s)) :
    {x | q x} = {s} := by
  ext x
  rcases Bool.eq_or_eq_not x s with rfl | rfl
  · simp [h1]
  · simp [h2]

/-- For an observation with two outcomes, if `e^{hz}` exceeds `1` only at `s`, then `δ` is its
value there. -/
theorem isLUB_deltaValues {μ : Measure Bool} [IsFiniteMeasure μ] {s : Bool} (hs : μ {s} ≠ 0)
    {h : ℝ} {z : Bool → ℝ} (h1 : 1 < Real.exp (h * z s)) (h2 : Real.exp (h * z !s) ≤ 1) :
    IsLUB (deltaValues μ h z) (Real.exp (h * z s)) := by
  set u := Real.exp (h * z s)
  have hu : 0 < u := one_pos.trans h1
  constructor
  · rintro v ⟨ρ, ⟨hρ0, hρ1⟩, hne, rfl⟩
    have hρ : 1 < ρ⁻¹ := (one_lt_inv₀ hρ0).2 hρ1
    by_cases hq : ρ⁻¹ ≤ u
    · rw [setOf_eq_singleton (q := fun x => ρ⁻¹ ≤ Real.exp (h * z x)) hq
        (not_le.2 (h2.trans_lt hρ)), integral_cond_singleton hs]
      exact mul_le_of_le_one_left hu.le hρ1.le
    · refine absurd ?_ hne
      rw [show {x | ρ⁻¹ ≤ Real.exp (h * z x)} = ∅ from Set.eq_empty_of_forall_notMem fun x hx => ?_,
        measure_empty]
      rcases Bool.eq_or_eq_not x s with rfl | rfl
      · exact hq hx
      · exact not_le.2 (h2.trans_lt hρ) hx
  · intro w hw
    by_contra! hlt
    -- take `ρ` between `max (1/u) (w/u)` and `1`
    obtain ⟨ρ, hρ, hρ1⟩ := exists_between
      (max_lt ((inv_lt_one₀ hu).2 h1) ((div_lt_one hu).2 hlt) : max u⁻¹ (w / u) < 1)
    have hρu : u⁻¹ < ρ := (le_max_left _ _).trans_lt hρ
    have hρ0 : 0 < ρ := (inv_pos.2 hu).trans hρu
    have hq : ρ⁻¹ ≤ u := (inv_le_comm₀ hρ0 hu).2 hρu.le
    have hset := setOf_eq_singleton (q := fun x => ρ⁻¹ ≤ Real.exp (h * z x)) hq
      (not_le.2 (h2.trans_lt ((one_lt_inv₀ hρ0).2 hρ1)))
    have := hw ⟨ρ, ⟨hρ0, hρ1⟩, by rw [hset]; exact hs, rfl⟩
    rw [hset, integral_cond_singleton hs] at this
    exact absurd ((div_lt_iff₀ hu).1 ((le_max_right _ _).trans_lt hρ)) (not_lt.2 this)

/-- For an observation with two outcomes, if `e^{hz}` is below `1` only at `s`, then `η` is its
value there. -/
theorem isGLB_etaValues {μ : Measure Bool} [IsFiniteMeasure μ] {s : Bool} (hs : μ {s} ≠ 0)
    {h : ℝ} {z : Bool → ℝ} (h1 : Real.exp (h * z s) < 1) (h2 : 1 ≤ Real.exp (h * z !s)) :
    IsGLB (etaValues μ h z) (Real.exp (h * z s)) := by
  set u := Real.exp (h * z s) with hudef
  have hu : 0 < u := Real.exp_pos _
  constructor
  · rintro v ⟨ζ, hζ, hne, rfl⟩
    have hζ' : ζ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hζ
    by_cases hq : u ≤ ζ⁻¹
    · rw [setOf_eq_singleton (q := fun x => Real.exp (h * z x) ≤ ζ⁻¹) hq
        (not_le.2 (hζ'.trans_le h2)), integral_cond_singleton hs]
      exact le_mul_of_one_le_left hu.le hζ.le
    · refine absurd ?_ hne
      rw [show {x | Real.exp (h * z x) ≤ ζ⁻¹} = ∅ from Set.eq_empty_of_forall_notMem fun x hx => ?_,
        measure_empty]
      rcases Bool.eq_or_eq_not x s with rfl | rfl
      · exact hq hx
      · exact not_le.2 (hζ'.trans_le h2) hx
  · intro w hw
    by_contra! hlt
    obtain ⟨ζ, hζ1, hζ⟩ := exists_between
      (lt_min ((one_lt_inv₀ hu).2 h1) ((one_lt_div hu).2 hlt) : 1 < min u⁻¹ (w / u))
    have hζ0 : 0 < ζ := one_pos.trans hζ1
    have hq : u ≤ ζ⁻¹ := (le_inv_comm₀ hu hζ0).2 (hζ.trans_le (min_le_left _ _)).le
    have hset := setOf_eq_singleton (q := fun x => Real.exp (h * z x) ≤ ζ⁻¹) hq
      (not_le.2 ((inv_lt_one_of_one_lt₀ hζ1).trans_le h2))
    have := hw ⟨ζ, hζ1, by rw [hset]; exact hs, rfl⟩
    rw [hset, integral_cond_singleton hs] at this
    exact absurd ((lt_div_iff₀ hu).1 (hζ.trans_le (min_le_right _ _))) (not_lt.2 this)

theorem bernoulli_singleton_ne_zero {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (s : Bool) :
    bernoulli p {s} ≠ 0 := by
  cases s <;> simp [bernoulli, hp, hp1]

theorem bernoulliLLR_false_neg {p₀ p₁ : ℝ} (h01 : p₀ < p₁) (h1' : p₁ < 1) :
    bernoulliLLR p₀ p₁ false < 0 :=
  Real.log_neg (div_pos (by linarith) (by linarith)) ((div_lt_one (by linarith)).2 (by linarith))

theorem exp_mul_bernoulliLLR_true {p₀ p₁ : ℝ} (h0 : 0 < p₀) (h1 : 0 < p₁) (h : ℝ) :
    Real.exp (h * bernoulliLLR p₀ p₁ true) = (p₁ / p₀) ^ h := by
  rw [Real.rpow_def_of_pos (div_pos h1 h0), mul_comm]; rfl

theorem exp_mul_bernoulliLLR_false {p₀ p₁ : ℝ} (h0 : p₀ < 1) (h1 : p₁ < 1) (h : ℝ) :
    Real.exp (h * bernoulliLLR p₀ p₁ false) = ((1 - p₁) / (1 - p₀)) ^ h := by
  rw [Real.rpow_def_of_pos (div_pos (by linarith) (by linarith)), mul_comm]; rfl

/-- **(3.49), (3.50)**: for a binomial observation with success probability `p` and `h > 0`,
`δ = (p₁/p₀)^h` and `η = (q₁/q₀)^h`. -/
theorem bernoulli_delta_eta_of_pos {p p₀ p₁ h : ℝ} (hp : 0 < p) (hp1 : p < 1) (h0 : 0 < p₀)
    (h01 : p₀ < p₁) (h1' : p₁ < 1) (hh : 0 < h) :
    IsLUB (deltaValues (bernoulli p) h (bernoulliLLR p₀ p₁)) ((p₁ / p₀) ^ h) ∧
      IsGLB (etaValues (bernoulli p) h (bernoulliLLR p₀ p₁)) (((1 - p₁) / (1 - p₀)) ^ h) := by
  have := isProbabilityMeasure_bernoulli hp.le hp1.le
  have ht : 0 < h * bernoulliLLR p₀ p₁ true :=
    mul_pos hh ((bernoulliLLR_pos_iff h0 h01 h1' true).2 rfl)
  have hf : h * bernoulliLLR p₀ p₁ false < 0 :=
    mul_neg_of_pos_of_neg hh (bernoulliLLR_false_neg h01 h1')
  rw [← exp_mul_bernoulliLLR_true h0 (h0.trans h01), ← exp_mul_bernoulliLLR_false
    (h01.trans h1') h1']
  exact ⟨isLUB_deltaValues (bernoulli_singleton_ne_zero hp hp1 true) (Real.one_lt_exp_iff.2 ht)
      (Real.exp_le_one_iff.2 hf.le),
    isGLB_etaValues (bernoulli_singleton_ne_zero hp hp1 false) (Real.exp_lt_one_iff.2 hf)
      (Real.one_le_exp ht.le)⟩

/-- **(3.51), (3.52)**: for `h < 0` the two values change places, `δ = (q₁/q₀)^h` and
`η = (p₁/p₀)^h`. -/
theorem bernoulli_delta_eta_of_neg {p p₀ p₁ h : ℝ} (hp : 0 < p) (hp1 : p < 1) (h0 : 0 < p₀)
    (h01 : p₀ < p₁) (h1' : p₁ < 1) (hh : h < 0) :
    IsLUB (deltaValues (bernoulli p) h (bernoulliLLR p₀ p₁)) (((1 - p₁) / (1 - p₀)) ^ h) ∧
      IsGLB (etaValues (bernoulli p) h (bernoulliLLR p₀ p₁)) ((p₁ / p₀) ^ h) := by
  have := isProbabilityMeasure_bernoulli hp.le hp1.le
  have ht : h * bernoulliLLR p₀ p₁ true < 0 :=
    mul_neg_of_neg_of_pos hh ((bernoulliLLR_pos_iff h0 h01 h1' true).2 rfl)
  have hf : 0 < h * bernoulliLLR p₀ p₁ false :=
    mul_pos_of_neg_of_neg hh (bernoulliLLR_false_neg h01 h1')
  rw [← exp_mul_bernoulliLLR_true h0 (h0.trans h01), ← exp_mul_bernoulliLLR_false
    (h01.trans h1') h1']
  exact ⟨isLUB_deltaValues (bernoulli_singleton_ne_zero hp hp1 false) (Real.one_lt_exp_iff.2 hf)
      (Real.exp_le_one_iff.2 ht.le),
    isGLB_etaValues (bernoulli_singleton_ne_zero hp hp1 true) (Real.exp_lt_one_iff.2 ht)
      (Real.one_le_exp hf.le)⟩

/-- **(4.15), (4.16)**: for a binomial observation with success probability `p`,
`ξ = max_r E(z - r | z ≥ r) = log(p₁/p₀)` and `ξ' = min_r E(z + r | z + r ≤ 0) = log(q₁/q₀)`,
both attained at `r = 0`. -/
theorem bernoulli_xi_eq {p p₀ p₁ : ℝ} (hp : 0 < p) (hp1 : p < 1) (h0 : 0 < p₀)
    (h01 : p₀ < p₁) (h1' : p₁ < 1) :
    IsGreatest (xiValues (bernoulli p) (bernoulliLLR p₀ p₁)) (Real.log (p₁ / p₀)) ∧
      IsLeast (xiPrimeValues (bernoulli p) (bernoulliLLR p₀ p₁))
        (Real.log ((1 - p₁) / (1 - p₀))) := by
  have := isProbabilityMeasure_bernoulli hp.le hp1.le
  set z := bernoulliLLR p₀ p₁
  have ht : 0 < z true := (bernoulliLLR_pos_iff h0 h01 h1' true).2 rfl
  have hf : z false < 0 := bernoulliLLR_false_neg h01 h1'
  have hst := bernoulli_singleton_ne_zero hp hp1 true
  have hsf := bernoulli_singleton_ne_zero hp hp1 false
  change IsGreatest _ (z true) ∧ IsLeast _ (z false)
  refine ⟨⟨⟨0, le_rfl, ?_⟩, ?_⟩, ⟨⟨0, le_rfl, ?_⟩, ?_⟩⟩
  · rw [setOf_eq_singleton (q := fun x => 0 ≤ z x) (s := true) ht.le (not_le.2 hf),
      integral_cond_singleton hst, sub_zero]
    exact ⟨hst, rfl⟩
  · rintro v ⟨r, hr, hne, rfl⟩
    by_cases hq : r ≤ z true
    · rw [setOf_eq_singleton (q := fun x => r ≤ z x) (s := true) hq
        (not_le.2 (hf.trans_le hr)), integral_cond_singleton hst]
      linarith
    · refine absurd ?_ hne
      rw [show {x | r ≤ z x} = ∅ from Set.eq_empty_of_forall_notMem fun x hx => ?_, measure_empty]
      cases x
      · exact not_le.2 (hf.trans_le hr) hx
      · exact hq hx
  · rw [setOf_eq_singleton (q := fun x => z x + 0 ≤ 0) (s := false) (by simpa using hf.le)
      (by simpa using ht), integral_cond_singleton hsf, add_zero]
    exact ⟨hsf, rfl⟩
  · rintro v ⟨r, hr, hne, rfl⟩
    by_cases hq : z false + r ≤ 0
    · rw [setOf_eq_singleton (q := fun x => z x + r ≤ 0) (s := false) hq
        (not_le.2 (by simpa using add_pos_of_pos_of_nonneg ht hr)), integral_cond_singleton hsf]
      linarith
    · refine absurd ?_ hne
      rw [show {x | z x + r ≤ 0} = ∅ from Set.eq_empty_of_forall_notMem fun x hx => ?_,
        measure_empty]
      cases x
      · exact hq hx
      · exact not_le.2 (add_pos_of_pos_of_nonneg ht hr) hx

/-! ### The binomial SPRT -/

/-- The number `d_m` of defectives among the first `m` units inspected (§5.2.3). -/
def defectives (m : ℕ) (ω : ℕ → Bool) : ℕ := #{k ∈ Finset.range m | ω k = true}

/-- **(5.2)**: the likelihood ratio of the first `m` units is
`p₁^{d_m} (1-p₁)^{m-d_m} / (p₀^{d_m} (1-p₀)^{m-d_m})`. -/
theorem exp_walk_bernoulliLLR {p₀ p₁ : ℝ} (h0 : 0 < p₀) (h0' : p₀ < 1) (h1 : 0 < p₁)
    (h1' : p₁ < 1) (m : ℕ) (ω : ℕ → Bool) :
    Real.exp (walk coord (bernoulliLLR p₀ p₁) m ω) =
      p₁ ^ defectives m ω * (1 - p₁) ^ (m - defectives m ω) /
        (p₀ ^ defectives m ω * (1 - p₀) ^ (m - defectives m ω)) := by
  have hpt : ∀ x, Real.exp (bernoulliLLR p₀ p₁ x) =
      if x = true then p₁ / p₀ else (1 - p₁) / (1 - p₀) := by
    intro x
    cases x
    · simpa [bernoulliLLR] using Real.exp_log (div_pos (by linarith) (by linarith))
    · simpa [bernoulliLLR] using Real.exp_log (div_pos h1 h0)
  have hcard : #{k ∈ Finset.range m | ¬ ω k = true} = m - defectives m ω := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.range m) (fun k => ω k = true)
    rw [Finset.card_range] at this
    simp only [defectives]
    omega
  rw [walk, Real.exp_sum, Finset.prod_congr rfl fun k _ => hpt (coord k ω), Finset.prod_ite,
    Finset.prod_const, Finset.prod_const, hcard, div_pow, div_pow, mul_div_mul_comm]
  rfl

/-- **(5.2)–(5.5), the binomial SPRT**: for units drawn i.i.d. with defect probability `p₀` or
`p₁`, the ratio (5.2) is the likelihood ratio of `H₁` against `H₀`, and the SPRT on its logarithm,
with thresholds `log((1-β)/α)` and `log(β/(1-α))`, rejects the lot when (5.3) holds, accepts it when
(5.4) holds, and continues when (5.5) holds. -/
theorem binomial_sprt {p₀ p₁ α β : ℝ} (h0 : 0 < p₀) (h0' : p₀ < 1) (h1 : 0 < p₁) (h1' : p₁ < 1)
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1) [IsProbabilityMeasure (bernoulli p₀)]
    [IsProbabilityMeasure (bernoulli p₁)] :
    let Z := walk coord (bernoulliLLR p₀ p₁)
    let a := Real.log (β / (1 - α))
    let b := Real.log ((1 - β) / α)
    let ratio : ℕ → (ℕ → Bool) → ℝ := fun m ω =>
      p₁ ^ defectives m ω * (1 - p₁) ^ (m - defectives m ω) /
        (p₀ ^ defectives m ω * (1 - p₀) ^ (m - defectives m ω))
    IsLogLRProcess (iidModel (bernoulli p₀)) (iidModel (bernoulli p₁)) coord Z ∧
      ∀ m ω, Real.exp (Z m ω) = ratio m ω ∧
        (ω ∈ acceptOne Z b m ↔ (1 - β) / α ≤ ratio m ω) ∧
        (ω ∈ acceptZero Z a m ↔ ratio m ω ≤ β / (1 - α)) ∧
        (Z m ω ∈ Set.Ioo a b ↔ β / (1 - α) < ratio m ω ∧ ratio m ω < (1 - β) / α) := by
  intro Z a b ratio
  have hB : 0 < β / (1 - α) := div_pos hβ (by linarith)
  have hA : 0 < (1 - β) / α := div_pos (by linarith) hα
  refine ⟨iid_isLogLRProcess (measurable_of_finite _) (bernoulli_withDensity h0 h0' h1 h1'),
    fun m ω => ?_⟩
  have hr : Real.exp (Z m ω) = ratio m ω := exp_walk_bernoulliLLR h0 h0' h1 h1' m ω
  refine ⟨hr, ?_, ?_, ?_⟩
  · rw [← hr]; exact Real.log_le_iff_le_exp hA
  · rw [← hr]; exact Real.le_log_iff_exp_le hB
  · rw [← hr]; exact and_congr (Real.log_lt_iff_lt_exp hB) (Real.lt_log_iff_exp_lt hA)

/-- **(5.12) ⟺ (5.13)**: for `h ≠ 0` and `p₀ < p₁`, `p (p₁/p₀)^h + (1-p) (q₁/q₀)^h = 1` if and
only if `p = (1 - (q₁/q₀)^h) / ((p₁/p₀)^h - (q₁/q₀)^h)`. -/
theorem binomial_root_iff {p p₀ p₁ h : ℝ} (h0 : 0 < p₀) (h01 : p₀ < p₁) (h1' : p₁ < 1)
    (hh : h ≠ 0) :
    p * (p₁ / p₀) ^ h + (1 - p) * ((1 - p₁) / (1 - p₀)) ^ h = 1 ↔
      p = (1 - ((1 - p₁) / (1 - p₀)) ^ h) / ((p₁ / p₀) ^ h - ((1 - p₁) / (1 - p₀)) ^ h) := by
  have hne : (p₁ / p₀) ^ h - ((1 - p₁) / (1 - p₀)) ^ h ≠ 0 := by
    rw [← exp_mul_bernoulliLLR_true h0 (h0.trans h01), ← exp_mul_bernoulliLLR_false
      (h01.trans h1') h1', sub_ne_zero, Ne, Real.exp_eq_exp, mul_right_inj' hh]
    exact ((bernoulliLLR_false_neg h01 h1').trans
      ((bernoulliLLR_pos_iff h0 h01 h1' true).2 rfl)).ne'
  rw [eq_div_iff hne]
  constructor <;> intro h <;> linarith

/-- **Wald's rejection numbers** (5.6), (5.10): with `g₁ = log(p₁/p₀) > 0` and
`g₂ = log(q₀/q₁) > 0`, `d g₁ - (m - d) g₂ ≥ log A` iff `d ≥ log A/(g₁+g₂) + m g₂/(g₁+g₂)`. -/
theorem binomial_reject_iff {g₁ g₂ c d m : ℝ} (hg : 0 < g₁ + g₂) :
    c ≤ d * g₁ - (m - d) * g₂ ↔ c / (g₁ + g₂) + m * g₂ / (g₁ + g₂) ≤ d := by
  rw [← add_div, div_le_iff₀ hg]
  constructor <;> intro h <;> linarith

/-- **Wald's acceptance numbers** (5.7), (5.9): `d g₁ - (m - d) g₂ ≤ log B` iff
`d ≤ log B/(g₁+g₂) + m g₂/(g₁+g₂)`. -/
theorem binomial_accept_iff {g₁ g₂ c d m : ℝ} (hg : 0 < g₁ + g₂) :
    d * g₁ - (m - d) * g₂ ≤ c ↔ d ≤ c / (g₁ + g₂) + m * g₂ / (g₁ + g₂) := by
  rw [← add_div, le_div_iff₀ hg]
  constructor <;> intro h <;> linarith

/-- **(5.12), (5.13)**: Wald's parametrization of the binomial OC curve. With
`δ = (p₁/p₀)^h ≠ η = (q₁/q₀)^h`, the value `p = (1 - η)/(δ - η)` solves
`p δ + (1 - p) η = 1`, so `h` is the nonzero root of (5.12) at this `p`. -/
theorem binomial_oc_param {δ η : ℝ} (h : δ ≠ η) :
    (1 - η) / (δ - η) * δ + (1 - (1 - η) / (δ - η)) * η = 1 := by
  have : δ - η ≠ 0 := sub_ne_zero.2 h
  field_simp
  ring

/-- **(5.17), (5.18)**: for the double dichotomy, for Wald's formula for the conditional
probability of the pair `(0, 1)` given a discordant pair (that reading is not proved),
`p = (1-p₁)p₂ / (p₁(1-p₂) + (1-p₁)p₂)`, `p < 1/2` exactly when `p₁ > p₂`. -/
theorem doubleDichotomy_lt_half_iff {p₁ p₂ : ℝ} (h1 : 0 < p₁) (h1' : p₁ < 1) (h2 : 0 < p₂)
    (h2' : p₂ < 1) :
    (1 - p₁) * p₂ / (p₁ * (1 - p₂) + (1 - p₁) * p₂) < 1 / 2 ↔ p₂ < p₁ := by
  have hd : 0 < p₁ * (1 - p₂) + (1 - p₁) * p₂ := by
    have := mul_pos h1 (sub_pos.2 h2'); nlinarith [mul_pos (sub_pos.2 h1') h2]
  rw [div_lt_iff₀ hd]
  constructor <;> intro h <;> nlinarith

/-- **(5.17)**: `p = 1/2` exactly when `p₁ = p₂`. -/
theorem doubleDichotomy_eq_half_iff {p₁ p₂ : ℝ} (h1 : 0 < p₁) (h1' : p₁ < 1) (h2 : 0 < p₂)
    (h2' : p₂ < 1) :
    (1 - p₁) * p₂ / (p₁ * (1 - p₂) + (1 - p₁) * p₂) = 1 / 2 ↔ p₁ = p₂ := by
  have hd : 0 < p₁ * (1 - p₂) + (1 - p₁) * p₂ := by
    have := mul_pos h1 (sub_pos.2 h2'); nlinarith [mul_pos (sub_pos.2 h1') h2]
  rw [div_eq_iff hd.ne']
  constructor <;> intro h <;> linarith

/-! ### Normal -/

/-- The normal log-likelihood ratio of `N(θ₁, v)` against `N(θ₀, v)`. -/
noncomputable def normalLLR (θ₀ θ₁ v : ℝ) (x : ℝ) : ℝ :=
  ((θ₁ - θ₀) * x - (θ₁ ^ 2 - θ₀ ^ 2) / 2) / v

/-- **(3.56)**: the moment generating function of the normal `z` under `N(θ, v)`. -/
theorem integral_exp_normalLLR (θ θ₀ θ₁ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (t : ℝ) :
    ∫ x, Real.exp (t * normalLLR θ₀ θ₁ v x) ∂gaussianReal θ v =
      Real.exp (t * ((θ₁ - θ₀) * θ - (θ₁ ^ 2 - θ₀ ^ 2) / 2) / v +
        t ^ 2 * (θ₁ - θ₀) ^ 2 / (2 * v)) := by
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  set s := t * (θ₁ - θ₀) / v
  have hpt : ∀ x, Real.exp (t * normalLLR θ₀ θ₁ v x) =
      Real.exp (-(t * (θ₁ ^ 2 - θ₀ ^ 2) / (2 * v))) * Real.exp (s * x) := by
    intro x
    rw [← Real.exp_add]
    congr 1
    simp only [normalLLR, s]
    field_simp
    ring
  simp_rw [hpt]
  rw [integral_const_mul]
  have hm := congrFun (mgf_id_gaussianReal (μ := θ) (v := v)) s
  simp only [mgf, id] at hm
  rw [hm, ← Real.exp_add]
  congr 1
  simp only [s]
  field_simp
  ring

/-- **(3.57), (5.37)**: under `N(θ, v)` the nonzero root of `E e^{hz} = 1` is
`h = (θ₁ + θ₀ - 2θ)/(θ₁ - θ₀)`. -/
theorem integral_exp_normalLLR_root (θ θ₀ θ₁ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (hθ : θ₀ ≠ θ₁) :
    ∫ x, Real.exp ((θ₁ + θ₀ - 2 * θ) / (θ₁ - θ₀) * normalLLR θ₀ θ₁ v x) ∂gaussianReal θ v =
      1 := by
  rw [integral_exp_normalLLR θ θ₀ θ₁ hv, ← Real.exp_zero]
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  have hd : θ₁ - θ₀ ≠ 0 := sub_ne_zero.2 hθ.symm
  congr 1
  field_simp
  ring

/-- **(4.39)**: if `z ~ N(μ, v)` with `v ≠ 0`, `E e^{hz} = 1` at `h = -2μ/v`. -/
theorem normal_mgf_root (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    mgf id (gaussianReal μ v) (-2 * μ / v) = 1 := by
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  rw [mgf_id_gaussianReal]
  simp only
  rw [show μ * (-2 * μ / v) + v * (-2 * μ / v) ^ 2 / 2 = 0 by field_simp; ring, Real.exp_zero]

/-! ### §6.1, one coordinate -/

/-- **(6.15)**: with `n` observations, `S = ∑ xᵢ` and `Q = ∑ xᵢ²`, the ratio of the
two-point mixture `½[N(d,1)ⁿ + N(-d,1)ⁿ]` to `N(0,1)ⁿ` is `exp(-n d²/2) cosh(d S)`. -/
theorem twoPoint_ratio_eq (n d S Q : ℝ) :
    (Real.exp (-(Q - 2 * d * S + n * d ^ 2) / 2) + Real.exp (-(Q + 2 * d * S + n * d ^ 2) / 2)) /
        (2 * Real.exp (-Q / 2)) = Real.exp (-(n * d ^ 2) / 2) * Real.cosh (d * S) := by
  rw [Real.cosh_eq, div_eq_iff (by positivity)]
  have e1 : Real.exp (-(Q - 2 * d * S + n * d ^ 2) / 2) =
      Real.exp (-(n * d ^ 2) / 2) * Real.exp (d * S) * Real.exp (-Q / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (-(Q + 2 * d * S + n * d ^ 2) / 2) =
      Real.exp (-(n * d ^ 2) / 2) * Real.exp (-(d * S)) * Real.exp (-Q / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [e1, e2]
  ring

/-- **(6.12)** for `k = 1`: the ratio (6.15) is strictly increasing in `|S|` when `d ≠ 0`. -/
theorem twoPoint_ratio_lt_iff {n d S S' : ℝ} (hd : d ≠ 0) :
    Real.exp (-(n * d ^ 2) / 2) * Real.cosh (d * S) <
        Real.exp (-(n * d ^ 2) / 2) * Real.cosh (d * S') ↔ |S| < |S'| := by
  rw [mul_lt_mul_iff_right₀ (Real.exp_pos _), Real.cosh_lt_cosh, abs_mul, abs_mul,
    mul_lt_mul_iff_right₀ (abs_pos.2 hd)]

end Wald1945
end ExperimentLib
