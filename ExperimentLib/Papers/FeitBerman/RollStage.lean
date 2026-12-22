/-
Expected profits and error rates of Feit & Berman, "Test & Roll: Profit-Maximizing A/B Tests"
(arXiv:1811.00457v2), stated about the Gaussian model rather than about closed forms.

* `TestRollModel`: the model of Proposition A.1 (independent Normal arm means and test errors), with
  a witness that it exists (`exists_testRollModel`).
* `expected_total_profit`, `expected_profit_eqMeans`, `expected_profit_symmetric`: the expected
  total profit is Eq. (17) plus Eq. (18), and with equal prior means it is `profitEq`/`profitSym`.
* `printed_eq9_lt`, `printed_eq9_counterexample`: Eq. (9) understates rule (8)'s expected roll-stage
  profit when `n₁ ≠ n₂`. `pickWinner_roll`: it is the profit of "pick the winner".
* `postMean_eq`, `condExp_postMean`, `printedPost_counterexample`: Eq. (8) needs `n_j ȳ_j`.
  `postMean_rule_optimal`: with the posterior means, the rule is profit-maximizing.
* `errorRate_eq`, `errorRate_equal_arms`, `errorRate_ne_printed`, `errorRate_lt`,
  `joint_error_equal_arms`, `pickWinner_errorRate`: Corollary A.3 and Eq. (12) print half the
  conditional error rate. Proved from PaperLib's arcsine law for the signs of a Gaussian pair.
* `mean_abs_diff`: `E|m₁ − m₂| = 2σ/√π` (Section 3 prints `√2 σ/√π`).
* `pricing_not_indep`: Section 4.2's arm means are not independent.
-/
module

public import ExperimentLib.Papers.FeitBerman.Gaussian
public import ExperimentLib.Papers.FeitBerman.Optimality
public import PaperLib.Probability.Distributions.BivariateGaussianOrthant
public import Mathlib.Probability.HasLawExists
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.ConditionalProbability

@[expose] public section

namespace ExperimentLib
namespace FeitBerman

open MeasureTheory ProbabilityTheory Real
open scoped NNReal RealInnerProductSpace

noncomputable section

/-! ### The model -/

section Model

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The model of Proposition A.1: arm means `m_j ~ N(μ_j, σ_j²)` and test errors
`ε_j ~ N(0, τ_j²)`, all independent. The test mean of arm `j` is `m_j + ε_j`. With response s.d.
`s_j` and `n_j` test units, `τ_j = s_j/√n_j`. -/
structure TestRollModel (P : Measure Ω) (m₁ m₂ ε₁ ε₂ : Ω → ℝ) (μ₁ μ₂ σ₁ σ₂ τ₁ τ₂ : ℝ) : Prop where
  indep : iIndepFun ![m₁, m₂, ε₁, ε₂] P
  law_m₁ : HasLaw m₁ (gaussianReal μ₁ (σ₁ ^ 2).toNNReal) P
  law_m₂ : HasLaw m₂ (gaussianReal μ₂ (σ₂ ^ 2).toNNReal) P
  law_ε₁ : HasLaw ε₁ (gaussianReal 0 (τ₁ ^ 2).toNNReal) P
  law_ε₂ : HasLaw ε₂ (gaussianReal 0 (τ₂ ^ 2).toNNReal) P

/-- The model exists for all parameters. -/
theorem exists_testRollModel (μ₁ μ₂ σ₁ σ₂ τ₁ τ₂ : ℝ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (m₁ m₂ ε₁ ε₂ : Ω → ℝ),
      IsProbabilityMeasure P ∧ TestRollModel P m₁ m₂ ε₁ ε₂ μ₁ μ₂ σ₁ σ₂ τ₁ τ₂ := by
  obtain ⟨Ω, mΩ, P, X, -, hlaw, hind, hP⟩ := exists_hasLaw_indepFun (fun _ : Fin 4 ↦ ℝ)
    (fun i ↦ gaussianReal (![μ₁, μ₂, 0, 0] i) ((![σ₁, σ₂, τ₁, τ₂] i) ^ 2).toNNReal)
  refine ⟨Ω, mΩ, P, X 0, X 1, X 2, X 3, hP, ?_, hlaw 0, hlaw 1, hlaw 2, hlaw 3⟩
  have : ![X 0, X 1, X 2, X 3] = X := by ext i ω; fin_cases i <;> rfl
  rw [this]; exact hind

variable {P : Measure Ω} {m₁ m₂ ε₁ ε₂ : Ω → ℝ} {μ₁ μ₂ σ₁ σ₂ τ₁ τ₂ : ℝ}

lemma TestRollModel.hasGaussianLaw_apply (h : TestRollModel P m₁ m₂ ε₁ ε₂ μ₁ μ₂ σ₁ σ₂ τ₁ τ₂)
    (k : Fin 4) : HasGaussianLaw (![m₁, m₂, ε₁, ε₂] k) P := by
  fin_cases k
  exacts [h.law_m₁.hasGaussianLaw, h.law_m₂.hasGaussianLaw, h.law_ε₁.hasGaussianLaw,
    h.law_ε₂.hasGaussianLaw]

/-- Subtracting the prior means gives the model with prior means `0`. -/
lemma TestRollModel.center (h : TestRollModel P m₁ m₂ ε₁ ε₂ μ₁ μ₂ σ₁ σ₂ τ₁ τ₂) :
    TestRollModel P (fun ω ↦ m₁ ω - μ₁) (fun ω ↦ m₂ ω - μ₂) ε₁ ε₂ 0 0 σ₁ σ₂ τ₁ τ₂ where
  indep := by
    have := h.indep.comp ![fun x ↦ x - μ₁, fun x ↦ x - μ₂, id, id] (by
      intro i; fin_cases i <;> simp <;> fun_prop)
    convert this using 1
    ext i ω
    fin_cases i <;> rfl
  law_m₁ := by simpa using gaussianReal_sub_const h.law_m₁ μ₁
  law_m₂ := by simpa using gaussianReal_sub_const h.law_m₂ μ₂
  law_ε₁ := h.law_ε₁
  law_ε₂ := h.law_ε₂

/-- Two linear combinations of the four variables are jointly Gaussian. -/
lemma TestRollModel.pair_law (h : TestRollModel P m₁ m₂ ε₁ ε₂ μ₁ μ₂ σ₁ σ₂ τ₁ τ₂)
    (a b : Fin 4 → ℝ) :
    HasGaussianLaw (fun ω ↦ (a 0 * m₁ ω + a 1 * m₂ ω + a 2 * ε₁ ω + a 3 * ε₂ ω,
      b 0 * m₁ ω + b 1 * m₂ ω + b 2 * ε₁ ω + b 3 * ε₂ ω)) P := by
  have hGW : HasGaussianLaw (fun ω ↦ (![m₁, m₂, ε₁, ε₂] · ω)) P :=
    iIndepFun.hasGaussianLaw h.hasGaussianLaw_apply h.indep
  have := hGW.map ((∑ k, a k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) k).prod
    (∑ k, b k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) k))
  convert this using 1
  ext ω <;> simp [Fin.sum_univ_four]

/-- Covariance of two linear combinations of the four variables. -/
lemma TestRollModel.cov_eq [IsProbabilityMeasure P]
    (h : TestRollModel P m₁ m₂ ε₁ ε₂ μ₁ μ₂ σ₁ σ₂ τ₁ τ₂) (a b : Fin 4 → ℝ) :
    cov[fun ω ↦ a 0 * m₁ ω + a 1 * m₂ ω + a 2 * ε₁ ω + a 3 * ε₂ ω,
      fun ω ↦ b 0 * m₁ ω + b 1 * m₂ ω + b 2 * ε₁ ω + b 3 * ε₂ ω; P] =
      a 0 * b 0 * σ₁ ^ 2 + a 1 * b 1 * σ₂ ^ 2 + a 2 * b 2 * τ₁ ^ 2 + a 3 * b 3 * τ₂ ^ 2 := by
  have := covariance_lin h.indep (fun k ↦ (h.hasGaussianLaw_apply k).memLp_two) a b
  simpa [Fin.sum_univ_four, var_of_hasLaw h.law_m₁, var_of_hasLaw h.law_m₂,
    var_of_hasLaw h.law_ε₁, var_of_hasLaw h.law_ε₂] using this

/-- Mean of a linear combination of the four variables. -/
lemma TestRollModel.mean_eq (h : TestRollModel P m₁ m₂ ε₁ ε₂ μ₁ μ₂ σ₁ σ₂ τ₁ τ₂)
    (a : Fin 4 → ℝ) :
    ∫ ω, (a 0 * m₁ ω + a 1 * m₂ ω + a 2 * ε₁ ω + a 3 * ε₂ ω) ∂P = a 0 * μ₁ + a 1 * μ₂ := by
  have := integral_lin (W := ![m₁, m₂, ε₁, ε₂]) (fun k ↦ (h.hasGaussianLaw_apply k).integrable) a
  simpa [Fin.sum_univ_four, mean_of_hasLaw h.law_m₁, mean_of_hasLaw h.law_m₂,
    mean_of_hasLaw h.law_ε₁, mean_of_hasLaw h.law_ε₂] using this

/-- The mean of the deployed arm is integrable, whatever the (measurable) decision rule. -/
lemma integrable_deployed {m₁ m₂ X₁ X₂ : Ω → ℝ} (h₁ : Integrable m₁ P) (h₂ : Integrable m₂ P)
    (hX₁ : AEMeasurable X₁ P) (hX₂ : AEMeasurable X₂ P) :
    Integrable (fun ω ↦ if X₂ ω < X₁ ω then m₁ ω else m₂ ω) P := by
  have hg : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ if p.1.2 < p.1.1 then p.2.1 else p.2.2) :=
    Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)
  refine (h₁.abs.add h₂.abs).mono' (hg.comp_aemeasurable
    ((hX₁.prodMk hX₂).prodMk (h₁.aemeasurable.prodMk h₂.aemeasurable))).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  simp only [Real.norm_eq_abs, Pi.add_apply]
  split_ifs
  · linarith [abs_nonneg (m₂ ω)]
  · linarith [abs_nonneg (m₁ ω)]

/-! ### Expected total profit -/

/-- **Expected total profit of a test & roll (Eq. (17) plus Eq. (18)).** Test units earn their arm's
mean, and the `N − n₁ − n₂` roll units earn the mean of the arm that rule (8) deploys. -/
theorem expected_total_profit [IsProbabilityMeasure P]
    (h : TestRollModel P m₁ m₂ ε₁ ε₂ μ₁ μ₂ σ₁ σ₂ τ₁ τ₂) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (N n₁ n₂ : ℝ) :
    ∫ ω, (n₁ * m₁ ω + n₂ * m₂ ω + (N - n₁ - n₂) *
      (if postMean μ₂ σ₂ τ₂ (m₂ ω + ε₂ ω) < postMean μ₁ σ₁ τ₁ (m₁ ω + ε₁ ω)
        then m₁ ω else m₂ ω)) ∂P =
      n₁ * μ₁ + n₂ * μ₂ + (N - n₁ - n₂) * rollValue μ₁ μ₂ (vA1 σ₁ σ₂ τ₁ τ₂) := by
  have i₁ : Integrable m₁ P := h.law_m₁.hasGaussianLaw.integrable
  have i₂ : Integrable m₂ P := h.law_m₂.hasGaussianLaw.integrable
  have e₁ := h.law_ε₁.aemeasurable
  have e₂ := h.law_ε₂.aemeasurable
  have hp : ∀ μ σ τ : ℝ, Measurable (postMean μ σ τ) := fun μ σ τ ↦ by unfold postMean; fun_prop
  have i₃ : Integrable (fun ω ↦ if postMean μ₂ σ₂ τ₂ (m₂ ω + ε₂ ω) <
      postMean μ₁ σ₁ τ₁ (m₁ ω + ε₁ ω) then m₁ ω else m₂ ω) P := integrable_deployed i₁ i₂
    ((hp μ₁ σ₁ τ₁).comp_aemeasurable (i₁.aemeasurable.add e₁))
    ((hp μ₂ σ₂ τ₂).comp_aemeasurable (i₂.aemeasurable.add e₂))
  have hroll := prop_A1 m₁ m₂ ε₁ ε₂ hσ₁ hσ₂ hτ₁ hτ₂ h.indep h.law_m₁ h.law_m₂ h.law_ε₁ h.law_ε₂
  have i₁₂ : Integrable (fun ω ↦ n₁ * m₁ ω + n₂ * m₂ ω) P := (i₁.const_mul _).add (i₂.const_mul _)
  rw [integral_add i₁₂ (i₃.const_mul _), integral_add (i₁.const_mul _) (i₂.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, mean_of_hasLaw h.law_m₁,
    mean_of_hasLaw h.law_m₂]
  congr 2

/-- The `v` of Eq. (18) in terms of `info`. -/
lemma vA1_eq_info (σ₁ σ₂ : ℝ) {s n₁ n₂ : ℝ} (hs : 0 < s) (h₁ : 0 < n₁) (h₂ : 0 < n₂) :
    vA1 σ₁ σ₂ (s / √n₁) (s / √n₂) = √(info σ₁ s n₁ + info σ₂ s n₂) := by
  rw [vA1, info_eq hs h₁, info_eq hs h₂, div_pow, div_pow, sq_sqrt h₁.le, sq_sqrt h₂.le]

lemma gaussianPDFReal_zero : gaussianPDFReal 0 1 0 = (√(2 * π))⁻¹ := by
  rw [← smoothedRelu_zero, smoothedRelu_eq_gaussianPDFReal_add_mul_cdf]; ring

/-- With equal prior means, the roll-stage value is `μ + v/√(2π)`. -/
lemma rollValue_self (μ v : ℝ) : rollValue μ μ v = μ + v / √(2 * π) := by
  rw [rollValue, sub_self, zero_div, zero_mul, add_zero, gaussianPDFReal_zero]; ring

variable {μ σ s n₁ n₂ : ℝ}

/-- **With a common prior mean, the expected total profit is `profitEq`**, the objective of
Proposition C.1. -/
theorem expected_profit_eqMeans [IsProbabilityMeasure P]
    (h : TestRollModel P m₁ m₂ ε₁ ε₂ μ μ σ₁ σ₂ (s / √n₁) (s / √n₂)) (hσ₁ : 0 < σ₁)
    (hσ₂ : 0 < σ₂) (hs : 0 < s) (h₁ : 0 < n₁) (h₂ : 0 < n₂) (N : ℝ) :
    ∫ ω, (n₁ * m₁ ω + n₂ * m₂ ω + (N - n₁ - n₂) *
      (if postMean μ σ₂ (s / √n₂) (m₂ ω + ε₂ ω) < postMean μ σ₁ (s / √n₁) (m₁ ω + ε₁ ω)
        then m₁ ω else m₂ ω)) ∂P = profitEq μ σ₁ σ₂ s N n₁ n₂ := by
  rw [expected_total_profit h hσ₁ hσ₂ (by positivity) (by positivity), rollValue_self,
    vA1_eq_info σ₁ σ₂ hs h₁ h₂, profitEq]
  ring

/-- **Eq. (9), repaired, with Eq. (7):** under rule (8) and symmetric priors, the expected total
profit is `profitSym`, for any `n₁, n₂ > 0`. -/
theorem expected_profit_symmetric [IsProbabilityMeasure P]
    (h : TestRollModel P m₁ m₂ ε₁ ε₂ μ μ σ σ (s / √n₁) (s / √n₂)) (hσ : 0 < σ) (hs : 0 < s)
    (h₁ : 0 < n₁) (h₂ : 0 < n₂) (N : ℝ) :
    ∫ ω, (n₁ * m₁ ω + n₂ * m₂ ω + (N - n₁ - n₂) *
      (if postMean μ σ (s / √n₂) (m₂ ω + ε₂ ω) < postMean μ σ (s / √n₁) (m₁ ω + ε₁ ω)
        then m₁ ω else m₂ ω)) ∂P = profitSym μ σ s N n₁ n₂ :=
  expected_profit_eqMeans h hσ hσ hs h₁ h₂ N

/-- The expected roll-stage profit per customer under rule (8) and symmetric priors:
`μ + √(info n₁ + info n₂)/√(2π)`. -/
theorem expected_roll_symmetric [IsProbabilityMeasure P]
    (h : TestRollModel P m₁ m₂ ε₁ ε₂ μ μ σ σ (s / √n₁) (s / √n₂)) (hσ : 0 < σ) (hs : 0 < s)
    (h₁ : 0 < n₁) (h₂ : 0 < n₂) :
    ∫ ω, (if postMean μ σ (s / √n₂) (m₂ ω + ε₂ ω) < postMean μ σ (s / √n₁) (m₁ ω + ε₁ ω)
        then m₁ ω else m₂ ω) ∂P = μ + √(info σ s n₁ + info σ s n₂) / √(2 * π) := by
  rw [prop_A1 m₁ m₂ ε₁ ε₂ hσ hσ (by positivity) (by positivity) h.indep h.law_m₁ h.law_m₂ h.law_ε₁
    h.law_ε₂, rollValue_self, vA1_eq_info σ σ hs h₁ h₂]

/-- **Eq. (9) understates rule (8)'s expected roll-stage profit whenever `n₁ ≠ n₂`.** -/
theorem printed_eq9_lt [IsProbabilityMeasure P]
    (h : TestRollModel P m₁ m₂ ε₁ ε₂ μ μ σ σ (s / √n₁) (s / √n₂)) (hσ : 0 < σ) (hs : 0 < s)
    (h₁ : 0 < n₁) (h₂ : 0 < n₂) (hne : n₁ ≠ n₂) :
    μ + rollGainPrinted σ s n₁ n₂ <
      ∫ ω, (if postMean μ σ (s / √n₂) (m₂ ω + ε₂ ω) < postMean μ σ (s / √n₁) (m₁ ω + ε₁ ω)
        then m₁ ω else m₂ ω) ∂P := by
  rw [expected_roll_symmetric h hσ hs h₁ h₂]
  linarith [rollGainPrinted_lt hσ hs h₁ h₂ hne]

/-- Eq. (9) is exact when `n₁ = n₂`. -/
theorem printed_eq9_diag [IsProbabilityMeasure P] {n : ℝ}
    (h : TestRollModel P m₁ m₂ ε₁ ε₂ μ μ σ σ (s / √n) (s / √n)) (hσ : 0 < σ) (hs : 0 < s)
    (hn : 0 < n) :
    ∫ ω, (if postMean μ σ (s / √n) (m₂ ω + ε₂ ω) < postMean μ σ (s / √n) (m₁ ω + ε₁ ω)
        then m₁ ω else m₂ ω) ∂P = μ + rollGainPrinted σ s n n := by
  rw [expected_roll_symmetric h hσ hs hn hn, rollGainPrinted_diag hσ hs hn]

/-- **Counterexample to Eq. (9):** at `μ = 0`, `σ = s = 1`, `n₁ = 1`, `n₂ = 3` there is a model in
which rule (8)'s expected roll-stage profit per customer is not the printed one. -/
theorem printed_eq9_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (m₁ m₂ ε₁ ε₂ : Ω → ℝ),
      IsProbabilityMeasure P ∧ TestRollModel P m₁ m₂ ε₁ ε₂ 0 0 1 1 (1 / √1) (1 / √3) ∧
      ∫ ω, (if postMean 0 1 (1 / √3) (m₂ ω + ε₂ ω) < postMean 0 1 (1 / √1) (m₁ ω + ε₁ ω)
        then m₁ ω else m₂ ω) ∂P ≠ 0 + rollGainPrinted 1 1 1 3 := by
  obtain ⟨Ω, mΩ, P, m₁, m₂, ε₁, ε₂, hP, h⟩ := exists_testRollModel 0 0 1 1 (1 / √1) (1 / √3)
  exact ⟨Ω, mΩ, P, m₁, m₂, ε₁, ε₂, hP, h,
    (printed_eq9_lt h one_pos one_pos one_pos (by norm_num) (by norm_num)).ne'⟩

/-! ### "Pick the winner" -/

/-- **Eq. (9) is the expected roll-stage profit of "pick the winner"**, the rule that deploys the
arm with the higher test mean, for any `n₁, n₂ > 0`. -/
theorem pickWinner_roll [IsProbabilityMeasure P]
    (h : TestRollModel P m₁ m₂ ε₁ ε₂ μ μ σ σ (s / √n₁) (s / √n₂)) (hσ : 0 < σ) (hs : 0 < s)
    (h₁ : 0 < n₁) (h₂ : 0 < n₂) :
    ∫ ω, (if m₂ ω + ε₂ ω < m₁ ω + ε₁ ω then m₁ ω else m₂ ω) ∂P =
      μ + rollGainPrinted σ s n₁ n₂ := by
  set V := 2 * σ ^ 2 + (s / √n₁) ^ 2 + (s / √n₂) ^ 2 with hV_def
  have hV : 0 < V := by positivity
  set w := √V with hw_def
  have hw : 0 < w := Real.sqrt_pos.2 hV
  have hw2 : w ^ 2 = V := sq_sqrt hV.le
  set β := 2 * σ ^ 2 / V with hβ
  -- `D = ȳ₂ − ȳ₁` and the residual `R = (m₂ − m₁) − β D`
  set a : Fin 4 → ℝ := ![-1, 1, -1, 1] with ha
  set r : Fin 4 → ℝ := ![-1 + β, 1 - β, β, -β] with hr
  set D : Ω → ℝ := fun ω ↦ a 0 * m₁ ω + a 1 * m₂ ω + a 2 * ε₁ ω + a 3 * ε₂ ω with hD
  set R : Ω → ℝ := fun ω ↦ r 0 * m₁ ω + r 1 * m₂ ω + r 2 * ε₁ ω + r 3 * ε₂ ω with hR
  have hDω : ∀ ω, D ω = (m₂ ω + ε₂ ω) - (m₁ ω + ε₁ ω) := fun ω ↦ by simp [hD, ha]; ring
  have hRω : ∀ ω, R ω = (m₂ ω - m₁ ω) - β * D ω := fun ω ↦ by simp [hD, hR, ha, hr]; ring
  have hpair : HasGaussianLaw (fun ω ↦ (D ω, R ω)) P := h.pair_law a r
  have hcov : cov[D, R; P] = 0 := by
    rw [h.cov_eq a r]
    simp [ha, hr]
    have : β * V = 2 * σ ^ 2 := by rw [hβ]; field_simp
    rw [hV_def] at this
    simp only [div_pow] at this
    linear_combination -this
  have hind : IndepFun D R P := hpair.indepFun_of_covariance_eq_zero hcov
  have hGD : HasGaussianLaw D P := hpair.fst
  have hGR : HasGaussianLaw R P := hpair.snd
  have hED : ∫ ω, D ω ∂P = 0 := by rw [h.mean_eq a]; simp [ha]
  have hER : ∫ ω, R ω ∂P = 0 := by rw [h.mean_eq r]; simp [hr]; ring
  have hVD : Var[D; P] = w ^ 2 := by
    rw [← covariance_self hGD.aemeasurable, h.cov_eq a a, hw2, hV_def]; simp [ha]; ring
  have hlawD : HasLaw D (gaussianReal 0 (w ^ 2).toNNReal) P :=
    ⟨hGD.aemeasurable, by rw [hGD.map_eq_gaussianReal, hED, hVD]⟩
  have hEmax : ∫ ω, max (D ω) 0 ∂P = w * (√(2 * π))⁻¹ := by
    have := integral_max_zero_gaussianReal 0 hw
    rw [zero_div, zero_mul, add_zero, gaussianPDFReal_zero] at this
    rw [← this]
    exact hlawD.integral_comp (f := fun x ↦ max x 0) (by fun_prop)
  set g : ℝ → ℝ := fun x ↦ if x < 0 then 0 else 1 with hg
  have hgm : Measurable g := Measurable.ite measurableSet_Iio measurable_const measurable_const
  have hgR : IndepFun (fun ω ↦ g (D ω)) R P := hind.comp hgm measurable_id
  have hgi : Integrable (fun ω ↦ g (D ω)) P := by
    refine Integrable.of_bound (C := 1)
      (hgm.comp_aemeasurable hGD.aemeasurable).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    simp only [hg]; split_ifs <;> simp
  have hgRi : Integrable (fun ω ↦ g (D ω) * R ω) P := hgR.integrable_mul hgi hGR.integrable
  have hgR0 : ∫ ω, g (D ω) * R ω ∂P = 0 := by
    rw [hgR.integral_fun_mul_eq_mul_integral hgi.aestronglyMeasurable
      hGR.integrable.aestronglyMeasurable, hER, mul_zero]
  have hpt : ∀ ω, (if m₂ ω + ε₂ ω < m₁ ω + ε₁ ω then m₁ ω else m₂ ω) =
      m₁ ω + β * max (D ω) 0 + g (D ω) * R ω := by
    intro ω
    have h1 := hDω ω
    have h2 := hRω ω
    simp only [hg]
    split_ifs with c1 c2 c2
    · rw [max_eq_right c2.le]; ring
    · exact absurd (by linarith) c2
    · exact absurd (by linarith) c1
    · rw [max_eq_left (not_lt.1 c2), h2]; ring
  have i₁ : Integrable m₁ P := h.law_m₁.hasGaussianLaw.integrable
  have iD : Integrable (fun ω ↦ β * max (D ω) 0) P := hGD.integrable.pos_part.const_mul β
  have i₁D : Integrable (fun ω ↦ m₁ ω + β * max (D ω) 0) P := i₁.add iD
  rw [integral_congr_ae (ae_of_all _ hpt), integral_add i₁D hgRi, integral_add i₁ iD,
    integral_const_mul, hEmax, hgR0, mean_of_hasLaw h.law_m₁, add_zero]
  congr 1
  have hVp : 2 * σ ^ 2 + (n₁ + n₂) / (n₁ * n₂) * s ^ 2 = V := by
    rw [hV_def, div_pow, div_pow, sq_sqrt h₁.le, sq_sqrt h₂.le]; field_simp; ring
  rw [rollGainPrinted, hVp, ← hw_def, hβ, ← hw2, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have h20 : 0 < √2 := by positivity
  have hπ : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  field_simp
  linear_combination -h2

/-! ### Equation (8) -/

/-- The quantity that Eq. (8) prints for each arm: `(1/σ² + n/s²)⁻¹ (μ/σ² + ȳ/s²)`. -/
def printedPost (μ σ s n y : ℝ) : ℝ := (1 / σ ^ 2 + n / s ^ 2)⁻¹ * (μ / σ ^ 2 + y / s ^ 2)

/-- **Eq. (8), repaired:** with `n ȳ` in place of `ȳ`, the printed quantity is `postMean`. -/
theorem postMean_eq (μ y : ℝ) {σ s n : ℝ} (hσ : 0 < σ) (hs : 0 < s) (hn : 0 < n) :
    postMean μ σ (s / √n) y = (1 / σ ^ 2 + n / s ^ 2)⁻¹ * (μ / σ ^ 2 + n * y / s ^ 2) := by
  unfold postMean shrink
  rw [div_pow, sq_sqrt hn.le]
  field_simp
  ring

/-- **`postMean` is the posterior mean:** for independent `m ~ N(μ, σ²)` and `ε ~ N(0, τ²)`, it is
the conditional expectation of `m` given the test mean `m + ε`. -/
theorem condExp_postMean [IsProbabilityMeasure P] {m ε : Ω → ℝ} {μ σ τ : ℝ} (hσ : 0 < σ)
    (hmm : Measurable m) (hεm : Measurable ε) (hind : IndepFun m ε P)
    (hm : HasLaw m (gaussianReal μ (σ ^ 2).toNNReal) P)
    (hε : HasLaw ε (gaussianReal 0 (τ ^ 2).toNNReal) P) :
    P[m | MeasurableSpace.comap (fun ω ↦ m ω + ε ω) inferInstance] =ᵐ[P]
      fun ω ↦ postMean μ σ τ (m ω + ε ω) := by
  set b := shrink σ τ with hb
  set Y : Ω → ℝ := fun ω ↦ m ω + ε ω with hY
  set R : Ω → ℝ := fun ω ↦ (1 - b) * m ω - b * ε ω with hR
  have hYm : Measurable Y := hmm.add hεm
  have hRm : Measurable R := (hmm.const_mul _).sub (hεm.const_mul _)
  have hGm := hm.hasGaussianLaw
  have hGε := hε.hasGaussianLaw
  have hG : HasGaussianLaw (fun ω ↦ (m ω, ε ω)) P := IndepFun.hasGaussianLaw hGm hGε hind
  have hpair : HasGaussianLaw (fun ω ↦ (R ω, Y ω)) P := by
    have := hG.map ((((1 - b) • ContinuousLinearMap.fst ℝ ℝ ℝ) -
      b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ))
    convert this using 1
    ext ω <;> simp [hR, hY]
  have hL := hGm.memLp_two
  have hLε := hGε.memLp_two
  have hcov : cov[R, Y; P] = 0 := by
    have e1 : cov[R, Y; P] = (1 - b) * Var[m; P] - b * Var[ε; P] := by
      have h0 := hind.covariance_eq_zero hL hLε
      have h0' : cov[ε, m; P] = 0 := by rw [covariance_comm]; exact h0
      have hR' : R = (fun ω ↦ (1 - b) * m ω) - fun ω ↦ b * ε ω := rfl
      have hY' : Y = m + ε := rfl
      rw [hR', hY', covariance_sub_left (hL.const_mul _) (hLε.const_mul _) (hL.add hLε),
        covariance_add_right (hL.const_mul _) hL hLε,
        covariance_add_right (hLε.const_mul _) hL hLε, covariance_const_mul_left,
        covariance_const_mul_left, covariance_const_mul_left, covariance_const_mul_left, h0, h0',
        covariance_self hGm.aemeasurable, covariance_self hGε.aemeasurable]
      ring
    rw [e1, var_of_hasLaw hm, var_of_hasLaw hε, hb, shrink]
    field_simp
    ring
  have hindR : IndepFun R Y P := hpair.indepFun_of_covariance_eq_zero hcov
  have hER : ∫ ω, R ω ∂P = (1 - b) * μ := by
    simp only [hR]
    rw [integral_sub (hGm.integrable.const_mul _) (hGε.integrable.const_mul _), integral_const_mul,
      integral_const_mul, mean_of_hasLaw hm, mean_of_hasLaw hε]
    ring
  have hle : MeasurableSpace.comap Y inferInstance ≤ mΩ := hYm.comap_le
  have hdec : m = (fun ω ↦ b * Y ω) + R := by
    ext ω; simp only [hY, hR, Pi.add_apply]; ring
  have hbY : StronglyMeasurable[MeasurableSpace.comap Y inferInstance] fun ω ↦ b * Y ω :=
    ((comap_measurable Y).const_mul b).stronglyMeasurable
  have hYi : Integrable (fun ω ↦ b * Y ω) P := (hGm.integrable.add hGε.integrable).const_mul b
  have hRi : Integrable R P := hpair.fst.integrable
  have h1 := condExp_add hYi hRi (MeasurableSpace.comap Y inferInstance)
  have h2 : P[R | MeasurableSpace.comap Y inferInstance] =ᵐ[P] fun _ ↦ ∫ ω, R ω ∂P :=
    condExp_indep_eq hRm.comap_le hle (comap_measurable R).stronglyMeasurable hindR
  rw [← hdec] at h1
  filter_upwards [h1, h2] with ω h3 h4
  rw [h3, Pi.add_apply, h4, hER, condExp_of_stronglyMeasurable hle hbY hYi]
  simp only [postMean, hY, ← hb]
  ring

/-- **The residual `m_j − X_j` is orthogonal to functions of the test data.** For bounded
measurable `f`, `E[f(ȳ₁, ȳ₂)(m_j − X_j)] = 0`, where `X_j` is the posterior mean of arm `j`. -/
theorem integral_mul_residual [IsProbabilityMeasure P]
    (h : TestRollModel P m₁ m₂ ε₁ ε₂ μ₁ μ₂ σ₁ σ₂ τ₁ τ₂) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    {f : ℝ × ℝ → ℝ} (hf : Measurable f) (hf1 : ∀ p, |f p| ≤ 1) :
    (Integrable (fun ω ↦ f (m₁ ω + ε₁ ω, m₂ ω + ε₂ ω) *
        (m₁ ω - postMean μ₁ σ₁ τ₁ (m₁ ω + ε₁ ω))) P ∧
      ∫ ω, f (m₁ ω + ε₁ ω, m₂ ω + ε₂ ω) * (m₁ ω - postMean μ₁ σ₁ τ₁ (m₁ ω + ε₁ ω)) ∂P = 0) ∧
    (Integrable (fun ω ↦ f (m₁ ω + ε₁ ω, m₂ ω + ε₂ ω) *
        (m₂ ω - postMean μ₂ σ₂ τ₂ (m₂ ω + ε₂ ω))) P ∧
      ∫ ω, f (m₁ ω + ε₁ ω, m₂ ω + ε₂ ω) * (m₂ ω - postMean μ₂ σ₂ τ₂ (m₂ ω + ε₂ ω)) ∂P = 0) := by
  set b₁ := shrink σ₁ τ₁ with hb₁d
  set b₂ := shrink σ₂ τ₂ with hb₂d
  have hGW : HasGaussianLaw (fun ω ↦ (![m₁, m₂, ε₁, ε₂] · ω)) P :=
    iIndepFun.hasGaussianLaw h.hasGaussianLaw_apply h.indep
  set A : Fin 4 → Fin 4 → ℝ :=
    ![![1 - b₁, 0, -b₁, 0], ![0, 1 - b₂, 0, -b₂], ![1, 0, 1, 0], ![0, 1, 0, 1]] with hA
  set V : Fin 4 → Ω → ℝ := fun i ω ↦ ∑ k, A i k * ![m₁, m₂, ε₁, ε₂] k ω with hV
  have hb₁ : (1 - b₁) * σ₁ ^ 2 - b₁ * τ₁ ^ 2 = 0 := by
    simp only [b₁, shrink]; field_simp; ring
  have hb₂ : (1 - b₂) * σ₂ ^ 2 - b₂ * τ₂ ^ 2 = 0 := by
    simp only [b₂, shrink]; field_simp; ring
  have hVf : ∀ i, V i = fun ω ↦ A i 0 * m₁ ω + A i 1 * m₂ ω + A i 2 * ε₁ ω + A i 3 * ε₂ ω := by
    intro i; ext ω; simp [hV, Fin.sum_univ_four]
  have hcov : ∀ i j, i ≠ j → cov[V i, V j; P] = 0 := by
    intro i j hij
    rw [hVf, hVf, h.cov_eq]
    fin_cases i <;> fin_cases j <;> simp [A] at hij ⊢ <;> linarith [hb₁, hb₂]
  have hGV : HasGaussianLaw (fun ω ↦ (V · ω)) P := hasGaussianLaw_mat hGW A
  have hindV : iIndepFun V P := hGV.iIndepFun_of_covariance_eq_zero hcov
  have hVm : ∀ i, AEMeasurable (V i) P := fun i ↦ (hGV.eval i).aemeasurable
  have hV2 : ∀ ω, V 2 ω = m₁ ω + ε₁ ω := fun ω ↦ by rw [hVf]; simp [A]
  have hV3 : ∀ ω, V 3 ω = m₂ ω + ε₂ ω := fun ω ↦ by rw [hVf]; simp [A]
  have key : ∀ (i : Fin 4) (c : ℝ), 2 ≠ i → 3 ≠ i → ∫ ω, V i ω ∂P = c →
      Integrable (fun ω ↦ f (V 2 ω, V 3 ω) * (V i ω - c)) P ∧
        ∫ ω, f (V 2 ω, V 3 ω) * (V i ω - c) ∂P = 0 := by
    intro i c h2 h3 hE
    have hY : IndepFun (fun ω ↦ (V 2 ω, V 3 ω)) (V i) P :=
      hindV.indepFun_prodMk₀ hVm 2 3 i h2 h3
    have hYc : IndepFun (fun ω ↦ f (V 2 ω, V 3 ω)) (fun ω ↦ V i ω - c) P :=
      hY.comp hf (measurable_id.sub_const _)
    have hfi : Integrable (fun ω ↦ f (V 2 ω, V 3 ω)) P :=
      Integrable.of_bound (C := 1)
        (hf.comp_aemeasurable ((hVm 2).prodMk (hVm 3))).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ hf1 _)
    have hVi : Integrable (V i) P := (hGV.eval i).integrable
    have hVc : Integrable (fun ω ↦ V i ω - c) P := hVi.sub (integrable_const _)
    refine ⟨hYc.integrable_mul hfi hVc, ?_⟩
    rw [hYc.integral_fun_mul_eq_mul_integral hfi.aestronglyMeasurable hVc.aestronglyMeasurable,
      integral_sub hVi (integrable_const _), hE]
    simp
  have hE0 : ∫ ω, V 0 ω ∂P = (1 - b₁) * μ₁ := by rw [hVf, h.mean_eq]; simp [A]
  have hE1 : ∫ ω, V 1 ω ∂P = (1 - b₂) * μ₂ := by rw [hVf, h.mean_eq]; simp [A]
  have r0 : ∀ ω, V 0 ω - (1 - b₁) * μ₁ = m₁ ω - postMean μ₁ σ₁ τ₁ (m₁ ω + ε₁ ω) := fun ω ↦ by
    rw [hVf]; simp only [postMean, ← hb₁d]; simp [A]; ring
  have r1 : ∀ ω, V 1 ω - (1 - b₂) * μ₂ = m₂ ω - postMean μ₂ σ₂ τ₂ (m₂ ω + ε₂ ω) := fun ω ↦ by
    rw [hVf]; simp only [postMean, ← hb₂d]; simp [A]; ring
  have k0 := key 0 _ (by decide) (by decide) hE0
  have k1 := key 1 _ (by decide) (by decide) hE1
  simp only [r0, r1, hV2, hV3] at k0 k1
  exact ⟨k0, k1⟩

/-- **Deploying the arm with the higher posterior mean is optimal.** Any other (possibly randomized)
measurable rule, which deploys arm 1 with probability `g(ȳ₁, ȳ₂)`, earns no more in expectation. -/
theorem postMean_rule_optimal [IsProbabilityMeasure P]
    (h : TestRollModel P m₁ m₂ ε₁ ε₂ μ₁ μ₂ σ₁ σ₂ τ₁ τ₂) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    {g : ℝ × ℝ → ℝ} (hg : Measurable g) (hg0 : ∀ p, 0 ≤ g p) (hg1 : ∀ p, g p ≤ 1) :
    ∫ ω, (g (m₁ ω + ε₁ ω, m₂ ω + ε₂ ω) * m₁ ω +
        (1 - g (m₁ ω + ε₁ ω, m₂ ω + ε₂ ω)) * m₂ ω) ∂P ≤
      ∫ ω, (if postMean μ₂ σ₂ τ₂ (m₂ ω + ε₂ ω) < postMean μ₁ σ₁ τ₁ (m₁ ω + ε₁ ω)
        then m₁ ω else m₂ ω) ∂P := by
  have hp : ∀ μ σ τ : ℝ, Measurable (postMean μ σ τ) := fun μ σ τ ↦ by unfold postMean; fun_prop
  have i₁ : Integrable m₁ P := h.law_m₁.hasGaussianLaw.integrable
  have i₂ : Integrable m₂ P := h.law_m₂.hasGaussianLaw.integrable
  have e₁ := h.law_ε₁.aemeasurable
  have e₂ := h.law_ε₂.aemeasurable
  set γ : ℝ × ℝ → ℝ := fun p ↦
    if postMean μ₂ σ₂ τ₂ p.2 < postMean μ₁ σ₁ τ₁ p.1 then 1 else 0 with hγ
  have hγm : Measurable γ :=
    Measurable.ite (measurableSet_lt ((hp _ _ _).comp measurable_snd)
      ((hp _ _ _).comp measurable_fst)) measurable_const measurable_const
  set f : ℝ × ℝ → ℝ := fun p ↦ γ p - g p with hfd
  have hf1 : ∀ p, |f p| ≤ 1 := fun p ↦ by
    have a := hg0 p
    have b := hg1 p
    simp only [hfd, hγ]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  obtain ⟨⟨j₁, z₁⟩, ⟨j₂, z₂⟩⟩ := integral_mul_residual h hσ₁ hσ₂ (hγm.sub hg) hf1
  have hYm : AEMeasurable (fun ω ↦ (m₁ ω + ε₁ ω, m₂ ω + ε₂ ω)) P :=
    (i₁.aemeasurable.add e₁).prodMk (i₂.aemeasurable.add e₂)
  have hgi : AEStronglyMeasurable (fun ω ↦ g (m₁ ω + ε₁ ω, m₂ ω + ε₂ ω)) P :=
    (hg.comp_aemeasurable hYm).aestronglyMeasurable
  have iL : Integrable (fun ω ↦ g (m₁ ω + ε₁ ω, m₂ ω + ε₂ ω) * m₁ ω +
      (1 - g (m₁ ω + ε₁ ω, m₂ ω + ε₂ ω)) * m₂ ω) P := by
    refine (i₁.bdd_mul (c := 1) hgi (ae_of_all _ fun ω ↦ ?_)).add
      (i₂.bdd_mul (c := 1) (aestronglyMeasurable_const.sub hgi) (ae_of_all _ fun ω ↦ ?_)) <;>
    · have a := hg0 (m₁ ω + ε₁ ω, m₂ ω + ε₂ ω)
      have b := hg1 (m₁ ω + ε₁ ω, m₂ ω + ε₂ ω)
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith
  have iR : Integrable (fun ω ↦ if postMean μ₂ σ₂ τ₂ (m₂ ω + ε₂ ω) <
      postMean μ₁ σ₁ τ₁ (m₁ ω + ε₁ ω) then m₁ ω else m₂ ω) P := integrable_deployed i₁ i₂
    ((hp μ₁ σ₁ τ₁).comp_aemeasurable (i₁.aemeasurable.add e₁))
    ((hp μ₂ σ₂ τ₂).comp_aemeasurable (i₂.aemeasurable.add e₂))
  rw [← sub_nonneg, ← integral_sub iR iL]
  have hR0 := (integral_sub j₁ j₂).trans (by rw [z₁, z₂, sub_zero])
  rw [← hR0]
  refine integral_mono (j₁.sub j₂) (iR.sub iL) fun ω ↦ ?_
  have a := hg0 (m₁ ω + ε₁ ω, m₂ ω + ε₂ ω)
  have b := hg1 (m₁ ω + ε₁ ω, m₂ ω + ε₂ ω)
  simp only [Pi.sub_apply, hγ]
  split_ifs with c
  · nlinarith [mul_nonneg (sub_nonneg.2 b) (sub_nonneg.2 c.le)]
  · nlinarith [mul_nonneg a (sub_nonneg.2 (not_lt.1 c))]

/-- **Eq. (8) as printed can deploy the wrong arm.** At `μ = σ = s = 1`, `n₁ = 1`, `n₂ = 3` and test
means `ȳ₁ = ȳ₂ = 2`, the posterior means are `3/2 < 7/4`, so arm 2 is better, but the printed
quantities are `3/2 > 3/4`, which deploys arm 1. -/
theorem printedPost_counterexample :
    postMean 1 1 (1 / √1) 2 < postMean 1 1 (1 / √3) 2 ∧
      printedPost 1 1 1 3 2 < printedPost 1 1 1 1 2 := by
  constructor
  · rw [postMean_eq 1 2 one_pos one_pos one_pos, postMean_eq 1 2 one_pos one_pos three_pos]
    norm_num
  · norm_num [printedPost]

/-! ### Section 3: the mean absolute difference -/

omit mΩ in
/-- **Section 3's half-normal mean, corrected:** for independent `m₁, m₂ ~ N(μ, σ²)`,
`E|m₁ − m₂| = 2σ/√π`. The paper prints `√2 σ/√π`, which is the value for `N(0, σ²)`. -/
theorem mean_abs_diff {mΩ : MeasurableSpace Ω} {P : Measure Ω} (hσ : 0 < σ)
    (hind : IndepFun m₁ m₂ P) (h₁ : HasLaw m₁ (gaussianReal μ (σ ^ 2).toNNReal) P)
    (h₂ : HasLaw m₂ (gaussianReal μ (σ ^ 2).toNNReal) P) :
    ∫ ω, |m₁ ω - m₂ ω| ∂P = 2 * σ / √π ∧ √2 / √π * σ < ∫ ω, |m₁ ω - m₂ ω| ∂P := by
  have i₁ : Integrable m₁ P := h₁.hasGaussianLaw.integrable
  have i₂ : Integrable m₂ P := h₂.hasGaussianLaw.integrable
  have imax : Integrable (fun ω ↦ 2 * max (m₁ ω) (m₂ ω)) P := (i₁.sup i₂).const_mul 2
  have hpt : ∀ ω, |m₁ ω - m₂ ω| = 2 * max (m₁ ω) (m₂ ω) - (m₁ ω + m₂ ω) := fun ω ↦ by
    rcases le_total (m₁ ω) (m₂ ω) with h | h
    · rw [max_eq_right h, abs_of_nonpos (by linarith)]; ring
    · rw [max_eq_left h, abs_of_nonneg (by linarith)]; ring
  have i₁₂ : Integrable (fun ω ↦ m₁ ω + m₂ ω) P := i₁.add i₂
  have hval : ∫ ω, |m₁ ω - m₂ ω| ∂P = 2 * σ / √π := by
    rw [integral_congr_ae (ae_of_all _ hpt), integral_sub imax i₁₂, integral_const_mul,
      prop_A4_pi m₁ m₂ hσ hind h₁ h₂, integral_add i₁ i₂, mean_of_hasLaw h₁, mean_of_hasLaw h₂]
    ring
  refine ⟨hval, ?_⟩
  rw [hval, div_mul_eq_mul_div]
  have hπ : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have h2 : √2 < 2 := by rw [Real.sqrt_lt' two_pos]; norm_num
  gcongr

/-! ### Section 4.2: the pricing model -/

/-- **The pricing model is not the asymmetric model.** With one price sensitivity `m ~ N(μ, σ²)`,
the arm means `p_j (a − m p_j)` are not independent, for any nonzero prices. -/
theorem pricing_not_indep [IsProbabilityMeasure P] {m : Ω → ℝ} {p₁ p₂ : ℝ} (a : ℝ) (hσ : 0 < σ)
    (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) (hm : HasLaw m (gaussianReal μ (σ ^ 2).toNNReal) P) :
    ¬ IndepFun (fun ω ↦ p₁ * (a - m ω * p₁)) (fun ω ↦ p₂ * (a - m ω * p₂)) P := by
  intro h
  have hL := hm.hasGaussianLaw.memLp_two
  have hf : ∀ p : ℝ, (fun ω ↦ p * (a - m ω * p)) = fun ω ↦ p * a + (-p ^ 2) * m ω := fun p ↦ by
    ext ω; ring
  rw [hf, hf] at h
  have hc := h.covariance_eq_zero ((memLp_const _).add (hL.const_mul _))
    ((memLp_const _).add (hL.const_mul _))
  rw [covariance_const_add_left ((hL.const_mul _).integrable one_le_two),
    covariance_const_add_right ((hL.const_mul _).integrable one_le_two), covariance_const_mul_left,
    covariance_const_mul_right, covariance_self hm.aemeasurable, var_of_hasLaw hm] at hc
  have : 0 < p₁ ^ 2 * (p₂ ^ 2 * σ ^ 2) := by positivity
  linarith

/-! ### The orthant probability of a Gaussian pair -/

/-- A Gaussian variable with positive variance is almost surely nonzero. -/
lemma ae_ne_zero_of_gaussian {S : Ω → ℝ} (hG : HasGaussianLaw S P) (hv : 0 < Var[S; P]) :
    ∀ᵐ ω ∂P, S ω ≠ 0 := by
  have hv' : Var[S; P].toNNReal ≠ 0 := by simpa using hv
  have := nullSingletonClass_gaussianReal (μ := ∫ ω, S ω ∂P) hv'
  have h0 : ∀ᵐ x ∂P.map S, x ≠ 0 := by
    rw [hG.map_eq_gaussianReal, ae_iff]
    simp
  exact ae_of_ae_map hG.aemeasurable h0

/-- **Sheppard's formula for a centered Gaussian pair**, from PaperLib's quadrant
probability of a multivariate Gaussian:
`P(S ≤ 0, T ≤ 0) = 1/4 + arcsin(cov(S, T)/(sd S · sd T))/(2π)`. -/
theorem quadrant_real [IsProbabilityMeasure P] {S T : Ω → ℝ}
    (hG : HasGaussianLaw (fun ω ↦ (S ω, T ω)) P) (hS : ∫ ω, S ω ∂P = 0) (hT : ∫ ω, T ω ∂P = 0)
    (vS : 0 < Var[S; P]) (vT : 0 < Var[T; P]) :
    P.real {ω | S ω ≤ 0 ∧ T ω ≤ 0} =
      1 / 4 + arcsin (cov[S, T; P] / (√Var[S; P] * √Var[T; P])) / (2 * π) := by
  have hSL := hG.fst.memLp_two
  have hTL := hG.snd.memLp_two
  set K : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![Var[S; P], cov[S, T; P]], ![cov[S, T; P], Var[T; P]]] with hK
  have hvar : ∀ x y : ℝ, Var[fun ω ↦ x * S ω + y * T ω; P] =
      x ^ 2 * Var[S; P] + 2 * (x * y) * cov[S, T; P] + y ^ 2 * Var[T; P] := by
    intro x y
    rw [variance_fun_add (hSL.const_mul x) (hTL.const_mul y), variance_const_mul,
      variance_const_mul, covariance_const_mul_left, covariance_const_mul_right]
    ring
  have hKpsd : K.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [hK], fun x ↦ ?_⟩
    have h0 := variance_nonneg (fun ω ↦ x 0 * S ω + x 1 * T ω) P
    rw [hvar] at h0
    simp [hK, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    linarith
  set Z : Ω → EuclideanSpace ℝ (Fin 2) := fun ω ↦ WithLp.toLp 2 ![S ω, T ω] with hZ
  have hGZ : HasGaussianLaw Z P := by
    have := hG.map
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.pi ![ContinuousLinearMap.fst ℝ ℝ ℝ, ContinuousLinearMap.snd ℝ ℝ ℝ])
    convert this using 1
    ext ω i
    fin_cases i <;> simp [hZ]
  have hin : ∀ (t : EuclideanSpace ℝ (Fin 2)) ω, ⟪t, Z ω⟫ = t 0 * S ω + t 1 * T ω := by
    intro t ω
    simp [hZ, PiLp.inner_apply, Fin.sum_univ_two]
    ring
  have hmap : P.map Z = multivariateGaussian 0 K := by
    have := hGZ.isGaussian_map
    apply Measure.ext_of_charFun
    ext t
    rw [hGZ.charFun_map_eq, charFun_multivariateGaussian hKpsd]
    simp_rw [hin]
    rw [hvar, integral_add (hG.fst.integrable.const_mul _) (hG.snd.integrable.const_mul _),
      integral_const_mul, integral_const_mul, hS, hT]
    congr 1
    simp [hK, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  have hKe : ∀ (i j : Fin 2), ⟪EuclideanSpace.single i (1 : ℝ),
      Matrix.toEuclideanCLM (𝕜 := ℝ) K (EuclideanSpace.single j 1)⟫ = K i j := by
    intro i j
    rw [EuclideanSpace.inner_single_left, Matrix.ofLp_toEuclideanCLM]
    simp
  have hquad := measureReal_multivariateGaussian_inner_nonpos_and_inner_nonpos hKpsd
    (u := EuclideanSpace.single 0 1) (v := EuclideanSpace.single 1 1)
    (by rw [hKe]; simpa [hK] using vS) (by rw [hKe]; simpa [hK] using vT)
  simp only [hKe] at hquad
  have hhalf (i : Fin 2) : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) |
      ⟪EuclideanSpace.single i (1 : ℝ), x⟫ ≤ 0} :=
    measurableSet_le (continuous_const.inner continuous_id).measurable measurable_const
  have hset : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) |
      ⟪EuclideanSpace.single 0 (1 : ℝ), x⟫ ≤ 0 ∧ ⟪EuclideanSpace.single 1 (1 : ℝ), x⟫ ≤ 0} :=
    (hhalf 0).inter (hhalf 1)
  rw [← hmap, map_measureReal_apply_of_aemeasurable hGZ.aemeasurable hset] at hquad
  simpa [hZ, hK, EuclideanSpace.inner_single_left] using hquad

/-! ### Corollary A.3 and Equation (12): the error rate -/

/-- The expected error rate as printed in Eq. (12) and Corollary A.3:
`1/4 − arctan((√2 σ/s) √(n₁ n₂/(n₁ + n₂)))/(2π)`. -/
def errorPrinted (σ s n₁ n₂ : ℝ) : ℝ :=
  1 / 4 - 1 / (2 * π) * arctan (√2 * σ / s * √(n₁ * n₂ / (n₁ + n₂)))

/-- Joint error probabilities of the rule that deploys arm 1 when `b₁(m₁ + ε₁) > b₂(m₂ + ε₂)`, with
centered priors. -/
theorem weighted_joint_error [IsProbabilityMeasure P]
    (h : TestRollModel P m₁ m₂ ε₁ ε₂ 0 0 σ σ τ₁ τ₂) (hσ : 0 < σ) {b₁ b₂ ρ : ℝ} (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) (hρ : ρ = (b₁ + b₂) * σ ^ 2 /
      (√(b₁ ^ 2 * (σ ^ 2 + τ₁ ^ 2) + b₂ ^ 2 * (σ ^ 2 + τ₂ ^ 2)) * √(2 * σ ^ 2))) :
    P.real {ω | b₂ * (m₂ ω + ε₂ ω) < b₁ * (m₁ ω + ε₁ ω) ∧ m₁ ω < m₂ ω} =
        1 / 4 - arcsin ρ / (2 * π) ∧
      P.real {ω | ¬ b₂ * (m₂ ω + ε₂ ω) < b₁ * (m₁ ω + ε₁ ω) ∧ m₂ ω < m₁ ω} =
        1 / 4 - arcsin ρ / (2 * π) := by
  have key : ∀ e : ℝ, e ^ 2 = 1 → ∀ E : Set Ω,
      (∀ ω, e * (b₂ * (m₂ ω + ε₂ ω) - b₁ * (m₁ ω + ε₁ ω)) ≠ 0 → e * (m₁ ω - m₂ ω) ≠ 0 →
        (ω ∈ E ↔ e * (b₂ * (m₂ ω + ε₂ ω) - b₁ * (m₁ ω + ε₁ ω)) ≤ 0 ∧ e * (m₁ ω - m₂ ω) ≤ 0)) →
      P.real E = 1 / 4 - arcsin ρ / (2 * π) := by
    intro e he E hE
    set a : Fin 4 → ℝ := ![-(e * b₁), e * b₂, -(e * b₁), e * b₂] with ha
    set c : Fin 4 → ℝ := ![e, -e, 0, 0] with hc
    set S : Ω → ℝ := fun ω ↦ a 0 * m₁ ω + a 1 * m₂ ω + a 2 * ε₁ ω + a 3 * ε₂ ω with hS
    set T : Ω → ℝ := fun ω ↦ c 0 * m₁ ω + c 1 * m₂ ω + c 2 * ε₁ ω + c 3 * ε₂ ω with hT
    have hSω : ∀ ω, S ω = e * (b₂ * (m₂ ω + ε₂ ω) - b₁ * (m₁ ω + ε₁ ω)) := fun ω ↦ by
      simp [hS, ha]; ring
    have hTω : ∀ ω, T ω = e * (m₁ ω - m₂ ω) := fun ω ↦ by simp [hT, hc]; ring
    have hG : HasGaussianLaw (fun ω ↦ (S ω, T ω)) P := h.pair_law a c
    have vS : Var[S; P] = b₁ ^ 2 * (σ ^ 2 + τ₁ ^ 2) + b₂ ^ 2 * (σ ^ 2 + τ₂ ^ 2) := by
      rw [← covariance_self hG.fst.aemeasurable, h.cov_eq a a]
      simp [ha]
      linear_combination (b₁ ^ 2 * (σ ^ 2 + τ₁ ^ 2) + b₂ ^ 2 * (σ ^ 2 + τ₂ ^ 2)) * he
    have vT : Var[T; P] = 2 * σ ^ 2 := by
      rw [← covariance_self hG.snd.aemeasurable, h.cov_eq c c]
      simp [hc]
      linear_combination (2 * σ ^ 2) * he
    have hST : cov[S, T; P] = -((b₁ + b₂) * σ ^ 2) := by
      rw [h.cov_eq a c]
      simp [ha, hc]
      linear_combination (-(b₁ + b₂) * σ ^ 2) * he
    have vS0 : 0 < Var[S; P] := by rw [vS]; positivity
    have vT0 : 0 < Var[T; P] := by rw [vT]; positivity
    have hq := quadrant_real hG (by rw [h.mean_eq a]; simp) (by rw [h.mean_eq c]; simp) vS0 vT0
    rw [hST, vS, vT, neg_div, ← hρ, arcsin_neg] at hq
    rw [show (1 : ℝ) / 4 - arcsin ρ / (2 * π) = 1 / 4 + -arcsin ρ / (2 * π) by ring, ← hq]
    apply measureReal_congr
    filter_upwards [ae_ne_zero_of_gaussian hG.fst vS0, ae_ne_zero_of_gaussian hG.snd vT0]
      with ω h1 h2
    rw [hSω] at h1
    rw [hTω] at h2
    rw [hSω, hTω]
    exact hE ω h1 h2
  constructor
  · refine key 1 (by norm_num) _ fun ω h1 h2 ↦ ?_
    simp only [one_mul] at h1 h2 ⊢
    constructor
    · rintro ⟨h3, h4⟩; constructor <;> linarith
    · rintro ⟨h3, h4⟩
      have h5 := lt_of_le_of_ne h3 h1
      have h6 := lt_of_le_of_ne h4 h2
      constructor <;> linarith
  · refine key (-1) (by norm_num) _ fun ω h1 h2 ↦ ?_
    constructor
    · rintro ⟨h3, h4⟩
      have h5 := not_lt.1 h3
      constructor <;> linarith
    · rintro ⟨h3, h4⟩
      have h6 := lt_of_le_of_ne h4 h2
      constructor
      · intro h7; linarith
      · linarith

/-- Under symmetric priors each arm is the better one with probability `1/2`. -/
lemma better_arm_half [IsProbabilityMeasure P]
    (h : TestRollModel P m₁ m₂ ε₁ ε₂ 0 0 σ σ τ₁ τ₂) (hσ : 0 < σ) :
    P.real {ω | m₁ ω < m₂ ω} = 1 / 2 ∧ P.real {ω | m₂ ω < m₁ ω} = 1 / 2 := by
  have key : ∀ e : ℝ, e ^ 2 = 1 → P.real {ω | e * (m₁ ω - m₂ ω) < 0} = 1 / 2 := by
    intro e he
    set c : Fin 4 → ℝ := ![e, -e, 0, 0] with hc
    set T : Ω → ℝ := fun ω ↦ c 0 * m₁ ω + c 1 * m₂ ω + c 2 * ε₁ ω + c 3 * ε₂ ω with hT
    have hTω : ∀ ω, T ω = e * (m₁ ω - m₂ ω) := fun ω ↦ by simp [hT, hc]; ring
    have hG : HasGaussianLaw (fun ω ↦ (T ω, T ω)) P := h.pair_law c c
    have vT : Var[T; P] = 2 * σ ^ 2 := by
      rw [← covariance_self hG.snd.aemeasurable, h.cov_eq c c]
      simp [hc]
      linear_combination (2 * σ ^ 2) * he
    have vT0 : 0 < Var[T; P] := by rw [vT]; positivity
    have hq := quadrant_real hG (by rw [h.mean_eq c]; simp) (by rw [h.mean_eq c]; simp) vT0 vT0
    rw [covariance_self hG.snd.aemeasurable, Real.mul_self_sqrt vT0.le, div_self vT0.ne',
      arcsin_one] at hq
    have h12 : (1 : ℝ) / 4 + π / 2 / (2 * π) = 1 / 2 := by field_simp; norm_num
    rw [h12] at hq
    rw [← hq]
    apply measureReal_congr
    filter_upwards [ae_ne_zero_of_gaussian hG.snd vT0] with ω h1
    rw [← hTω, and_self]
    exact ⟨le_of_lt, fun h2 ↦ lt_of_le_of_ne h2 h1⟩
  constructor
  · rw [← key 1 (by norm_num)]; congr 1; ext ω; simp
  · rw [← key (-1) (by norm_num)]; congr 1; ext ω; simp

/-- Conditioning on an event of probability `1/2` doubles the joint probability. -/
lemma cond_real_of_half {A E : Set Ω} (hA : NullMeasurableSet A P) (hA2 : P.real A = 1 / 2) :
    (P[|A]).real E = 2 * P.real {ω | ω ∈ E ∧ ω ∈ A} := by
  have h : P[|A] E = (P A)⁻¹ * P (E ∩ A) := by
    rw [ProbabilityTheory.cond, smul_apply, Measure.restrict_apply₀' hA, smul_eq_mul]
  rw [measureReal_def, h, ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def,
    ← measureReal_def, hA2]
  norm_num

/-- Conditional error rates of the rule that deploys arm 1 when `b₁ ȳ₁ > b₂ ȳ₂` (centered
priors). -/
theorem weighted_errorRate [IsProbabilityMeasure P]
    (h : TestRollModel P m₁ m₂ ε₁ ε₂ 0 0 σ σ τ₁ τ₂) (hσ : 0 < σ) {b₁ b₂ ρ : ℝ} (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) (hρ : ρ = (b₁ + b₂) * σ ^ 2 /
      (√(b₁ ^ 2 * (σ ^ 2 + τ₁ ^ 2) + b₂ ^ 2 * (σ ^ 2 + τ₂ ^ 2)) * √(2 * σ ^ 2))) :
    (P[|{ω | m₁ ω < m₂ ω}]).real {ω | b₂ * (m₂ ω + ε₂ ω) < b₁ * (m₁ ω + ε₁ ω)} =
        1 / 2 - arcsin ρ / π ∧
      (P[|{ω | m₂ ω < m₁ ω}]).real {ω | ¬ b₂ * (m₂ ω + ε₂ ω) < b₁ * (m₁ ω + ε₁ ω)} =
        1 / 2 - arcsin ρ / π := by
  have hm₁ := h.law_m₁.aemeasurable
  have hm₂ := h.law_m₂.aemeasurable
  obtain ⟨j₁, j₂⟩ := weighted_joint_error h hσ hb₁ hb₂ hρ
  obtain ⟨a₁, a₂⟩ := better_arm_half h hσ
  rw [cond_real_of_half (nullMeasurableSet_lt hm₁ hm₂) a₁,
    cond_real_of_half (nullMeasurableSet_lt hm₂ hm₁) a₂]
  simp only [Set.mem_ofPred_eq]
  rw [j₁, j₂]
  constructor <;> ring

/-- The correlation between the difference of posterior means and `m₂ − m₁`:
`√(info n₁ + info n₂)/(√2 σ)`. -/
def corrPost (σ s n₁ n₂ : ℝ) : ℝ := √(info σ s n₁ + info σ s n₂) / (√2 * σ)

lemma sqrt_two_mul_sq (hσ : 0 < σ) : √(2 * σ ^ 2) = √2 * σ := by
  rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hσ.le]

/-- Rule (8)'s correlation, from the weights `b_j = σ²/(σ² + s²/n_j)`. -/
lemma corrPost_eq (hσ : 0 < σ) (hs : 0 < s) (h₁ : 0 < n₁) (h₂ : 0 < n₂) :
    corrPost σ s n₁ n₂ = (shrink σ (s / √n₁) + shrink σ (s / √n₂)) * σ ^ 2 /
      (√(shrink σ (s / √n₁) ^ 2 * (σ ^ 2 + (s / √n₁) ^ 2) +
        shrink σ (s / √n₂) ^ 2 * (σ ^ 2 + (s / √n₂) ^ 2)) * √(2 * σ ^ 2)) := by
  have e : ∀ n : ℝ, 0 < n → shrink σ (s / √n) * σ ^ 2 = info σ s n ∧
      shrink σ (s / √n) ^ 2 * (σ ^ 2 + (s / √n) ^ 2) = info σ s n := by
    intro n hn
    rw [info_eq hs hn, shrink, div_pow, sq_sqrt hn.le]
    constructor <;> field_simp
  rw [add_mul, (e n₁ h₁).1, (e n₂ h₂).1, (e n₁ h₁).2, (e n₂ h₂).2, sqrt_two_mul_sq hσ, corrPost]
  have hV : 0 < info σ s n₁ + info σ s n₂ := by
    rw [info_eq hs h₁, info_eq hs h₂]; positivity
  have hv := Real.sqrt_pos.2 hV
  have hv2 := sq_sqrt hV.le
  have h2 : 0 < √2 := by positivity
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (√2 * σ) * hv2

/-- "Pick the winner"'s correlation is the one inside the printed formula. -/
lemma errorPrinted_eq (hσ : 0 < σ) (hs : 0 < s) (h₁ : 0 < n₁) (h₂ : 0 < n₂) :
    errorPrinted σ s n₁ n₂ = 1 / 4 - arcsin ((1 + 1) * σ ^ 2 /
      (√(1 ^ 2 * (σ ^ 2 + (s / √n₁) ^ 2) + 1 ^ 2 * (σ ^ 2 + (s / √n₂) ^ 2)) * √(2 * σ ^ 2))) /
        (2 * π) := by
  unfold errorPrinted
  rw [arctan_eq_arcsin]
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hh : √(n₁ * n₂ / (n₁ + n₂)) ^ 2 = n₁ * n₂ / (n₁ + n₂) := sq_sqrt (by positivity)
  have e : √2 * σ / s * √(n₁ * n₂ / (n₁ + n₂)) /
      √(1 + (√2 * σ / s * √(n₁ * n₂ / (n₁ + n₂))) ^ 2) = (1 + 1) * σ ^ 2 /
      (√(1 ^ 2 * (σ ^ 2 + (s / √n₁) ^ 2) + 1 ^ 2 * (σ ^ 2 + (s / √n₂) ^ 2)) * √(2 * σ ^ 2)) := by
    rw [← sq_eq_sq₀ (by positivity) (by positivity)]
    simp only [div_pow, mul_pow]
    rw [h2, hh, sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * σ ^ 2), sq_sqrt h₁.le, sq_sqrt h₂.le,
      sq_sqrt (by positivity), sq_sqrt (by positivity)]
    field_simp
    ring
  rw [e]
  ring

/-- `postMean` at a common prior is the weighted rule on centered variables. -/
lemma postMean_lt_iff (μ σ τ₁ τ₂ x₁ x₂ e₁ e₂ : ℝ) :
    postMean μ σ τ₂ (x₂ + e₂) < postMean μ σ τ₁ (x₁ + e₁) ↔
      shrink σ τ₂ * (x₂ - μ + e₂) < shrink σ τ₁ * (x₁ - μ + e₁) := by
  unfold postMean
  rw [show x₂ + e₂ - μ = x₂ - μ + e₂ by ring, show x₁ + e₁ - μ = x₁ - μ + e₁ by ring]
  exact add_lt_add_iff_left μ

lemma shrink_pos {σ : ℝ} (hσ : 0 < σ) (τ : ℝ) : 0 < shrink σ τ := by unfold shrink; positivity

/-- **Corollary A.3, repaired, for any `n₁, n₂ > 0`:** under rule (8) and symmetric priors, the
probability of deploying the worse arm, given which arm is better, is
`1/2 − arcsin(√(info n₁ + info n₂)/(√2 σ))/π`. -/
theorem errorRate_eq [IsProbabilityMeasure P]
    (h : TestRollModel P m₁ m₂ ε₁ ε₂ μ μ σ σ (s / √n₁) (s / √n₂)) (hσ : 0 < σ) (hs : 0 < s)
    (h₁ : 0 < n₁) (h₂ : 0 < n₂) :
    (P[|{ω | m₁ ω < m₂ ω}]).real {ω | postMean μ σ (s / √n₂) (m₂ ω + ε₂ ω) <
        postMean μ σ (s / √n₁) (m₁ ω + ε₁ ω)} = 1 / 2 - arcsin (corrPost σ s n₁ n₂) / π ∧
      (P[|{ω | m₂ ω < m₁ ω}]).real {ω | ¬ postMean μ σ (s / √n₂) (m₂ ω + ε₂ ω) <
        postMean μ σ (s / √n₁) (m₁ ω + ε₁ ω)} = 1 / 2 - arcsin (corrPost σ s n₁ n₂) / π := by
  have := weighted_errorRate h.center hσ (shrink_pos hσ _) (shrink_pos hσ _)
    (corrPost_eq hσ hs h₁ h₂)
  simpa only [postMean_lt_iff, sub_lt_sub_iff_right] using this

/-- **Corollary A.3 for "pick the winner", any `n₁, n₂ > 0`:** the conditional error rate is twice
the printed formula. -/
theorem pickWinner_errorRate [IsProbabilityMeasure P]
    (h : TestRollModel P m₁ m₂ ε₁ ε₂ μ μ σ σ (s / √n₁) (s / √n₂)) (hσ : 0 < σ) (hs : 0 < s)
    (h₁ : 0 < n₁) (h₂ : 0 < n₂) :
    (P[|{ω | m₁ ω < m₂ ω}]).real {ω | m₂ ω + ε₂ ω < m₁ ω + ε₁ ω} = 2 * errorPrinted σ s n₁ n₂ ∧
      (P[|{ω | m₂ ω < m₁ ω}]).real {ω | ¬ m₂ ω + ε₂ ω < m₁ ω + ε₁ ω} =
        2 * errorPrinted σ s n₁ n₂ := by
  have := weighted_errorRate h.center hσ one_pos one_pos rfl
  have e : ∀ ω, (1 * (m₂ ω - μ + ε₂ ω) < 1 * (m₁ ω - μ + ε₁ ω)) ↔
      m₂ ω + ε₂ ω < m₁ ω + ε₁ ω := fun ω ↦ by constructor <;> intro <;> linarith
  simp only [e, sub_lt_sub_iff_right] at this
  rw [errorPrinted_eq hσ hs h₁ h₂]
  rw [this.1, this.2]
  constructor <;> ring

/-- With equal arms, rule (8) is "pick the winner". -/
lemma postMean_lt_iff_equal_arms (hσ : 0 < σ) (μ τ y₁ y₂ : ℝ) :
    postMean μ σ τ y₂ < postMean μ σ τ y₁ ↔ y₂ < y₁ := by
  unfold postMean
  rw [add_lt_add_iff_left, mul_lt_mul_iff_right₀ (shrink_pos hσ τ), sub_lt_sub_iff_right]

/-- **Corollary A.3, repaired, for `n₁ = n₂ = n`:** the conditional error rate under rule (8) is
twice the printed value, `1/2 − arctan((√2 σ/s)√(n/2))/π`. -/
theorem errorRate_equal_arms [IsProbabilityMeasure P] {n : ℝ}
    (h : TestRollModel P m₁ m₂ ε₁ ε₂ μ μ σ σ (s / √n) (s / √n)) (hσ : 0 < σ) (hs : 0 < s)
    (hn : 0 < n) :
    (P[|{ω | m₁ ω < m₂ ω}]).real {ω | postMean μ σ (s / √n) (m₂ ω + ε₂ ω) <
        postMean μ σ (s / √n) (m₁ ω + ε₁ ω)} = 2 * errorPrinted σ s n n ∧
      (P[|{ω | m₂ ω < m₁ ω}]).real {ω | ¬ postMean μ σ (s / √n) (m₂ ω + ε₂ ω) <
        postMean μ σ (s / √n) (m₁ ω + ε₁ ω)} = 2 * errorPrinted σ s n n := by
  simpa only [postMean_lt_iff_equal_arms hσ] using pickWinner_errorRate h hσ hs hn hn

/-- The printed value is positive. -/
lemma errorPrinted_pos (σ s n₁ n₂ : ℝ) : 0 < errorPrinted σ s n₁ n₂ := by
  unfold errorPrinted
  have h := arctan_lt_pi_div_two (√2 * σ / s * √(n₁ * n₂ / (n₁ + n₂)))
  have : 1 / (2 * π) * arctan (√2 * σ / s * √(n₁ * n₂ / (n₁ + n₂))) <
      1 / (2 * π) * (π / 2) := by gcongr
  have e : 1 / (2 * π) * (π / 2) = 1 / 4 := by field_simp; norm_num
  linarith

/-- **Corollary A.3 and Eq. (12) are false as conditional error rates:** in every symmetric model
with equal arms, the printed value is not `P(deploy 1 | m₁ < m₂)`. -/
theorem errorRate_ne_printed [IsProbabilityMeasure P] {n : ℝ}
    (h : TestRollModel P m₁ m₂ ε₁ ε₂ μ μ σ σ (s / √n) (s / √n)) (hσ : 0 < σ) (hs : 0 < s)
    (hn : 0 < n) :
    (P[|{ω | m₁ ω < m₂ ω}]).real {ω | postMean μ σ (s / √n) (m₂ ω + ε₂ ω) <
        postMean μ σ (s / √n) (m₁ ω + ε₁ ω)} ≠ errorPrinted σ s n n := by
  rw [(errorRate_equal_arms h hσ hs hn).1]
  linarith [errorPrinted_pos σ s n n]

/-- **What the printed formula is:** with equal arms, the joint probability
`P(deploy 1 and m₁ < m₂)`. -/
theorem joint_error_equal_arms [IsProbabilityMeasure P] {n : ℝ}
    (h : TestRollModel P m₁ m₂ ε₁ ε₂ μ μ σ σ (s / √n) (s / √n)) (hσ : 0 < σ) (hs : 0 < s)
    (hn : 0 < n) :
    P.real {ω | postMean μ σ (s / √n) (m₂ ω + ε₂ ω) < postMean μ σ (s / √n) (m₁ ω + ε₁ ω) ∧
      m₁ ω < m₂ ω} = errorPrinted σ s n n := by
  have := (weighted_joint_error h.center hσ one_pos one_pos rfl).1
  have e : ∀ ω, (1 * (m₂ ω - μ + ε₂ ω) < 1 * (m₁ ω - μ + ε₁ ω)) ↔
      m₂ ω + ε₂ ω < m₁ ω + ε₁ ω := fun ω ↦ by constructor <;> intro <;> linarith
  simp only [e, sub_lt_sub_iff_right] at this
  simp only [postMean_lt_iff_equal_arms hσ]
  rw [this, errorPrinted_eq hσ hs hn hn]

/-- **For `n₁ ≠ n₂` the printed argument is wrong too:** rule (8)'s conditional error rate is
strictly below twice the printed value, which belongs to "pick the winner". -/
theorem errorRate_lt [IsProbabilityMeasure P]
    (h : TestRollModel P m₁ m₂ ε₁ ε₂ μ μ σ σ (s / √n₁) (s / √n₂)) (hσ : 0 < σ) (hs : 0 < s)
    (h₁ : 0 < n₁) (h₂ : 0 < n₂) (hne : n₁ ≠ n₂) :
    (P[|{ω | m₁ ω < m₂ ω}]).real {ω | postMean μ σ (s / √n₂) (m₂ ω + ε₂ ω) <
        postMean μ σ (s / √n₁) (m₁ ω + ε₁ ω)} < 2 * errorPrinted σ s n₁ n₂ := by
  rw [(errorRate_eq h hσ hs h₁ h₂).1, errorPrinted_eq hσ hs h₁ h₂]
  set ρ := (1 + 1) * σ ^ 2 / (√(1 ^ 2 * (σ ^ 2 + (s / √n₁) ^ 2) + 1 ^ 2 *
    (σ ^ 2 + (s / √n₂) ^ 2)) * √(2 * σ ^ 2)) with hρ
  have hgain := rollGainPrinted_lt hσ hs h₁ h₂ hne
  have hπ : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have h20 : 0 < √2 := by positivity
  -- both correlations are the corresponding gains times `√π/σ`
  have eρ : ρ = rollGainPrinted σ s n₁ n₂ * (√π / σ) := by
    have eV : 1 ^ 2 * (σ ^ 2 + (s / √n₁) ^ 2) + 1 ^ 2 * (σ ^ 2 + (s / √n₂) ^ 2) =
        2 * σ ^ 2 + (n₁ + n₂) / (n₁ * n₂) * s ^ 2 := by
      rw [div_pow, div_pow, sq_sqrt h₁.le, sq_sqrt h₂.le]; field_simp; ring
    rw [hρ, eV, sqrt_two_mul_sq hσ, rollGainPrinted]
    have : 0 < √(2 * σ ^ 2 + (n₁ + n₂) / (n₁ * n₂) * s ^ 2) := by positivity
    field_simp
    linear_combination -h2
  have ec : corrPost σ s n₁ n₂ = √(info σ s n₁ + info σ s n₂) / √(2 * π) * (√π / σ) := by
    rw [corrPost, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) π]; field_simp
  have hlt : ρ < corrPost σ s n₁ n₂ := by rw [eρ, ec]; gcongr
  have hρ0 : 0 ≤ ρ := by positivity
  have hle : corrPost σ s n₁ n₂ ≤ 1 := by
    have hi : ∀ n : ℝ, 0 < n → info σ s n ≤ σ ^ 2 := fun n hn ↦ by
      unfold info
      rw [div_le_iff₀ (by positivity)]
      have : 0 ≤ σ ^ 2 * s ^ 2 := by positivity
      nlinarith
    rw [corrPost, div_le_one (by positivity), ← sqrt_two_mul_sq hσ]
    exact Real.sqrt_le_sqrt (by linarith [hi n₁ h₁, hi n₂ h₂])
  have hasin : arcsin ρ < arcsin (corrPost σ s n₁ n₂) :=
    strictMonoOn_arcsin ⟨by linarith, by linarith⟩ ⟨by linarith, hle⟩ hlt
  have : arcsin ρ / π < arcsin (corrPost σ s n₁ n₂) / π := by gcongr
  have e : 2 * (1 / 4 - arcsin ρ / (2 * π)) = 1 / 2 - arcsin ρ / π := by field_simp; ring
  rw [e]
  linarith

end Model

end

end FeitBerman
end ExperimentLib
