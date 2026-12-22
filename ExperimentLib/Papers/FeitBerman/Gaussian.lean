/-
The Gaussian layer of Feit & Berman, "Test & Roll: Profit-Maximizing A/B Tests"
(arXiv:1811.00457v2): Proposition A.1 (the expected roll-stage profit under Normal priors) and
Proposition A.4, part 1 (the value of perfect information).

The model. Arm `j ∈ {1, 2}` has mean profit `m_j ~ N(μ_j, σ_j²)`; the test reports the arm's
sample mean `ȳ_j = m_j + ε_j` with `ε_j ~ N(0, τ_j²)`, `τ_j² = s_j²/n_j`; the four variables
`m₁, m₂, ε₁, ε₂` are independent. The decision rule (8) deploys arm 1 when its posterior mean
`X₁ = μ₁ + b₁(ȳ₁ − μ₁)`, `b_j = σ_j²/(σ_j² + τ_j²)`, exceeds `X₂`. Each customer in the roll
stage then earns `m₁` or `m₂`.

* `integral_max_zero_gaussianReal`: `E[max(Z, 0)] = v φ(e/v) + e Φ(e/v)` for `Z ~ N(e, v²)`,
  from PaperLib's Gaussian-smoothed ReLU.
* `prop_A1`: `E[payoff] = μ₁ + v φ(e/v) + e Φ(e/v)` with `e = μ₂ − μ₁` and
  `v² = σ₁⁴/(σ₁² + τ₁²) + σ₂⁴/(σ₂² + τ₂²)`: the main text's Eq. (18). The proof splits
  `m_j = X_j + R_j` with the residual `R_j` independent of `(ȳ₁, ȳ₂)` (jointly Gaussian and
  uncorrelated), so `E[payoff] = E[max(X₁, X₂)] = μ₁ + E[(X₂ − X₁)⁺]`.
* `appendix_A1_eq`: the appendix's statement of Proposition A.1 equals the true value minus `μ₂`;
  the baseline term is missing.
* `prop_A4_pi`: `E[max(m₁, m₂)] = μ + σ/√π` for independent `m_j ~ N(μ, σ²)` (Eq. (13)).
-/
module

public import PaperLib.Probability.Gaussian.SmoothedRelu
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Independence.Integration
public import ExperimentLib.Papers.FeitBerman.SampleSize

@[expose] public section

namespace ExperimentLib
namespace FeitBerman

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

noncomputable section

/-! ### `E[max(Z, 0)]` for a Gaussian `Z` -/

lemma toNNReal_sq_eq (v : ℝ) : (v ^ 2).toNNReal = ⟨v ^ 2, sq_nonneg v⟩ :=
  Real.toNNReal_of_nonneg (sq_nonneg v)

/-- `N(e, v²)` is the image of `N(0, 1)` under `z ↦ v z + e`. -/
lemma gaussianReal_eq_map (e v : ℝ) :
    (gaussianReal 0 1).map (fun z ↦ v * z + e) = gaussianReal e (v ^ 2).toNNReal := by
  have : (fun z : ℝ ↦ v * z + e) = (fun x ↦ x + e) ∘ (fun z ↦ v * z) := rfl
  rw [this, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_add_const, toNNReal_sq_eq]
  congr 1
  · simp
  · exact (mul_one _).trans rfl

/-- `E[max(Z, 0)] = v g(e/v)` for `Z ~ N(e, v²)`, `g` the Gaussian-smoothed ReLU. -/
theorem integral_max_zero_gaussianReal_eq_smoothedRelu (e : ℝ) {v : ℝ} (hv : 0 < v) :
    ∫ x, max x 0 ∂gaussianReal e (v ^ 2).toNNReal = v * smoothedRelu (e / v) := by
  rw [← gaussianReal_eq_map, integral_map (by fun_prop) (by fun_prop), smoothedRelu_def,
    ← integral_const_mul]
  congr 1
  ext z
  have : v * z + e = v * (z + e / v) := by field_simp
  rw [this, mul_max_of_nonneg _ _ hv.le, mul_zero]

/-- **The Gaussian expected-improvement identity**: `E[max(Z, 0)] = v φ(e/v) + e Φ(e/v)` for
`Z ~ N(e, v²)`. -/
theorem integral_max_zero_gaussianReal (e : ℝ) {v : ℝ} (hv : 0 < v) :
    ∫ x, max x 0 ∂gaussianReal e (v ^ 2).toNNReal =
      v * gaussianPDFReal 0 1 (e / v) + e * cdf (gaussianReal 0 1) (e / v) := by
  rw [integral_max_zero_gaussianReal_eq_smoothedRelu e hv,
    smoothedRelu_eq_gaussianPDFReal_add_mul_cdf]
  field_simp

/-- The roll-stage value per customer of Eq. (18): `μ₁ + v φ(e/v) + e Φ(e/v)`, `e = μ₂ − μ₁`. -/
def rollValue (μ₁ μ₂ v : ℝ) : ℝ :=
  μ₁ + v * gaussianPDFReal 0 1 ((μ₂ - μ₁) / v) + (μ₂ - μ₁) * cdf (gaussianReal 0 1) ((μ₂ - μ₁) / v)

/-- The appendix's statement of Proposition A.1, per customer:
`v φ((μ₁ − μ₂)/v) + (μ₁ − μ₂) Φ((μ₁ − μ₂)/v)`. -/
def appendixA1 (μ₁ μ₂ v : ℝ) : ℝ :=
  v * gaussianPDFReal 0 1 ((μ₁ - μ₂) / v) + (μ₁ - μ₂) * cdf (gaussianReal 0 1) ((μ₁ - μ₂) / v)

/-- **The appendix statement of Proposition A.1 drops the baseline `μ₂`:** it equals the true
roll-stage value (the main text's Eq. (18)) minus `μ₂`. -/
theorem appendix_A1_eq (μ₁ μ₂ : ℝ) {v : ℝ} (hv : 0 < v) :
    appendixA1 μ₁ μ₂ v = rollValue μ₁ μ₂ v - μ₂ := by
  have h1 : appendixA1 μ₁ μ₂ v = v * smoothedRelu ((μ₁ - μ₂) / v) := by
    rw [appendixA1, smoothedRelu_eq_gaussianPDFReal_add_mul_cdf]; field_simp
  have h2 : rollValue μ₁ μ₂ v = μ₁ + v * smoothedRelu ((μ₂ - μ₁) / v) := by
    rw [rollValue, smoothedRelu_eq_gaussianPDFReal_add_mul_cdf]; field_simp; ring
  have h3 := smoothedRelu_sub_self_eq ((μ₂ - μ₁) / v)
  rw [show -((μ₂ - μ₁) / v) = (μ₁ - μ₂) / v by ring] at h3
  rw [h1, h2, ← h3]
  field_simp
  ring

/-! ### Linear combinations of independent variables -/

section Linear

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- Covariance of two linear combinations of independent square-integrable variables. -/
lemma covariance_lin {W : Fin 4 → Ω → ℝ} (hind : iIndepFun W P) (hmem : ∀ k, MemLp (W k) 2 P)
    (a b : Fin 4 → ℝ) :
    cov[fun ω ↦ ∑ k, a k * W k ω, fun ω ↦ ∑ k, b k * W k ω; P] =
      ∑ k, a k * b k * Var[W k; P] := by
  rw [covariance_fun_sum_fun_sum (X := fun k ω ↦ a k * W k ω) (Y := fun k ω ↦ b k * W k ω)
    (fun k ↦ (hmem k).const_mul (a k)) (fun k ↦ (hmem k).const_mul (b k))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single k]
  · rw [covariance_const_mul_left, covariance_const_mul_right,
      covariance_self (hmem k).aestronglyMeasurable.aemeasurable]
    ring
  · intro l _ hlk
    rw [covariance_const_mul_left, covariance_const_mul_right,
      (hind.indepFun hlk.symm).covariance_eq_zero (hmem k) (hmem l)]
    ring
  · simp

omit [IsProbabilityMeasure P] in
/-- Mean of a linear combination. -/
lemma integral_lin {W : Fin 4 → Ω → ℝ} (hint : ∀ k, Integrable (W k) P) (a : Fin 4 → ℝ) :
    ∫ ω, ∑ k, a k * W k ω ∂P = ∑ k, a k * ∫ ω, W k ω ∂P := by
  rw [integral_finsetSum _ (fun k _ ↦ (hint k).const_mul (a k))]
  simp_rw [integral_const_mul]

omit [IsProbabilityMeasure P] in
/-- A linear combination of jointly Gaussian variables is Gaussian. -/
lemma hasGaussianLaw_lin {W : Fin 4 → Ω → ℝ} (hW : HasGaussianLaw (fun ω ↦ (W · ω)) P)
    (a : Fin 4 → ℝ) : HasGaussianLaw (fun ω ↦ ∑ k, a k * W k ω) P := by
  have := hW.map (∑ k, a k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) k)
  convert this using 1
  ext ω
  simp

omit [IsProbabilityMeasure P] in
/-- Linear images of jointly Gaussian variables are jointly Gaussian. -/
lemma hasGaussianLaw_mat {W : Fin 4 → Ω → ℝ} (hW : HasGaussianLaw (fun ω ↦ (W · ω)) P)
    (A : Fin 4 → Fin 4 → ℝ) :
    HasGaussianLaw (fun ω i ↦ ∑ k, A i k * W k ω) P := by
  have := hW.map (LinearMap.toContinuousLinearMap (Matrix.toLin' (Matrix.of A)))
  convert this using 1
  ext ω i
  simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]

end Linear

/-! ### Proposition A.1 -/

/-- Shrinkage factor `b = σ²/(σ² + τ²)` of the posterior mean. -/
def shrink (σ τ : ℝ) : ℝ := σ ^ 2 / (σ ^ 2 + τ ^ 2)

/-- Posterior mean `μ + b(y − μ)` of an arm with prior `N(μ, σ²)` after observing the test mean
`y` with noise variance `τ²`. -/
def postMean (μ σ τ y : ℝ) : ℝ := μ + shrink σ τ * (y - μ)

/-- The `v` of Eq. (18): `√(σ₁⁴/(σ₁² + τ₁²) + σ₂⁴/(σ₂² + τ₂²))`. -/
def vA1 (σ₁ σ₂ τ₁ τ₂ : ℝ) : ℝ :=
  √(σ₁ ^ 4 / (σ₁ ^ 2 + τ₁ ^ 2) + σ₂ ^ 4 / (σ₂ ^ 2 + τ₂ ^ 2))

section PropA1

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
lemma var_of_hasLaw {X : Ω → ℝ} {μ σ : ℝ} (h : HasLaw X (gaussianReal μ (σ ^ 2).toNNReal) P) :
    Var[X; P] = σ ^ 2 := by
  rw [h.variance_eq, variance_id_gaussianReal, Real.coe_toNNReal _ (sq_nonneg σ)]

omit [IsProbabilityMeasure P] in
lemma mean_of_hasLaw {X : Ω → ℝ} {μ σ : ℝ} (h : HasLaw X (gaussianReal μ (σ ^ 2).toNNReal) P) :
    ∫ ω, X ω ∂P = μ := by
  rw [h.integral_eq, integral_id_gaussianReal]

/-- **Proposition A.1 (main text, Eq. (18)).** With independent `m_j ~ N(μ_j, σ_j²)` and
`ε_j ~ N(0, τ_j²)`, `ȳ_j = m_j + ε_j`, and the posterior-mean rule (8), the expected roll-stage
profit per customer is `μ₁ + v φ(e/v) + e Φ(e/v)` with `e = μ₂ − μ₁` and
`v² = σ₁⁴/(σ₁² + τ₁²) + σ₂⁴/(σ₂² + τ₂²)`. -/
theorem prop_A1 (m₁ m₂ ε₁ ε₂ : Ω → ℝ) {μ₁ μ₂ σ₁ σ₂ τ₁ τ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
    (hind : iIndepFun ![m₁, m₂, ε₁, ε₂] P)
    (hm₁ : HasLaw m₁ (gaussianReal μ₁ (σ₁ ^ 2).toNNReal) P)
    (hm₂ : HasLaw m₂ (gaussianReal μ₂ (σ₂ ^ 2).toNNReal) P)
    (hε₁ : HasLaw ε₁ (gaussianReal 0 (τ₁ ^ 2).toNNReal) P)
    (hε₂ : HasLaw ε₂ (gaussianReal 0 (τ₂ ^ 2).toNNReal) P) :
    ∫ ω, (if postMean μ₂ σ₂ τ₂ (m₂ ω + ε₂ ω) < postMean μ₁ σ₁ τ₁ (m₁ ω + ε₁ ω)
      then m₁ ω else m₂ ω) ∂P = rollValue μ₁ μ₂ (vA1 σ₁ σ₂ τ₁ τ₂) := by
  set W : Fin 4 → Ω → ℝ := ![m₁, m₂, ε₁, ε₂] with hW_def
  set b₁ := shrink σ₁ τ₁
  set b₂ := shrink σ₂ τ₂
  -- the Gaussian vector
  have hlaw : ∀ k, ∃ μ σ : ℝ, HasLaw (W k) (gaussianReal μ (σ ^ 2).toNNReal) P := by
    intro k; fin_cases k
    exacts [⟨_, _, hm₁⟩, ⟨_, _, hm₂⟩, ⟨_, _, hε₁⟩, ⟨_, _, hε₂⟩]
  have hgW : ∀ k, HasGaussianLaw (W k) P := fun k ↦ by
    obtain ⟨μ, σ, h⟩ := hlaw k; exact h.hasGaussianLaw
  have hmem : ∀ k, MemLp (W k) 2 P := fun k ↦ (hgW k).memLp_two
  have hintW : ∀ k, Integrable (W k) P := fun k ↦ (hgW k).integrable
  have hGW : HasGaussianLaw (fun ω ↦ (W · ω)) P := iIndepFun.hasGaussianLaw hgW hind
  have hvar : Var[W 0; P] = σ₁ ^ 2 ∧ Var[W 1; P] = σ₂ ^ 2 ∧ Var[W 2; P] = τ₁ ^ 2 ∧
      Var[W 3; P] = τ₂ ^ 2 :=
    ⟨var_of_hasLaw hm₁, var_of_hasLaw hm₂, var_of_hasLaw hε₁, var_of_hasLaw hε₂⟩
  have hmean : ∫ ω, W 0 ω ∂P = μ₁ ∧ ∫ ω, W 1 ω ∂P = μ₂ ∧ ∫ ω, W 2 ω ∂P = 0 ∧
      ∫ ω, W 3 ω ∂P = 0 :=
    ⟨mean_of_hasLaw hm₁, mean_of_hasLaw hm₂, mean_of_hasLaw hε₁, mean_of_hasLaw hε₂⟩
  -- residuals and observations: `V = (R₁', R₂', ȳ₁, ȳ₂)`
  set A : Fin 4 → Fin 4 → ℝ :=
    ![![1 - b₁, 0, -b₁, 0], ![0, 1 - b₂, 0, -b₂], ![1, 0, 1, 0], ![0, 1, 0, 1]] with hA
  set V : Fin 4 → Ω → ℝ := fun i ω ↦ ∑ k, A i k * W k ω with hV
  have hb₁ : (1 - b₁) * σ₁ ^ 2 - b₁ * τ₁ ^ 2 = 0 := by
    simp only [b₁, shrink]; field_simp; ring
  have hb₂ : (1 - b₂) * σ₂ ^ 2 - b₂ * τ₂ ^ 2 = 0 := by
    simp only [b₂, shrink]; field_simp; ring
  have hcov : ∀ i j, i ≠ j → cov[V i, V j; P] = 0 := by
    intro i j hij
    simp only [hV]
    rw [covariance_lin hind hmem]
    obtain ⟨h0, h1, h2, h3⟩ := hvar
    simp only [Fin.sum_univ_four, h0, h1, h2, h3]
    fin_cases i <;> fin_cases j <;> simp [A] at hij ⊢ <;> linarith [hb₁, hb₂]
  have hGV : HasGaussianLaw (fun ω ↦ (V · ω)) P := hasGaussianLaw_mat hGW A
  have hindV : iIndepFun V P := hGV.iIndepFun_of_covariance_eq_zero hcov
  have hVmeas : ∀ i, AEMeasurable (V i) P := fun i ↦ (hGV.eval i).aemeasurable
  -- the observations and residuals in closed form
  have hV0 : ∀ ω, V 0 ω = (1 - b₁) * m₁ ω - b₁ * ε₁ ω := fun ω ↦ by
    simp [hV, A, W, Fin.sum_univ_four]; ring
  have hV1 : ∀ ω, V 1 ω = (1 - b₂) * m₂ ω - b₂ * ε₂ ω := fun ω ↦ by
    simp [hV, A, W, Fin.sum_univ_four]; ring
  have hV2 : ∀ ω, V 2 ω = m₁ ω + ε₁ ω := fun ω ↦ by simp [hV, A, W, Fin.sum_univ_four]
  have hV3 : ∀ ω, V 3 ω = m₂ ω + ε₂ ω := fun ω ↦ by simp [hV, A, W, Fin.sum_univ_four]
  -- the deployment indicator as a function of `(ȳ₁, ȳ₂)`
  set φ : ℝ × ℝ → ℝ := fun p ↦
    if postMean μ₂ σ₂ τ₂ p.2 < postMean μ₁ σ₁ τ₁ p.1 then 1 else 0 with hφ
  have hφm : Measurable φ := by
    apply Measurable.ite _ measurable_const measurable_const
    exact measurableSet_lt (by unfold postMean; fun_prop) (by unfold postMean; fun_prop)
  have hY : IndepFun (fun ω ↦ (V 2 ω, V 3 ω)) (V 0) P :=
    hindV.indepFun_prodMk₀ hVmeas 2 3 0 (by decide) (by decide)
  have hY' : IndepFun (fun ω ↦ (V 2 ω, V 3 ω)) (V 1) P :=
    hindV.indepFun_prodMk₀ hVmeas 2 3 1 (by decide) (by decide)
  set δ : Ω → ℝ := fun ω ↦ φ (V 2 ω, V 3 ω) with hδ
  have hδm : AEStronglyMeasurable δ P :=
    (hφm.comp_aemeasurable ((hVmeas 2).prodMk (hVmeas 3))).aestronglyMeasurable
  have hδb : ∀ ω, δ ω = 0 ∨ δ ω = 1 := fun ω ↦ by simp only [hδ, hφ]; split_ifs <;> simp
  have hδint : Integrable δ P := by
    refine Integrable.of_bound (C := 1) hδm (ae_of_all _ fun ω ↦ ?_)
    rcases hδb ω with h | h <;> simp [h]
  have hδ1int : Integrable (fun ω ↦ 1 - δ ω) P := (integrable_const 1).sub hδint
  -- residuals `R_j = m_j − X_j = V_j − (1 − b_j) μ_j`
  have hR₁int : Integrable (V 0) P := (hGV.eval 0).integrable
  have hR₂int : Integrable (V 1) P := (hGV.eval 1).integrable
  have hEV0 : ∫ ω, V 0 ω ∂P = (1 - b₁) * μ₁ := by
    simp only [hV]; rw [integral_lin hintW]
    simp [Fin.sum_univ_four, A, hmean.1, hmean.2.2.1]
  have hEV1 : ∫ ω, V 1 ω ∂P = (1 - b₂) * μ₂ := by
    simp only [hV]; rw [integral_lin hintW]
    simp [Fin.sum_univ_four, A, hmean.2.1, hmean.2.2.2]
  have hind₁ : IndepFun δ (fun ω ↦ V 0 ω - (1 - b₁) * μ₁) P :=
    hY.comp hφm (measurable_id.sub_const _)
  have hind₂ : IndepFun (fun ω ↦ 1 - δ ω) (fun ω ↦ V 1 ω - (1 - b₂) * μ₂) P :=
    hY'.comp (measurable_const.sub hφm) (measurable_id.sub_const _)
  have hR₁c : Integrable (fun ω ↦ V 0 ω - (1 - b₁) * μ₁) P := hR₁int.sub (integrable_const _)
  have hR₂c : Integrable (fun ω ↦ V 1 ω - (1 - b₂) * μ₂) P := hR₂int.sub (integrable_const _)
  have hER₁ : ∫ ω, δ ω * (V 0 ω - (1 - b₁) * μ₁) ∂P = 0 := by
    rw [hind₁.integral_fun_mul_eq_mul_integral hδm hR₁c.aestronglyMeasurable,
      integral_sub hR₁int (integrable_const _), hEV0]
    simp
  have hER₂ : ∫ ω, (1 - δ ω) * (V 1 ω - (1 - b₂) * μ₂) ∂P = 0 := by
    rw [hind₂.integral_fun_mul_eq_mul_integral hδ1int.aestronglyMeasurable
      hR₂c.aestronglyMeasurable, integral_sub hR₂int (integrable_const _), hEV1]
    simp
  have hI₁ : Integrable (fun ω ↦ δ ω * (V 0 ω - (1 - b₁) * μ₁)) P :=
    hind₁.integrable_mul hδint hR₁c
  have hI₂ : Integrable (fun ω ↦ (1 - δ ω) * (V 1 ω - (1 - b₂) * μ₂)) P :=
    hind₂.integrable_mul hδ1int hR₂c
  -- the difference of posterior means `D = X₂ − X₁` is `N(μ₂ − μ₁, v²)`
  set d : Fin 4 → ℝ := ![-b₁, b₂, -b₁, b₂] with hd
  set c₀ : ℝ := (μ₂ - b₂ * μ₂) - (μ₁ - b₁ * μ₁) with hc₀
  set S : Ω → ℝ := fun ω ↦ ∑ k, d k * W k ω with hS
  have hD : ∀ ω, postMean μ₂ σ₂ τ₂ (m₂ ω + ε₂ ω) - postMean μ₁ σ₁ τ₁ (m₁ ω + ε₁ ω) =
      S ω + c₀ := fun ω ↦ by
    simp [hS, postMean, d, W, Fin.sum_univ_four, hc₀, b₁, b₂]; ring
  have hGd : HasGaussianLaw S P := hasGaussianLaw_lin hGW d
  set v := vA1 σ₁ σ₂ τ₁ τ₂ with hv_def
  have hv2 : v ^ 2 = σ₁ ^ 4 / (σ₁ ^ 2 + τ₁ ^ 2) + σ₂ ^ 4 / (σ₂ ^ 2 + τ₂ ^ 2) := by
    rw [hv_def, vA1, sq_sqrt (by positivity)]
  have hv : 0 < v := by rw [hv_def, vA1]; positivity
  have hES : ∫ ω, S ω ∂P = -b₁ * μ₁ + b₂ * μ₂ := by
    simp only [hS]; rw [integral_lin hintW]
    simp [Fin.sum_univ_four, d, hmean.1, hmean.2.1, hmean.2.2.1, hmean.2.2.2]
  have hVS : Var[S; P] = v ^ 2 := by
    rw [← covariance_self hGd.aemeasurable]
    simp only [hS]
    rw [covariance_lin hind hmem]
    obtain ⟨h0, h1, h2, h3⟩ := hvar
    simp only [Fin.sum_univ_four, h0, h1, h2, h3, d, hv2, b₁, b₂, shrink]
    simp
    field_simp
    ring
  have hlawS : HasLaw S (gaussianReal (-b₁ * μ₁ + b₂ * μ₂) (v ^ 2).toNNReal) P :=
    ⟨hGd.aemeasurable, by rw [hGd.map_eq_gaussianReal, hES, hVS]⟩
  have hlawD : HasLaw (fun ω ↦ S ω + c₀) (gaussianReal (μ₂ - μ₁) (v ^ 2).toNNReal) P := by
    have := gaussianReal_add_const hlawS c₀
    convert this using 2
    simp only [hc₀]; ring
  have hEmax : ∫ ω, max (S ω + c₀) 0 ∂P =
      v * gaussianPDFReal 0 1 ((μ₂ - μ₁) / v) + (μ₂ - μ₁)
        * cdf (gaussianReal 0 1) ((μ₂ - μ₁) / v) := by
    rw [← integral_max_zero_gaussianReal _ hv]
    exact hlawD.integral_comp (f := fun x ↦ max x 0) (by fun_prop)
  have hImax : Integrable (fun ω ↦ max (S ω + c₀) 0) P :=
    (hGd.integrable.add (integrable_const c₀)).pos_part
  -- the first posterior mean
  have him₁ : Integrable m₁ P := by simpa [W] using hintW 0
  have hiε₁ : Integrable ε₁ P := by simpa [W] using hintW 2
  have hX₁ : Integrable (fun ω ↦ postMean μ₁ σ₁ τ₁ (m₁ ω + ε₁ ω)) P := by
    unfold postMean
    exact (integrable_const _).add (((him₁.add hiε₁).sub (integrable_const _)).const_mul _)
  have hEX₁ : ∫ ω, postMean μ₁ σ₁ τ₁ (m₁ ω + ε₁ ω) ∂P = μ₁ := by
    unfold postMean
    have hsum : Integrable (fun ω ↦ m₁ ω + ε₁ ω) P := him₁.add hiε₁
    have hsub : Integrable (fun ω ↦ m₁ ω + ε₁ ω - μ₁) P := hsum.sub (integrable_const _)
    have hmul : Integrable (fun ω ↦ shrink σ₁ τ₁ * (m₁ ω + ε₁ ω - μ₁)) P := hsub.const_mul _
    rw [integral_add (integrable_const _) hmul, integral_const_mul,
      integral_sub hsum (integrable_const _), integral_add him₁ hiε₁,
      mean_of_hasLaw hm₁, mean_of_hasLaw hε₁]
    simp
  -- pointwise decomposition of the payoff
  have hpt : ∀ ω, (if postMean μ₂ σ₂ τ₂ (m₂ ω + ε₂ ω) < postMean μ₁ σ₁ τ₁ (m₁ ω + ε₁ ω)
      then m₁ ω else m₂ ω) =
      postMean μ₁ σ₁ τ₁ (m₁ ω + ε₁ ω) + max (S ω + c₀) 0 +
        δ ω * (V 0 ω - (1 - b₁) * μ₁) + (1 - δ ω) * (V 1 ω - (1 - b₂) * μ₂) := by
    intro ω
    have hDω := hD ω
    simp only [hδ, hφ, hV0, hV1, hV2, hV3]
    split_ifs with h
    · rw [max_eq_right (by linarith)]
      simp only [postMean]; ring
    · rw [max_eq_left (by linarith)]
      rw [← hDω]
      simp only [postMean]; ring
  have hA₁ : Integrable (fun ω ↦ postMean μ₁ σ₁ τ₁ (m₁ ω + ε₁ ω) + max (S ω + c₀) 0) P :=
    hX₁.add hImax
  have hA₂ : Integrable (fun ω ↦ postMean μ₁ σ₁ τ₁ (m₁ ω + ε₁ ω) + max (S ω + c₀) 0 +
      δ ω * (V 0 ω - (1 - b₁) * μ₁)) P := hA₁.add hI₁
  rw [integral_congr_ae (ae_of_all _ hpt), integral_add hA₂ hI₂,
    integral_add hA₁ hI₁, integral_add hX₁ hImax, hEX₁, hEmax, hER₁, hER₂,
    rollValue]
  ring

omit [IsProbabilityMeasure P] in
/-- **Proposition A.4, part 1 (Eq. (13)):** for independent `m₁, m₂ ~ N(μ, σ²)`,
`E[max(m₁, m₂)] = μ + σ/√π`, so perfect information earns `N(μ + σ/√π)`. -/
theorem prop_A4_pi (m₁ m₂ : Ω → ℝ) {μ σ : ℝ} (hσ : 0 < σ) (hind : IndepFun m₁ m₂ P)
    (h₁ : HasLaw m₁ (gaussianReal μ (σ ^ 2).toNNReal) P)
    (h₂ : HasLaw m₂ (gaussianReal μ (σ ^ 2).toNNReal) P) :
    ∫ ω, max (m₁ ω) (m₂ ω) ∂P = μ + σ / √π := by
  have hneg : HasLaw (-m₁) (gaussianReal (-μ) (σ ^ 2).toNNReal) P := gaussianReal_neg h₁
  have hind' : IndepFun m₂ (-m₁) P := hind.symm.comp measurable_id measurable_neg
  have hmap := gaussianReal_add_gaussianReal_of_indepFun hind' h₂ hneg
  set w := √2 * σ with hw
  have hw0 : 0 < w := by positivity
  have hlaw : HasLaw (fun ω ↦ m₂ ω - m₁ ω) (gaussianReal 0 (w ^ 2).toNNReal) P := by
    refine ⟨h₂.aemeasurable.sub h₁.aemeasurable, ?_⟩
    have e : (fun ω ↦ m₂ ω - m₁ ω) = m₂ + -m₁ := by ext ω; simp [sub_eq_add_neg]
    have hvv : (σ ^ 2).toNNReal + (σ ^ 2).toNNReal = (w ^ 2).toNNReal := by
      ext
      rw [NNReal.coe_add, Real.coe_toNNReal _ (sq_nonneg σ), Real.coe_toNNReal _ (sq_nonneg w), hw,
        mul_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      ring
    rw [e, hmap, hvv, add_neg_cancel]
  have hi₁ : Integrable m₁ P := h₁.hasGaussianLaw.integrable
  have hi₂ : Integrable m₂ P := h₂.hasGaussianLaw.integrable
  have hI : ∫ ω, max (m₂ ω - m₁ ω) 0 ∂P = ∫ x, max x 0 ∂gaussianReal 0 (w ^ 2).toNNReal :=
    hlaw.integral_comp (f := fun x ↦ max x 0) (by fun_prop)
  have hmax : Integrable (fun ω ↦ max (m₂ ω - m₁ ω) 0) P := (hi₂.sub hi₁).pos_part
  have hpt : ∀ ω, max (m₁ ω) (m₂ ω) = m₁ ω + max (m₂ ω - m₁ ω) 0 := fun ω ↦ by
    rcases le_total (m₁ ω) (m₂ ω) with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  rw [integral_congr_ae (ae_of_all _ hpt), integral_add hi₁ hmax, mean_of_hasLaw h₁,
    hI, integral_max_zero_gaussianReal_eq_smoothedRelu 0 hw0, zero_div, smoothedRelu_zero, hw,
    Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  have h2 : 0 < √2 := by positivity
  have hπ : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  field_simp

/-- **Proposition A.1 in the symmetric case, combined with Eq. (7):** with common prior
`N(μ, σ²)`, response s.d. `s` and `n₁, n₂ > 0` test units, the
formula `(n₁ + n₂) μ + (N − n₁ − n₂) · rollValue` equals `profitSym`. This is an identity between
formulas; `expected_profit_symmetric` (`RollStage.lean`) states it about the model. -/
theorem prop_A1_symmetric (μ : ℝ) {σ s N n₁ n₂ : ℝ} (hs : 0 < s) (h₁ : 0 < n₁)
    (h₂ : 0 < n₂) :
    (n₁ + n₂) * μ + (N - n₁ - n₂) * rollValue μ μ (vA1 σ σ (s / √n₁) (s / √n₂)) =
      profitSym μ σ s N n₁ n₂ := by
  have hv : vA1 σ σ (s / √n₁) (s / √n₂) = √(info σ s n₁ + info σ s n₂) := by
    rw [vA1, info_eq hs h₁, info_eq hs h₂, div_pow, div_pow, sq_sqrt h₁.le, sq_sqrt h₂.le]
  have hφ0 : gaussianPDFReal 0 1 0 = (√(2 * π))⁻¹ := by
    rw [← smoothedRelu_zero, smoothedRelu_eq_gaussianPDFReal_add_mul_cdf]; ring
  rw [rollValue, hv, sub_self, zero_div, zero_mul, add_zero, hφ0, profitSym]
  ring

end PropA1

end

end FeitBerman
end ExperimentLib
