module

public import Mathlib.Probability.Moments.Covariance
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import PaperLib.Probability.Moments.ConditionalCovariance

/-!
# The optimal common adjustment of two responses

For square-integrable responses `Y₁, Y₀` and weights `w₁, w₀ > 0`, the cost of subtracting a
common adjustment `F` from both is
`J(F) = Var(Y₁ - F) / w₁ + Var(Y₀ - F) / w₀`.
Over the adjustments measurable for a sub-σ-algebra `m` (functions of a covariate `X` when
`m = σ(X)`), `J` is minimized by `F* = (1 - η) E[Y₁ | m] + η E[Y₀ | m]` with
`η = w₁ / (w₁ + w₀)`, and exactly
`J(F) = J(F*) + (1/w₁ + 1/w₀) Var(F - F*)`.
This is Lemma 1 of [najmi2026]. With `w₁ = |T|`, `w₀ = |C|` it is the optimal regression
adjustment of a difference in means, the weights falling "backwards" on the arms.

## Main definitions

* `adjustmentCost μ w₁ w₀ Y₁ Y₀ F`: the functional `J(F)`.
* `optimalAdjustment m μ w₁ w₀ Y₁ Y₀`: `F* = (1 - η) E[Y₁ | m] + η E[Y₀ | m]`.

## Main results

* `covariance_sub_condExp_eq_zero`: a residual `Y - E[Y | m]` is uncorrelated with every
  square-integrable `m`-measurable variable.
* `adjustmentCost_eq_add`: `J(F) = J(F*) + (1/w₁ + 1/w₀) Var(F - F*)`.
* `adjustmentCost_optimal_le`: `F*` minimizes `J`.
* `adjustmentCost_eq_optimal_iff`: the minimizers are exactly `F* + c`, `c` a constant.
* `adjustmentCost_comp_eq_add`: the same for adjustments `f(X)` with `f* = (1 - η) φ₁ + η φ₀`
  built from any measurable versions `φ_w(X) = E[Y_w | X]`.

## Implementation notes

The proof is shorter than the paper's: the cross terms of `Var((Y_w - F*) + (F* - F))` cancel
in the weighted sum because `(Y₁ - F*)/w₁ + (Y₀ - F*)/w₀` is a weighted sum of the residuals
`Y_w - E[Y_w | m]`, which are orthogonal to `m`-measurable variables
(`ProbabilityTheory.integral_mul_sub_condExp_eq_zero` from PaperLib). The paper's auxiliary
two-point variable `U` is not needed.

## References

* [najmi2026]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace ExperimentLib.Statistics.Regression

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Y Y₁ Y₀ F D : Ω → ℝ} {w₁ w₀ : ℝ}

/-- The cost `J(F) = Var(Y₁ - F) / w₁ + Var(Y₀ - F) / w₀` of a common adjustment `F`. -/
noncomputable def adjustmentCost (μ : Measure Ω) (w₁ w₀ : ℝ) (Y₁ Y₀ F : Ω → ℝ) : ℝ :=
  w₁⁻¹ * Var[fun ω ↦ Y₁ ω - F ω; μ] + w₀⁻¹ * Var[fun ω ↦ Y₀ ω - F ω; μ]

/-- The optimal common adjustment `F* = (1 - η) E[Y₁ | m] + η E[Y₀ | m]`,
`η = w₁ / (w₁ + w₀)`. -/
noncomputable def optimalAdjustment {m₀ : MeasurableSpace Ω} (m : MeasurableSpace Ω)
    (μ : Measure[m₀] Ω) (w₁ w₀ : ℝ) (Y₁ Y₀ : Ω → ℝ) : Ω → ℝ :=
  fun ω ↦ (1 - w₁ / (w₁ + w₀)) * μ[Y₁ | m] ω + w₁ / (w₁ + w₀) * μ[Y₀ | m] ω

/-- A residual `Y - E[Y | m]` is uncorrelated with every square-integrable `m`-measurable `D`. -/
theorem covariance_sub_condExp_eq_zero {m : MeasurableSpace Ω} (hm : m ≤ mΩ) (hY : MemLp Y 2 μ)
    (hD : MemLp D 2 μ)
    (hDm : AEStronglyMeasurable[m] D μ) :
    cov[fun ω ↦ Y ω - μ[Y | m] ω, D; μ] = 0 := by
  have hc : MemLp (μ[Y | m]) 2 μ := hY.condExp one_le_two
  have hR : MemLp (fun ω ↦ Y ω - μ[Y | m] ω) 2 μ := hY.sub hc
  rw [covariance_eq_sub hR hD]
  have h1 : μ[(fun ω ↦ Y ω - μ[Y | m] ω) * D] = 0 := by
    have := integral_mul_sub_condExp_eq_zero hm hY hD hDm
    simpa [Pi.mul_apply, mul_comm] using this
  have h2 : μ[fun ω ↦ Y ω - μ[Y | m] ω] = 0 := by
    rw [integral_sub (hY.integrable one_le_two) integrable_condExp, integral_condExp hm,
      sub_self]
  rw [h1, h2, zero_mul, sub_zero]

omit [IsProbabilityMeasure μ] in
lemma memLp_optimalAdjustment {m : MeasurableSpace Ω} (hY₁ : MemLp Y₁ 2 μ) (hY₀ : MemLp Y₀ 2 μ) :
    MemLp (optimalAdjustment m μ w₁ w₀ Y₁ Y₀) 2 μ :=
  ((hY₁.condExp one_le_two).const_mul _).add ((hY₀.condExp one_le_two).const_mul _)

omit [IsProbabilityMeasure μ] in
lemma aestronglyMeasurable_optimalAdjustment {m : MeasurableSpace Ω} :
    AEStronglyMeasurable[m] (optimalAdjustment m μ w₁ w₀ Y₁ Y₀) μ :=
  ((stronglyMeasurable_condExp.const_mul _).add
    (stronglyMeasurable_condExp.const_mul _)).aestronglyMeasurable

/-- **Lemma 1 of [najmi2026]**: for `w₁, w₀ > 0`, square-integrable `Y₁, Y₀`, and a
square-integrable `m`-measurable adjustment `F`,
`J(F) = J(F*) + (1/w₁ + 1/w₀) Var(F - F*)`. -/
theorem adjustmentCost_eq_add {m : MeasurableSpace Ω} (hm : m ≤ mΩ) (hw₁ : 0 < w₁) (hw₀ : 0 < w₀)
    (hY₁ : MemLp Y₁ 2 μ) (hY₀ : MemLp Y₀ 2 μ) (hF : MemLp F 2 μ)
    (hFm : AEStronglyMeasurable[m] F μ) :
    adjustmentCost μ w₁ w₀ Y₁ Y₀ F =
      adjustmentCost μ w₁ w₀ Y₁ Y₀ (optimalAdjustment m μ w₁ w₀ Y₁ Y₀) +
        (w₁⁻¹ + w₀⁻¹) * Var[fun ω ↦ F ω - optimalAdjustment m μ w₁ w₀ Y₁ Y₀ ω; μ] := by
  set S := optimalAdjustment m μ w₁ w₀ Y₁ Y₀ with hSdef
  have hS : MemLp S 2 μ := memLp_optimalAdjustment hY₁ hY₀
  have hSm : AEStronglyMeasurable[m] S μ := aestronglyMeasurable_optimalAdjustment
  set D : Ω → ℝ := fun ω ↦ S ω - F ω
  have hD : MemLp D 2 μ := hS.sub hF
  have hDm : AEStronglyMeasurable[m] D μ := hSm.sub hFm
  have hA₁ : MemLp (fun ω ↦ Y₁ ω - S ω) 2 μ := hY₁.sub hS
  have hA₀ : MemLp (fun ω ↦ Y₀ ω - S ω) 2 μ := hY₀.sub hS
  have hvar (Y : Ω → ℝ) (hA : MemLp (fun ω ↦ Y ω - S ω) 2 μ) :
      Var[fun ω ↦ Y ω - F ω; μ] =
        Var[fun ω ↦ Y ω - S ω; μ] + 2 * cov[fun ω ↦ Y ω - S ω, D; μ] + Var[D; μ] := by
    rw [← variance_add hA hD]
    congr 1; funext ω; simp [D]
  have hR : (fun ω ↦ w₁⁻¹ * (Y₁ ω - S ω) + w₀⁻¹ * (Y₀ ω - S ω)) =
      fun ω ↦ w₁⁻¹ * (Y₁ ω - μ[Y₁ | m] ω) + w₀⁻¹ * (Y₀ ω - μ[Y₀ | m] ω) := by
    funext ω
    simp only [hSdef, optimalAdjustment]
    field_simp
    ring
  have hcov (A B : Ω → ℝ) (hA : MemLp A 2 μ) (hB : MemLp B 2 μ) :
      cov[fun ω ↦ w₁⁻¹ * A ω + w₀⁻¹ * B ω, D; μ] = w₁⁻¹ * cov[A, D; μ] + w₀⁻¹ * cov[B, D; μ] := by
    change cov[(fun ω ↦ w₁⁻¹ * A ω) + (fun ω ↦ w₀⁻¹ * B ω), D; μ] = _
    rw [covariance_add_left (hA.const_mul _) (hB.const_mul _) hD, covariance_const_mul_left,
      covariance_const_mul_left]
  have hzero : w₁⁻¹ * cov[fun ω ↦ Y₁ ω - S ω, D; μ] + w₀⁻¹ * cov[fun ω ↦ Y₀ ω - S ω, D; μ] =
      0 := by
    rw [← hcov _ _ hA₁ hA₀, hR, hcov (fun ω ↦ Y₁ ω - μ[Y₁ | m] ω) (fun ω ↦ Y₀ ω - μ[Y₀ | m] ω)
      (hY₁.sub (hY₁.condExp one_le_two)) (hY₀.sub (hY₀.condExp one_le_two)),
      covariance_sub_condExp_eq_zero hm hY₁ hD hDm,
      covariance_sub_condExp_eq_zero hm hY₀ hD hDm]
    ring
  have hVD : Var[D; μ] = Var[fun ω ↦ F ω - S ω; μ] := by
    rw [← variance_fun_neg]
    congr 1; funext ω; simp [D]
  simp only [adjustmentCost]
  rw [hvar Y₁ hA₁, hvar Y₀ hA₀, hVD]
  linear_combination 2 * hzero

/-- `F*` minimizes the cost `J`. -/
theorem adjustmentCost_optimal_le {m : MeasurableSpace Ω} (hm : m ≤ mΩ) (hw₁ : 0 < w₁)
    (hw₀ : 0 < w₀)
    (hY₁ : MemLp Y₁ 2 μ) (hY₀ : MemLp Y₀ 2 μ) (hF : MemLp F 2 μ)
    (hFm : AEStronglyMeasurable[m] F μ) :
    adjustmentCost μ w₁ w₀ Y₁ Y₀ (optimalAdjustment m μ w₁ w₀ Y₁ Y₀) ≤
      adjustmentCost μ w₁ w₀ Y₁ Y₀ F := by
  rw [adjustmentCost_eq_add hm hw₁ hw₀ hY₁ hY₀ hF hFm, le_add_iff_nonneg_right]
  exact mul_nonneg (by positivity) (variance_nonneg _ _)

/-- The minimizers of `J` are exactly the adjustments `F* + c` with `c` a constant: adding a
constant to `F` does not change `J`. -/
theorem adjustmentCost_eq_optimal_iff {m : MeasurableSpace Ω} (hm : m ≤ mΩ) (hw₁ : 0 < w₁)
    (hw₀ : 0 < w₀)
    (hY₁ : MemLp Y₁ 2 μ) (hY₀ : MemLp Y₀ 2 μ) (hF : MemLp F 2 μ)
    (hFm : AEStronglyMeasurable[m] F μ) :
    adjustmentCost μ w₁ w₀ Y₁ Y₀ F =
        adjustmentCost μ w₁ w₀ Y₁ Y₀ (optimalAdjustment m μ w₁ w₀ Y₁ Y₀) ↔
      ∃ c : ℝ, F =ᵐ[μ] fun ω ↦ optimalAdjustment m μ w₁ w₀ Y₁ Y₀ ω + c := by
  set S := optimalAdjustment m μ w₁ w₀ Y₁ Y₀
  have hS : MemLp S 2 μ := memLp_optimalAdjustment hY₁ hY₀
  have hK : 0 < w₁⁻¹ + w₀⁻¹ := by positivity
  rw [adjustmentCost_eq_add hm hw₁ hw₀ hY₁ hY₀ hF hFm, add_eq_left,
    mul_eq_zero, or_iff_right hK.ne']
  constructor
  · intro h
    have hAE := ae_eq_integral_of_variance_eq_zero (hF.sub hS) h
    refine ⟨μ[F - S], ?_⟩
    filter_upwards [hAE] with ω hω
    rw [Pi.sub_apply] at hω
    linarith
  · rintro ⟨c, hc⟩
    have : (fun ω ↦ F ω - S ω) =ᵐ[μ] fun _ ↦ c := by
      filter_upwards [hc] with ω hω
      rw [hω]; ring
    rw [variance_congr this]
    simp [variance, evariance]

/-- **Lemma 1 of [najmi2026], for functions of a covariate**: let `φ₁, φ₀` be measurable with
`φ_w(X) = E[Y_w | X]` almost surely (versions of `x ↦ E[Y_w | X = x]`) and
`f* = (1 - η) φ₁ + η φ₀`. For every measurable `f` with `f(X)` square integrable,
`J(f) = J(f*) + (1/w₁ + 1/w₀) Var(f(X) - f*(X))`, so `f*` minimizes `J`. -/
theorem adjustmentCost_comp_eq_add {𝒳 : Type*} [m𝒳 : MeasurableSpace 𝒳] {X : Ω → 𝒳}
    (hX : Measurable X) (hw₁ : 0 < w₁) (hw₀ : 0 < w₀) (hY₁ : MemLp Y₁ 2 μ)
    (hY₀ : MemLp Y₀ 2 μ) {φ₁ φ₀ : 𝒳 → ℝ} (hφ₁ : (fun ω ↦ φ₁ (X ω)) =ᵐ[μ] μ[Y₁ | m𝒳.comap X])
    (hφ₀ : (fun ω ↦ φ₀ (X ω)) =ᵐ[μ] μ[Y₀ | m𝒳.comap X]) {f : 𝒳 → ℝ} (hf : Measurable f)
    (hfX : MemLp (fun ω ↦ f (X ω)) 2 μ) :
    let fstar : 𝒳 → ℝ := fun x ↦ (1 - w₁ / (w₁ + w₀)) * φ₁ x + w₁ / (w₁ + w₀) * φ₀ x
    adjustmentCost μ w₁ w₀ Y₁ Y₀ (fun ω ↦ f (X ω)) =
        adjustmentCost μ w₁ w₀ Y₁ Y₀ (fun ω ↦ fstar (X ω)) +
          (w₁⁻¹ + w₀⁻¹) * Var[fun ω ↦ f (X ω) - fstar (X ω); μ] ∧
      adjustmentCost μ w₁ w₀ Y₁ Y₀ (fun ω ↦ fstar (X ω)) ≤
        adjustmentCost μ w₁ w₀ Y₁ Y₀ (fun ω ↦ f (X ω)) := by
  intro fstar
  have hm : m𝒳.comap X ≤ mΩ := hX.comap_le
  have hS : (fun ω ↦ fstar (X ω)) =ᵐ[μ] optimalAdjustment (m𝒳.comap X) μ w₁ w₀ Y₁ Y₀ := by
    filter_upwards [hφ₁, hφ₀] with ω h1 h0
    simp only [fstar, optimalAdjustment, h1, h0]
  have hcost : adjustmentCost μ w₁ w₀ Y₁ Y₀ (fun ω ↦ fstar (X ω)) =
      adjustmentCost μ w₁ w₀ Y₁ Y₀ (optimalAdjustment (m𝒳.comap X) μ w₁ w₀ Y₁ Y₀) := by
    simp only [adjustmentCost]
    congr 2
    · exact variance_congr (by filter_upwards [hS] with ω h; rw [h])
    · exact variance_congr (by filter_upwards [hS] with ω h; rw [h])
  have hvar : Var[fun ω ↦ f (X ω) - fstar (X ω); μ] =
      Var[fun ω ↦ f (X ω) - optimalAdjustment (m𝒳.comap X) μ w₁ w₀ Y₁ Y₀ ω; μ] :=
    variance_congr (by filter_upwards [hS] with ω h; rw [h])
  have hfm : AEStronglyMeasurable[m𝒳.comap X] (fun ω ↦ f (X ω)) μ :=
    (hf.comp (comap_measurable X)).stronglyMeasurable.aestronglyMeasurable
  rw [hcost, hvar]
  exact ⟨adjustmentCost_eq_add hm hw₁ hw₀ hY₁ hY₀ hfX hfm,
    adjustmentCost_optimal_le hm hw₁ hw₀ hY₁ hY₀ hfX hfm⟩

end ExperimentLib.Statistics.Regression
