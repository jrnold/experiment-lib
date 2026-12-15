/-
Non-vacuity witnesses for Lindon & Malek (arXiv:2011.03567v2).

* `exists_isIIDCat`: for every `θ` in the closed simplex there are independent
  `Multinomial(1, θ)` observations (coordinates of an infinite product measure), so the
  hypotheses of Theorems 2.1–2.4 and Corollary 2.5 can hold.
* `exists_isIIDCat_softmax`: the same for `θ = σ_ρ(δ)`, the hypothesis of Theorem 3.1,
  Corollary 3.2 and the composite tests.
* `mem_confSet_zero`: before any data, `C_0(u)` is the whole simplex for `u < 1`, so the
  nonemptiness hypothesis of `sSup_closedConfSet_eq_jUpper` holds.
* `not_martingale_bfProc_boundary`: Theorem 2.1 fails for a null on the boundary of the simplex.
  With `θ₀ = (1, 0)` and `α = (1, 1)`, `E[O_1(θ₀)] = 1/2 ≠ 1 = O_0(θ₀)`, so `O_n(θ₀)` is not a
  martingale (it is a strict supermartingale, `supermartingale_bfProc`).
-/
module

public import ExperimentLib.Papers.LindonMalek.Bernoulli
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace ExperimentLib
namespace LindonMalek

variable {ι : Type*} [Fintype ι]

/-- The categorical law `θ` as a probability measure on `ι`. -/
noncomputable def catMeasure [MeasurableSpace ι] (θ : ι → ℝ) (h0 : ∀ j, 0 ≤ θ j)
    (h1 : ∑ j, θ j = 1) : Measure ι :=
  (PMF.ofFintype (fun j => ENNReal.ofReal (θ j))
    (by rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => h0 j, h1, ENNReal.ofReal_one])).toMeasure

/-- **Independent `Multinomial(1, θ)` observations exist** for every `θ` in the closed simplex:
the coordinates of the infinite product of the categorical law. -/
theorem exists_isIIDCat [MeasurableSpace ι] [MeasurableSingletonClass ι] {θ : ι → ℝ}
    (h0 : ∀ j, 0 ≤ θ j) (h1 : ∑ j, θ j = 1) :
    ∃ μ : Measure (ℕ → ι), IsProbabilityMeasure μ ∧ IsIIDCat μ (fun n ω => ω n) θ := by
  set ν := catMeasure θ h0 h1 with hν
  have : IsProbabilityMeasure ν := by rw [hν, catMeasure]; infer_instance
  refine ⟨Measure.infinitePi fun _ => ν, inferInstance,
    ⟨fun n => measurable_pi_apply n, ?_, fun n j => ?_⟩⟩
  · exact iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun _ => id) fun _ => measurable_id
  · have hmap := Measure.infinitePi_map_eval (fun _ : ℕ => ν) n
    have hpre : {ω : ℕ → ι | ω n = j} = (fun ω => ω n) ⁻¹' {j} := rfl
    rw [measureReal_def, hpre,
      ← Measure.map_apply (measurable_pi_apply n) (measurableSet_singleton j), hmap, hν,
      catMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton j),
      PMF.ofFintype_apply]
    exact ENNReal.toReal_ofReal (h0 j)

/-- Independent observations with law `σ_ρ(δ)` exist when every `ρᵢ > 0`. -/
theorem exists_isIIDCat_softmax [MeasurableSpace ι] [MeasurableSingletonClass ι] [Nonempty ι]
    {ρ : ι → ℝ} (hρ : ∀ i, 0 < ρ i) (δ : ι → ℝ) :
    ∃ μ : Measure (ℕ → ι), IsProbabilityMeasure μ ∧
      IsIIDCat μ (fun n ω => ω n) (softmaxρ ρ δ) :=
  exists_isIIDCat (fun i => (softmaxρ_pos hρ δ i).le) (sum_softmaxρ hρ δ)

/-- Before any data, `C_0(u)` is the whole simplex for `u < 1`. -/
theorem mem_confSet_zero [Nonempty ι] {α : ι → ℝ} (hα : ∀ i, 0 < α i) {u : ℝ} (hu : u < 1)
    {θ : ι → ℝ} (h0 : ∀ j, 0 ≤ θ j) (h1 : ∑ j, θ j = 1) : θ ∈ confSet α u 0 :=
  ⟨h0, h1, by simpa [dirRatio_zero hα] using hu⟩

/-! ### Theorem 2.1 on the boundary of the simplex -/

/-- **Theorem 2.1 fails on the boundary.** For the null `θ₀ = (1, 0)` and the uniform prior
`α = (1, 1)`, the posterior odds under the null have `E[O_1(θ₀)] = 1/2`, while `O_0(θ₀) = 1`; so
`O_n(θ₀)` is not a martingale. -/
theorem not_martingale_bfProc_boundary :
    ∃ (μ : Measure (ℕ → Fin 2)) (h : IsIIDCat μ (fun n ω => ω n) ![1, 0]),
      IsProbabilityMeasure μ ∧
      ∫ ω, bfProc ![1, 1] ![1, 0] (fun n ω => ω n) 1 ω ∂μ = 1 / 2 ∧
      ¬ Martingale (bfProc ![1, 1] ![1, 0] (fun n ω => ω n)) (catFiltration _ h.meas) μ := by
  have h0 : ∀ j : Fin 2, (0 : ℝ) ≤ ![1, 0] j := fun j => by fin_cases j <;> simp
  obtain ⟨μ, hμ, h⟩ := exists_isIIDCat (ι := Fin 2) (θ := ![1, 0]) h0 (by simp)
  have hα : ∀ i : Fin 2, (0 : ℝ) < ![1, 1] i := fun i => by fin_cases i <;> simp
  have h1 : ∫ ω, bfProc ![1, 1] ![1, 0] (fun n ω => ω n) 1 ω ∂μ = 1 / 2 := by
    rw [bfProc_eq_predLR hα, ← setIntegral_univ,
      setIntegral_predLR_succ (fun n => measurable_catFiltration le_rfl) h.indep_succ
        (fun n j => measurable_pred _ n j) h0
        (fun n ω j => pred_nonneg (fun i => (hα i).le) _ j)
        (fun n ω => (pred_sum hα _).le) 0 MeasurableSet.univ]
    simp [predLR_zero, pred, Fin.sum_univ_two, h.law]
    norm_num
  refine ⟨μ, h, hμ, h1, fun hmart => ?_⟩
  have h01 := hmart.setIntegral_eq (zero_le_one' ℕ) (MeasurableSet.univ (α := ℕ → Fin 2))
  rw [setIntegral_univ, setIntegral_univ, h1] at h01
  simp [bfProc_zero hα] at h01

end LindonMalek
end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.LindonMalek

@[deprecated (since := "2026-12-13")]
alias thm_2_1_boundary_counterexample := not_martingale_bfProc_boundary

end ExperimentLib.LindonMalek
