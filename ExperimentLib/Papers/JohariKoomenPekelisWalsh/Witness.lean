/-
Non-vacuity witnesses for the data models of Johari, Pekelis & Walsh (arXiv:1512.04922v3).

The mSPRT theorems assume independent observations with a given law. Such sequences exist on
the infinite product space (`MeasureTheory.Measure.infinitePi`).

* `exists_isIIDNormal`: independent `N(θ, σ²)` observations (`IsIIDNormal`).
* `exists_isTwoStreamNormal`: two independent normal streams (`IsTwoStreamNormal`).
* `expFam_normal`, `expFam_normal_norm`, `exists_isIIDExpFam`: the unit-variance normal family
  is the exponential family with base density `φ` and `ψ(θ) = θ²/2`, normalized for every `θ`,
  so `IsIIDExpFam` and the hypotheses of `expFam_msprt_typeI` hold with `Θ = ℝ`.
-/
module

public import ExperimentLib.Papers.JohariKoomenPekelisWalsh.ExpFamMSPRT
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal

namespace ExperimentLib
namespace JohariKoomenPekelisWalsh

open Statistics.Sequential

/-- **Independent normal observations exist**: the coordinates of the infinite product of
`N(θ, σ²)`. -/
theorem exists_isIIDNormal (θ : ℝ) (σ2 : ℝ≥0) :
    ∃ μ : Measure (ℕ → ℝ), IsProbabilityMeasure μ ∧ IsIIDNormal μ (fun i ω => ω i) θ σ2 := by
  refine ⟨Measure.infinitePi fun _ => gaussianReal θ σ2, inferInstance,
    ⟨fun i => measurable_pi_apply i, ?_, fun i => Measure.infinitePi_map_eval _ i⟩⟩
  exact iIndepFun_infinitePi (P := fun _ : ℕ => gaussianReal θ σ2) (X := fun _ => id)
    fun _ => measurable_id

/-- **Two independent normal streams exist**: the coordinates of the infinite product of
`N(μ₀, σ²) ⊗ N(μ₁, σ²)`. -/
theorem exists_isTwoStreamNormal (μ₀ μ₁ : ℝ) (σ2 : ℝ≥0) :
    ∃ μ : Measure (ℕ → ℝ × ℝ), IsProbabilityMeasure μ ∧
      IsTwoStreamNormal μ (fun i ω => (ω i).1) (fun i ω => (ω i).2) μ₀ μ₁ σ2 := by
  set ν : Measure (ℝ × ℝ) := (gaussianReal μ₀ σ2).prod (gaussianReal μ₁ σ2) with hν
  set μ : Measure (ℕ → ℝ × ℝ) := Measure.infinitePi fun _ => ν with hμ
  have heval : ∀ i, μ.map (fun ω => ω i) = ν := fun i => Measure.infinitePi_map_eval _ i
  have hfst : ∀ i, μ.map (fun ω => (ω i).1) = gaussianReal μ₀ σ2 := by
    intro i
    have h1 : (fun ω : ℕ → ℝ × ℝ => (ω i).1) = Prod.fst ∘ fun ω => ω i := rfl
    rw [h1, ← Measure.map_map measurable_fst (measurable_pi_apply i), heval, hν,
      Measure.map_fst_prod, measure_univ, one_smul]
  have hsnd : ∀ i, μ.map (fun ω => (ω i).2) = gaussianReal μ₁ σ2 := by
    intro i
    have h1 : (fun ω : ℕ → ℝ × ℝ => (ω i).2) = Prod.snd ∘ fun ω => ω i := rfl
    rw [h1, ← Measure.map_map measurable_snd (measurable_pi_apply i), heval, hν,
      Measure.map_snd_prod, measure_univ, one_smul]
  refine ⟨μ, inferInstance, ⟨fun i => measurable_fst.comp (measurable_pi_apply i),
    fun i => measurable_snd.comp (measurable_pi_apply i), ?_, fun i => ?_, hfst, hsnd⟩⟩
  · exact iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun _ => id) fun _ => measurable_id
  · have hmf : Measurable fun ω : ℕ → ℝ × ℝ => (ω i).1 :=
      measurable_fst.comp (measurable_pi_apply i)
    have hms : Measurable fun ω : ℕ → ℝ × ℝ => (ω i).2 :=
      measurable_snd.comp (measurable_pi_apply i)
    rw [indepFun_iff_map_prod_eq_prod_map_map hmf.aemeasurable hms.aemeasurable, hfst, hsnd]
    exact heval i

/-- The unit-variance normal family is an exponential family: with base density the standard
normal `φ` and `ψ(θ) = θ²/2`, `φ(x) exp(θx − θ²/2)` is the `N(θ, 1)` density. -/
theorem expFam_normal (θ x : ℝ) :
    expFam (gaussianPDFReal 0 1) (fun θ => θ ^ 2 / 2) θ x = gaussianPDFReal θ 1 x := by
  unfold expFam gaussianPDFReal
  rw [mul_assoc, ← exp_add]
  congr 2
  simp only [NNReal.coe_one]
  ring

/-- The normal exponential family is normalized at every `θ`. -/
theorem expFam_normal_norm (θ : ℝ) :
    ∫ x, expFam (gaussianPDFReal 0 1) (fun θ => θ ^ 2 / 2) θ x = 1 := by
  simp_rw [expFam_normal]
  exact integral_gaussianPDFReal_eq_one θ one_ne_zero

/-- **The hypotheses of the exponential-family mSPRT hold for normal data**: there are
independent observations with density `expFam φ (θ²/2) θ₀` with respect to Lebesgue measure. -/
theorem exists_isIIDExpFam (θ₀ : ℝ) :
    ∃ μ : Measure (ℕ → ℝ), IsProbabilityMeasure μ ∧
      IsIIDExpFam μ (fun i ω => ω i) volume (gaussianPDFReal 0 1) (fun θ => θ ^ 2 / 2) θ₀ := by
  obtain ⟨μ, hμ, h⟩ := exists_isIIDNormal θ₀ 1
  refine ⟨μ, hμ, ⟨h.meas, h.indep, fun i => ?_⟩⟩
  rw [h.law, gaussianReal_of_var_ne_zero θ₀ one_ne_zero, gaussianPDF_def]
  simp_rw [expFam_normal]

end JohariKoomenPekelisWalsh
end ExperimentLib
