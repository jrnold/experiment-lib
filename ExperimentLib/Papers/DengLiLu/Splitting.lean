/-
Experiment splitting in Deng, Li & Lu (arXiv:1910.03788v2), §2.2 and §4.1.

Split B's estimate is `Δ_B = μ + ε_B`, with noise `ε_B` independent of `(μ, Δ_A)` and mean zero.
Then
* §2.2 (Coey & Cunningham's regression with experiment splitting): `E(Δ_B | Δ_A) = E(μ | Δ_A)`,
  so regressing `Δ_B` on `Δ_A` estimates the posterior mean without a prior;
* §4.1: `E(Δ_B² | Δ_A) = E(μ² | Δ_A) + E ε_B²` (the paper's `σ²/N_B`), so a second regression
  recovers the posterior second moment.
The first needs only `ε_B ⊥ Δ_A`; the second uses `ε_B ⊥ (μ, Δ_A)` for the cross term.
-/
module

public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

@[expose] public section

namespace ExperimentLib
namespace DengLiLu

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- §2.2: if `ε_B` is independent of `Δ_A` with mean zero, `E(μ + ε_B | Δ_A) = E(μ | Δ_A)`. -/
theorem split_mean {μ ΔA ε : Ω → ℝ} (hμ : Integrable μ P) (hε : Integrable ε P)
    (hεm : Measurable ε) (hAm : Measurable ΔA)
    (hind : Indep (MeasurableSpace.comap ε inferInstance) (MeasurableSpace.comap ΔA inferInstance)
    P)
    (h0 : ∫ ω, ε ω ∂P = 0) :
    P[fun ω ↦ μ ω + ε ω | MeasurableSpace.comap ΔA inferInstance]
      =ᵐ[P] P[μ | MeasurableSpace.comap ΔA inferInstance] := by
  have hε0 : P[ε | MeasurableSpace.comap ΔA inferInstance] =ᵐ[P] fun _ ↦ (0 : ℝ) := by
    have := condExp_indep_eq hεm.comap_le hAm.comap_le
      (Measurable.of_comap_le le_rfl).stronglyMeasurable hind
    rwa [h0] at this
  have hadd := condExp_add hμ hε (MeasurableSpace.comap ΔA inferInstance)
  filter_upwards [hadd, hε0] with ω h1 h2
  change P[μ + ε | _] ω = _
  rw [h1, Pi.add_apply, h2, add_zero]

/-- §4.1: if `ε_B` is independent of `(μ, Δ_A)` with mean zero,
`E((μ + ε_B)² | Δ_A) = E(μ² | Δ_A) + E ε_B²`. -/
theorem split_second_moment {μ ΔA ε : Ω → ℝ} (hμm : Measurable μ) (hεm : Measurable ε)
    (hAm : Measurable ΔA) (hμ2 : Integrable (fun ω ↦ μ ω ^ 2) P)
    (hε2 : Integrable (fun ω ↦ ε ω ^ 2) P) (hε : Integrable ε P)
    (hμε : Integrable (fun ω ↦ μ ω * ε ω) P)
    (hind : Indep (MeasurableSpace.comap ε inferInstance)
      (MeasurableSpace.comap (fun ω ↦ (μ ω, ΔA ω)) inferInstance) P)
    (h0 : ∫ ω, ε ω ∂P = 0) :
    P[fun ω ↦ (μ ω + ε ω) ^ 2 | MeasurableSpace.comap ΔA inferInstance]
      =ᵐ[P] fun ω ↦ P[fun ω ↦ μ ω ^ 2 | MeasurableSpace.comap ΔA inferInstance] ω
        + ∫ ω, ε ω ^ 2 ∂P := by
  have hJm : Measurable[mΩ] (fun ω ↦ (μ ω, ΔA ω)) := hμm.prodMk hAm
  have hJ := hJm.comap_le
  have hA := hAm.comap_le
  set mA := MeasurableSpace.comap ΔA (inferInstance : MeasurableSpace ℝ)
  set mJ := MeasurableSpace.comap (fun ω ↦ (μ ω, ΔA ω)) (inferInstance : MeasurableSpace (ℝ × ℝ))
  have hpairJ : Measurable[mJ] (fun ω ↦ (μ ω, ΔA ω)) := Measurable.of_comap_le le_rfl
  have hAJ : mA ≤ mJ := (measurable_snd.comp hpairJ).comap_le
  have hindA : Indep (MeasurableSpace.comap ε inferInstance) mA P :=
    indep_of_indep_of_le_right hind hAJ
  have hεsm : StronglyMeasurable[MeasurableSpace.comap ε inferInstance] ε :=
    (Measurable.of_comap_le le_rfl).stronglyMeasurable
  have hε2sm : StronglyMeasurable[MeasurableSpace.comap ε inferInstance] (fun ω ↦ ε ω ^ 2) :=
    ((Measurable.of_comap_le le_rfl).pow_const 2).stronglyMeasurable
  -- the noise term
  have hT3 : P[fun ω ↦ ε ω ^ 2 | mA] =ᵐ[P] fun _ ↦ ∫ ω, ε ω ^ 2 ∂P :=
    condExp_indep_eq hεm.comap_le hA hε2sm hindA
  -- the cross term
  have hεJ : P[ε | mJ] =ᵐ[P] fun _ ↦ (0 : ℝ) := by
    have := condExp_indep_eq hεm.comap_le hJ hεsm hind
    rwa [h0] at this
  have hμJ : StronglyMeasurable[mJ] μ :=
    (measurable_fst.comp hpairJ).stronglyMeasurable
  have hcrossJ : P[fun ω ↦ μ ω * ε ω | mJ] =ᵐ[P] fun _ ↦ (0 : ℝ) := by
    have := condExp_mul_of_stronglyMeasurable_left hμJ hμε hε
    filter_upwards [this, hεJ] with ω h1 h2
    change P[μ * ε | mJ] ω = 0
    rw [h1, Pi.mul_apply, h2, mul_zero]
  have hcross : P[fun ω ↦ μ ω * ε ω | mA] =ᵐ[P] fun _ ↦ (0 : ℝ) := by
    have h1 := (condExp_condExp_of_le (f := fun ω ↦ μ ω * ε ω) hAJ hJ (μ := P)).symm
    have h2 := condExp_congr_ae (m := mA) hcrossJ
    rw [condExp_const hA] at h2
    exact h1.trans h2
  -- assemble
  have hsplit : (fun ω ↦ (μ ω + ε ω) ^ 2)
      = (fun ω ↦ μ ω ^ 2) + (fun ω ↦ 2 * (μ ω * ε ω)) + fun ω ↦ ε ω ^ 2 := by
    ext ω; simp only [Pi.add_apply]; ring
  have h2με : Integrable (fun ω ↦ 2 * (μ ω * ε ω)) P := hμε.const_mul 2
  rw [hsplit]
  have e1 := condExp_add (hμ2.add h2με) hε2 mA
  have e2 := condExp_add hμ2 h2με mA
  have e3 : P[fun ω ↦ 2 * (μ ω * ε ω) | mA] =ᵐ[P] fun _ ↦ (0 : ℝ) := by
    have := condExp_smul (μ := P) (2 : ℝ) (fun ω ↦ μ ω * ε ω) mA
    filter_upwards [this, hcross] with ω h1 h2
    change P[(2 : ℝ) • (fun ω ↦ μ ω * ε ω) | mA] ω = 0
    rw [h1, Pi.smul_apply, h2, smul_zero]
  filter_upwards [e1, e2, e3, hT3] with ω h1 h2 h3 h4
  rw [h1, Pi.add_apply, h2, Pi.add_apply, h3, h4, add_zero]

end DengLiLu
end ExperimentLib
