/-
Lindon, Ham, Tingley & Bojinov (arXiv:2210.08589v5): satisfiability witnesses that apply each
theorem to a concrete model, with every hypothesis discharged.

* The normal model: the coordinates of `⊗ N(0, 1)` on `ℕ → ℝ`, with their data filtration.
  Lemma 3.1 and Corollary 4.3 use the likelihood ratio `E ≡ 1` of this law against itself;
  Lemma 5.1 uses eq. (20) with `g = σ² = 1`.
* Proposition 5.3 uses the point mass on a one-point space, with constant rows `w = 1`, `y = 0`
  (so `γ = 0`, `Ω_W = 1`); constant rows are independent and identically distributed.
-/
module

public import ExperimentLib.Papers.LindonHamTingley.InvariantLR
public import ExperimentLib.Papers.LindonHamTingley.GaussianMixture
public import ExperimentLib.Papers.LindonHamTingley.StrongConsistency
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal Matrix

namespace ExperimentLib
namespace LindonHamTingley
namespace WitnessApplied

open Statistics.Sequential

/-! ### The normal model -/

/-- The observations: the coordinates. -/
abbrev X : ℕ → (ℕ → ℝ) → ℝ := fun i ω => ω i

/-- Independent `N(0, 1)` observations. -/
noncomputable abbrev μN : Measure (ℕ → ℝ) := Measure.infinitePi fun _ => gaussianReal 0 1

lemma hN : IsIIDNormal μN X 0 1 :=
  ⟨fun i => measurable_pi_apply i,
    iIndepFun_infinitePi (P := fun _ : ℕ => gaussianReal 0 1) (X := fun _ => id)
      fun _ => measurable_id,
    fun i => Measure.infinitePi_map_eval _ i⟩

/-- The data filtration. -/
noncomputable abbrev 𝒢N : Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (ℕ → ℝ)) :=
  dataFiltration X hN.meas

/-- Lemma 3.1 for the one-element family `{μN}` and `E ≡ 1`, the likelihood ratio of `μN`
against itself. -/
theorem martingale_lr_of_invariant_model :
    Martingale (fun (_ : ℕ) (_ : ℕ → ℝ) => (1 : ℝ)) 𝒢N μN ∧
      (∀ _ : ℕ, μN[fun _ : ℕ → ℝ => (1 : ℝ)] = 1) ∧
      (∀ (_ : ℕ) (_ : ℕ → ℝ), (0 : ℝ) ≤ 1) ∧
      ∀ α : ℝ, 0 < α → μN {_ω | ∃ _ : ℕ, 1 / α ≤ (1 : ℝ)} ≤ ENNReal.ofReal α :=
  martingale_lr_of_invariant (fun _ : Unit => μN) μN μN (isLRProcess_one 𝒢N μN)
    (fun _ _ _ _ => rfl) ()

/-- Corollary 4.3's p-value for `E ≡ 1` in the normal model. -/
theorem pValue_typeI_model {α : ℝ} (hα : 0 < α) :
    μN {_ω | ∃ _ : ℕ, 1 / (1 : ℝ) ≤ α} ≤ ENNReal.ofReal α :=
  (isLRProcess_one 𝒢N μN).pValue_typeI (fun _ _ => one_pos) hα

/-- Lemma 5.1 (`k = 1`) for independent `N(0, 1)` observations with `g = 1`. -/
theorem martingale_gaussMixE_model :
    Martingale (fun n ω => gaussMixE ((1 : ℝ≥0) : ℝ) ((1 : ℝ≥0) : ℝ) 0 n (sampleMean X n ω))
        (dataFiltration X hN.meas) μN ∧
      (∀ n ω, 0 ≤ gaussMixE ((1 : ℝ≥0) : ℝ) ((1 : ℝ≥0) : ℝ) 0 n (sampleMean X n ω)) ∧
      μN[fun ω => gaussMixE ((1 : ℝ≥0) : ℝ) ((1 : ℝ≥0) : ℝ) 0 0 (sampleMean X 0 ω)] = 1 :=
  martingale_gaussMixE hN one_ne_zero one_ne_zero

/-! ### Proposition 5.3: constant rows -/

open StrongConsistency

/-- The point mass on the one-point space. -/
noncomputable abbrev P₁ : Measure Unit := Measure.dirac ()

/-- Constant rows `(w, y) = (1, 0)`. -/
abbrev Z₁ : ℕ → Unit → (Unit → ℝ) × ℝ := fun _ _ => (fun _ => 1, 0)

lemma hind : Pairwise fun i j => IndepFun (Z₁ i) (Z₁ j) P₁ :=
  fun _ _ _ => indepFun_const_left _ _

lemma hident : ∀ i, IdentDistrib (Z₁ i) (Z₁ 0) P₁ P₁ :=
  fun _ => IdentDistrib.refl aemeasurable_const

lemma hdet : (gramPop P₁ Z₁).det ≠ 0 := by
  simp [gramPop, Matrix.det_unique]

lemma horth : ∀ j, ∫ ω, (Z₁ 0 ω).1 j * resid 0 (Z₁ 0 ω) ∂P₁ = 0 := by
  simp [resid]

/-- Proposition 5.3, OLS, for constant rows: `γ̂ₙ → 0` almost surely. -/
theorem ae_tendsto_olsHat_model :
    ∀ᵐ ω ∂P₁, Tendsto (fun n => olsHat Z₁ n ω) atTop (𝓝 0) :=
  ae_tendsto_olsHat hind hident (fun _ _ => .of_finite) (fun _ => .of_finite)
    hdet horth

/-- Proposition 5.3, sandwich meat, for constant rows and normalizer `n`. -/
theorem ae_tendsto_meatHat_model :
    ∀ᵐ ω ∂P₁, Tendsto (fun n => meatHat 0 Z₁ n ω) atTop (𝓝 (meatPop P₁ 0 Z₁)) :=
  ae_tendsto_meatHat hind hident (fun _ _ => .of_finite) (fun _ => .of_finite)
    hdet horth (fun _ _ => .of_finite) (fun _ _ _ => .of_finite)
    (fun _ _ _ _ => .of_finite) 0

/-- Proposition 5.3, sandwich, for constant rows, `E = 1` and normalizer `n`. -/
theorem ae_tendsto_sandwich_model :
    ∀ᵐ ω ∂P₁, Tendsto
      (fun n => (1 : Matrix Unit Unit ℝ) * (gramHat Z₁ n ω)⁻¹ * meatHat 0 Z₁ n ω
        * (gramHat Z₁ n ω)⁻¹ * (1 : Matrix Unit Unit ℝ)ᵀ)
      atTop (𝓝 ((1 : Matrix Unit Unit ℝ) * (gramPop P₁ Z₁)⁻¹ * meatPop P₁ 0 Z₁
        * (gramPop P₁ Z₁)⁻¹ * (1 : Matrix Unit Unit ℝ)ᵀ)) :=
  ae_tendsto_sandwich hind hident 1 (fun _ _ => .of_finite)
    (fun _ => .of_finite) hdet horth (fun _ _ => .of_finite)
    (fun _ _ _ => .of_finite) (fun _ _ _ _ => .of_finite) 0

end WitnessApplied
end LindonHamTingley
end ExperimentLib
