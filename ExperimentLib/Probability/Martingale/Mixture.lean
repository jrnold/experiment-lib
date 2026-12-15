module

public import ExperimentLib.Probability.Martingale.Ville
public import PaperLib.Probability.Martingale.MixtureSelfNormalized
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Likelihood-ratio products and mixture martingales

Running products of independent mean-one factors are martingales, and mixtures of martingales
over a parameter are martingales (the method of mixtures, [robbins1970]). These are the
likelihood-ratio processes of sequential tests.

## Main definitions

* `prodProc Y n = ∏_{i < n} Y (i+1)`, the running product.

## Main results

* `prodProc_martingale`: if each factor `Y (n+1)` is `𝒢 (n+1)`-measurable, integrable,
  independent of `𝒢 n` and has mean `1`, the running product is a martingale.
* `mixture_martingale`: a probability mixture of nonnegative mean-one martingales, jointly
  measurable in `(θ, ω)`, is a martingale with mean `1`; `mixture_typeI` adds Ville's bound.
* `mixture_supermartingale`: a weighted mixture `∫ w θ M θ n dν(θ)` of nonnegative
  supermartingales, bounded at each time, is a supermartingale.
* `lr_mean_one`: `E_{f₀}[f₁(X)/f₀(X)] = 1` when `X` has density `f₀ > 0` and `f₁` is a density.

## Implementation notes

Collected from `Papers/JohariKoomenPekelisWalsh/MixtureMartingale.lean` and
`Papers/HamBojinovLindon/Mixture.lean`. Both mixture statements are bridges to PaperLib's
`MeasureTheory.martingale_mixtureProcess` and `MeasureTheory.supermartingale_mixtureProcess`
(`PaperLib/Probability/Martingale/MixtureSelfNormalized.lean`). PaperLib indexes the family as
`M n ω θ` and asks for joint measurability on `ℱ n ⊗ Θ`; here it is `M θ n ω` on `Θ ⊗ 𝒢 n`.
PaperLib's `runningProductProcess` gives only the e-process inequality, not the martingale
property, so `prodProc_martingale` stays here.

## References

* [robbins1970]
* [johari2022]
-/

@[expose] public section

open MeasureTheory Finset Filter ProbabilityTheory
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory

namespace ExperimentLib
namespace Probability
namespace Martingale

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {𝒢 : Filtration ℕ m0}

/-! ### Products of independent mean-one factors -/

/-- The running product `∏_{i < n} Y (i+1)` (empty product `1` at `n = 0`). -/
noncomputable def prodProc (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ := ∏ i ∈ range n, Y (i + 1) ω

lemma prodProc_succ (Y : ℕ → Ω → ℝ) (n : ℕ) :
    prodProc Y (n + 1) = prodProc Y n * Y (n + 1) := by
  funext ω; simp [prodProc, prod_range_succ]

lemma prodProc_zero (Y : ℕ → Ω → ℝ) : prodProc Y 0 = 1 := by funext ω; simp [prodProc]

lemma prodProc_stronglyMeasurable {Y : ℕ → Ω → ℝ}
    (hY : ∀ n, StronglyMeasurable[𝒢 (n + 1)] (Y (n + 1))) (n : ℕ) :
    StronglyMeasurable[𝒢 n] (prodProc Y n) := by
  induction n with
  | zero => rw [prodProc_zero]; exact stronglyMeasurable_const
  | succ n ih =>
    rw [prodProc_succ]
    exact (ih.mono (𝒢.mono (Nat.le_succ n))).mul (hY n)

/-- A `𝒢 n`-measurable function is independent of a factor independent of `𝒢 n`. -/
lemma indepFun_of_indep {Z W : Ω → ℝ} {m : MeasurableSpace Ω} (hZ : StronglyMeasurable[m] Z)
    (hW : Indep (MeasurableSpace.comap W inferInstance) m μ) : IndepFun Z W μ := by
  rw [IndepFun_iff_Indep]
  refine (indep_of_indep_of_le_left hW le_rfl).symm.symm |> fun h => ?_
  exact indep_of_indep_of_le_left h.symm (hZ.measurable.comap_le)

/-- **Product martingale.** If each `Y (n+1)` is `𝒢 (n+1)`-measurable, integrable, independent
of `𝒢 n` and has mean `1`, then `∏_{i < n} Y (i+1)` is a martingale. -/
theorem prodProc_martingale [IsProbabilityMeasure μ] {Y : ℕ → Ω → ℝ}
    (hY : ∀ n, StronglyMeasurable[𝒢 (n + 1)] (Y (n + 1)))
    (hint : ∀ n, Integrable (Y (n + 1)) μ)
    (hindep : ∀ n, Indep (MeasurableSpace.comap (Y (n + 1)) inferInstance) (𝒢 n) μ)
    (hmean : ∀ n, μ[Y (n + 1)] = 1) :
    Martingale (prodProc Y) 𝒢 μ := by
  have hsm := prodProc_stronglyMeasurable hY
  have hind : ∀ n, IndepFun (prodProc Y n) (Y (n + 1)) μ := fun n =>
    indepFun_of_indep (hsm n) (hindep n)
  have hPint : ∀ n, Integrable (prodProc Y n) μ := by
    intro n
    induction n with
    | zero => rw [prodProc_zero]; exact integrable_const 1
    | succ n ih => rw [prodProc_succ]; exact (hind n).integrable_mul ih (hint n)
  refine martingale_of_setIntegral_eq_succ hsm hPint fun n s hs => ?_
  have hs' : MeasurableSet s := 𝒢.le n s hs
  have hind' : IndepFun (s.indicator (prodProc Y n)) (Y (n + 1)) μ :=
    indepFun_of_indep ((hsm n).indicator hs) (hindep n)
  rw [prodProc_succ, ← integral_indicator hs', ← integral_indicator hs']
  have : s.indicator (prodProc Y n * Y (n + 1)) = s.indicator (prodProc Y n) * Y (n + 1) := by
    funext ω
    by_cases hω : ω ∈ s <;> simp [hω]
  rw [this, hind'.integral_mul_eq_mul_integral ((hPint n).indicator hs').aestronglyMeasurable
    (hint n).aestronglyMeasurable, hmean n, mul_one]

/-! ### Mixtures of martingales -/

variable {Θ : Type*} [MeasurableSpace Θ]

/-- Joint measurability on `Θ ⊗ 𝒢 n` gives PaperLib's form, on `𝒢 n ⊗ Θ` with the arguments
swapped. -/
lemma measurable_uncurry_swap {M : Θ → ℕ → Ω → ℝ} {n : ℕ}
    (hjoint : StronglyMeasurable[MeasurableSpace.prod ‹_› (𝒢 n)]
      (Function.uncurry fun θ ω => M θ n ω)) :
    Measurable[(𝒢 n).prod ‹_›] (Function.uncurry fun ω θ => M θ n ω) :=
  hjoint.measurable.comp (@measurable_swap Ω Θ (𝒢 n) _)

/-- **Mixture martingale** (the mSPRT statistic `Λ_n^H = ∫ L_n(θ) dH(θ)` is a martingale under
the null). If `M θ` is a nonnegative martingale with `E M θ 0 = 1` for every `θ`, jointly
measurable in `(θ, ω)` with respect to `Θ ⊗ 𝒢 n`, then for every probability measure `H` the
mixture `n ↦ ∫ M θ n dH(θ)` is a martingale with mean `1`. -/
theorem mixture_martingale [IsProbabilityMeasure μ] (H : Measure Θ) [IsProbabilityMeasure H]
    (M : Θ → ℕ → Ω → ℝ) (hM : ∀ θ, Martingale (M θ) 𝒢 μ) (hnn : ∀ θ n ω, 0 ≤ M θ n ω)
    (hjoint : ∀ n, StronglyMeasurable[MeasurableSpace.prod ‹_› (𝒢 n)]
      (Function.uncurry fun θ ω => M θ n ω))
    (hmean : ∀ θ, μ[M θ 0] = 1) :
    Martingale (fun n ω => ∫ θ, M θ n ω ∂H) 𝒢 μ ∧ μ[fun ω => ∫ θ, M θ 0 ω ∂H] = 1 :=
  ⟨martingale_mixtureProcess (M := fun n ω θ => M θ n ω) (h := H)
      (fun n => measurable_uncurry_swap (hjoint n)) (fun n ω θ => hnn θ n ω)
      (ae_of_all _ hM) (ae_of_all _ hmean),
    integral_mixtureProcess_zero_eq_one (ℱ := 𝒢) (M := fun n ω θ => M θ n ω) (h := H)
      (measurable_uncurry_swap (hjoint 0)) (fun ω θ => hnn θ 0 ω)
      (ae_of_all _ fun θ => (hM θ).integrable 0) (ae_of_all _ hmean)⟩

/-- **Size of the mSPRT.** Under the hypotheses of `mixture_martingale`, the test that rejects
the first time the mixture likelihood ratio reaches `1/α` has size at most `α`:
`μ{∃ n, Λ_n ≥ 1/α} ≤ α`. -/
theorem mixture_typeI [IsProbabilityMeasure μ] (H : Measure Θ) [IsProbabilityMeasure H]
    (M : Θ → ℕ → Ω → ℝ) (hM : ∀ θ, Martingale (M θ) 𝒢 μ) (hnn : ∀ θ n ω, 0 ≤ M θ n ω)
    (hjoint : ∀ n, StronglyMeasurable[MeasurableSpace.prod ‹_› (𝒢 n)]
      (Function.uncurry fun θ ω => M θ n ω))
    (hmean : ∀ θ, μ[M θ 0] = 1) {α : ℝ} (hα : 0 < α) :
    μ {ω | ∃ n, 1 / α ≤ ∫ θ, M θ n ω ∂H} ≤ ENNReal.ofReal α := by
  obtain ⟨hmart, h0⟩ := mixture_martingale H M hM hnn hjoint hmean
  have hnn' : 0 ≤ fun n ω => ∫ θ, M θ n ω ∂H := fun n ω => integral_nonneg fun θ => hnn θ n ω
  have := ville_prob hmart.supermartingale hnn' h0.le (c := 1 / α) (by positivity)
  rwa [one_div_one_div] at this

/-- **Weighted mixture of supermartingales.** If `M θ` is a nonnegative supermartingale for every
`θ`, bounded at each time uniformly in `θ` and jointly measurable in `(θ, ω)` with respect to
`Θ ⊗ 𝒢 n`, then for any s-finite `ν` and integrable weight `w ≥ 0` the mixture
`n ↦ ∫ w θ M θ n dν(θ)` is a supermartingale. Proof: normalize `w dν` to a probability measure
and `M` by a bound on `M · 0`, then apply PaperLib's `supermartingale_mixtureProcess`. -/
theorem mixture_supermartingale [IsFiniteMeasure μ] (ν : Measure Θ) [SFinite ν] (w : Θ → ℝ)
    (hwm : Measurable w) (hw : Integrable w ν) (hw0 : ∀ θ, 0 ≤ w θ)
    (M : Θ → ℕ → Ω → ℝ) (hM : ∀ θ, Supermartingale (M θ) 𝒢 μ) (hM0 : ∀ θ n ω, 0 ≤ M θ n ω)
    (hjoint : ∀ n, StronglyMeasurable[MeasurableSpace.prod ‹_› (𝒢 n)]
      (Function.uncurry fun θ ω => M θ n ω))
    (hbdd : ∀ n, ∃ C, ∀ θ ω, |M θ n ω| ≤ C) :
    Supermartingale (fun n ω => ∫ θ, w θ * M θ n ω ∂ν) 𝒢 μ := by
  set c := ∫ θ, w θ ∂ν with hc_def
  rcases (integral_nonneg (μ := ν) (f := w) fun θ => hw0 θ).eq_or_lt with hc | hc
  · -- `w = 0` almost everywhere: the mixture vanishes
    have hw_ae : w =ᵐ[ν] 0 := (integral_eq_zero_iff_of_nonneg hw0 hw).1 hc.symm
    have hzero : (fun n ω => ∫ θ, w θ * M θ n ω ∂ν) = fun _ _ => (0 : ℝ) := by
      funext n ω
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hw_ae] with θ hθ
      simp [hθ]
    rw [hzero]
    exact (martingale_const 𝒢 μ (0 : ℝ)).supermartingale
  have hc0 : c ≠ 0 := hc.ne'
  -- the normalized mixing law and family
  obtain ⟨C, hC⟩ := hbdd 0
  set K : ℝ := max 1 (C * μ.real Set.univ) with hK_def
  have hK : 0 < K := lt_of_lt_of_le one_pos (le_max_left _ _)
  set d : Θ → ℝ≥0 := fun θ => Real.toNNReal (w θ / c) with hd_def
  have hd : ∀ θ, (d θ : ℝ) = w θ / c := fun θ => Real.coe_toNNReal _ (div_nonneg (hw0 θ) hc.le)
  have hdm : Measurable d := (hwm.div_const c).real_toNNReal
  set h : Measure Θ := ν.withDensity fun θ => (d θ : ℝ≥0∞) with hh_def
  have hint_h : ∀ g : Θ → ℝ, ∫ θ, g θ ∂h = ∫ θ, w θ / c * g θ ∂ν := fun g => by
    rw [hh_def, integral_withDensity_eq_integral_smul hdm]
    simp only [NNReal.smul_def, smul_eq_mul, hd]
  have : IsProbabilityMeasure h := by
    constructor
    have hd_int : Integrable (fun θ => (d θ : ℝ)) ν := by
      simp only [hd]; exact hw.div_const c
    rw [hh_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_coe_eq_integral _ hd_int]
    simp only [hd]
    rw [integral_div, ← hc_def, div_self hc.ne', ENNReal.ofReal_one]
  set M' : ℕ → Ω → Θ → ℝ := fun n ω θ => K⁻¹ * M θ n ω with hM'_def
  have hsup := supermartingale_mixtureProcess (ℱ := 𝒢) (P := μ) (h := h) (M := M')
    (fun n => (measurable_uncurry_swap (hjoint n)).const_mul K⁻¹)
    (fun n ω θ => mul_nonneg (inv_nonneg.2 hK.le) (hM0 θ n ω))
    (ae_of_all _ fun θ => by
      show Supermartingale (fun n ω => K⁻¹ * M θ n ω) 𝒢 μ
      convert (hM θ).smul_nonneg (inv_nonneg.2 hK.le) using 1)
    (ae_of_all _ fun θ => by
      have hle : ∫ ω, M θ 0 ω ∂μ ≤ C * μ.real Set.univ := by
        calc ∫ ω, M θ 0 ω ∂μ ≤ ∫ _, C ∂μ :=
              integral_mono ((hM θ).integrable 0) (integrable_const C)
                fun ω => (le_abs_self _).trans (hC θ ω)
          _ = C * μ.real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]
      simp only [hM'_def, integral_const_mul]
      rw [inv_mul_le_iff₀ hK, mul_one]
      exact hle.trans (le_max_right _ _))
  have heq : (fun n ω => ∫ θ, w θ * M θ n ω ∂ν) = (c * K) • mixtureProcess M' h := by
    funext n ω
    simp only [Pi.smul_apply, smul_eq_mul, mixtureProcess_apply, hM'_def, hint_h,
      ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    simp only
    field_simp
  rw [heq]
  exact hsup.smul_nonneg (by positivity)

/-! ### A likelihood ratio has mean one -/

/-- If `X` has density `f₀ > 0` with respect to `ν` and `f₁` is a probability density, then
`E[f₁(X)/f₀(X)] = 1`. -/
theorem lr_mean_one {E : Type*} [MeasurableSpace E] (ν : Measure E) {f₀ f₁ : E → ℝ}
    (hf₀ : Measurable f₀) (hpos : ∀ x, 0 < f₀ x)
    (hf₁ : ∫ x, f₁ x ∂ν = 1) :
    ∫ x, f₁ x / f₀ x ∂(ν.withDensity fun x => ENNReal.ofReal (f₀ x)) = 1 := by
  rw [integral_withDensity_eq_integral_toReal_smul₀ hf₀.ennreal_ofReal.aemeasurable
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rw [← hf₁]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [ENNReal.toReal_ofReal (hpos x).le, smul_eq_mul]
  field_simp [(hpos x).ne']
end Martingale
end Probability
end ExperimentLib


/-! ### Deprecated names from the former `Foundations/` folder -/

namespace ExperimentLib.Foundations.Sequential

@[deprecated (since := "2026-12-13")]
alias prodProc := ExperimentLib.Probability.Martingale.prodProc
@[deprecated (since := "2026-12-13")]
alias prodProc_succ := ExperimentLib.Probability.Martingale.prodProc_succ
@[deprecated (since := "2026-12-13")]
alias prodProc_zero := ExperimentLib.Probability.Martingale.prodProc_zero
@[deprecated (since := "2026-12-13")]
alias prodProc_stronglyMeasurable :=
  ExperimentLib.Probability.Martingale.prodProc_stronglyMeasurable
@[deprecated (since := "2026-12-13")]
alias indepFun_of_indep := ExperimentLib.Probability.Martingale.indepFun_of_indep
@[deprecated (since := "2026-12-13")]
alias prodProc_martingale := ExperimentLib.Probability.Martingale.prodProc_martingale
@[deprecated (since := "2026-12-13")]
alias measurable_uncurry_swap := ExperimentLib.Probability.Martingale.measurable_uncurry_swap
@[deprecated (since := "2026-12-13")]
alias mixture_martingale := ExperimentLib.Probability.Martingale.mixture_martingale
@[deprecated (since := "2026-12-13")]
alias mixture_typeI := ExperimentLib.Probability.Martingale.mixture_typeI
@[deprecated (since := "2026-12-13")]
alias mixture_supermartingale := ExperimentLib.Probability.Martingale.mixture_supermartingale
@[deprecated (since := "2026-12-13")]
alias lr_mean_one := ExperimentLib.Probability.Martingale.lr_mean_one

end ExperimentLib.Foundations.Sequential
