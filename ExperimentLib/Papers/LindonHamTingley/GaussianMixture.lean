/-
Lemma 5.1 of Lindon, Ham, Tingley & Bojinov (arXiv:2210.08589v5) for `k = 1`.

For independent `N(μ, σ²)` observations the process
`E_n = (g/(g+n))^{1/2} exp(½ (n/(g+n)) Q_n)` with `Q_n = n(Ḡ_n - μ)²/σ²` (eq. (20)) is the
normal-mixture likelihood ratio with mixing distribution `N(μ, σ²/g)`
(`gaussMixE_eq_normalMixLR`), so the normal-mixture martingale of Johari, Koomen, Pekelis &
Walsh (`Statistics.Sequential.normalMixLR_martingale`) makes it a nonnegative martingale with
mean one, which is more than the supermartingale property the lemma states (`martingale_gaussMixE`).
-/
module

public import ExperimentLib.Statistics.Sequential.NormalMartingale

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace ExperimentLib
namespace LindonHamTingley

open Statistics.Sequential


/-- **Eq. (20), `k = 1`**: `(g/(g+n))^{1/2} exp(½ (n/(g+n)) Q_n)` with `Q_n = n(s - μ)²/σ²`. -/
noncomputable def gaussMixE (g σ2 μ : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  (g / (g + n)) ^ ((1 : ℝ) / 2) * exp (1 / 2 * (n / (g + n)) * (n * (s - μ) ^ 2 / σ2))

/-- Eq. (20) is the normal-mixture likelihood ratio with mixing variance `σ²/g`. -/
theorem gaussMixE_eq_normalMixLR {g σ2 : ℝ≥0} (hg : g ≠ 0) (hσ : σ2 ≠ 0) (μ : ℝ) (n : ℕ)
    (s : ℝ) : gaussMixE g σ2 μ n s = normalMixLR σ2 (σ2 / g : ℝ≥0) μ n s := by
  have hg' : (0 : ℝ) < g := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hg)
  have hσ' : (0 : ℝ) < σ2 := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hσ)
  unfold gaussMixE normalMixLR
  rw [← sqrt_eq_rpow, NNReal.coe_div]
  congr 2
  · field_simp
  · field_simp

/-- **Lemma 5.1, `k = 1`.** For independent `N(μ, σ²)` observations and any `g > 0`, the process
of eq. (20) is a nonnegative martingale with mean one under the null, hence a nonnegative
supermartingale. -/
theorem martingale_gaussMixE {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {μ : ℝ} {σ2 g : ℝ≥0} (h : IsIIDNormal P X μ σ2) (hσ : σ2 ≠ 0)
    (hg : g ≠ 0) :
    Martingale (fun n ω => gaussMixE g σ2 μ n (sampleMean X n ω)) (dataFiltration X h.meas) P ∧
      (∀ n ω, 0 ≤ gaussMixE g σ2 μ n (sampleMean X n ω)) ∧
      P[fun ω => gaussMixE g σ2 μ 0 (sampleMean X 0 ω)] = 1 := by
  have hτ : σ2 / g ≠ 0 := div_ne_zero hσ hg
  obtain ⟨hm, h0⟩ := normalMixLR_martingale (τ2 := σ2 / g) h hσ hτ
  simp only [gaussMixE_eq_normalMixLR hg hσ]
  exact ⟨hm, fun n ω => normalMixLR_nonneg _ _ _ _ _, h0⟩

end LindonHamTingley
end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.LindonHamTingley

@[deprecated (since := "2026-12-13")] alias lemma_5_1 := martingale_gaussMixE

end ExperimentLib.LindonHamTingley
