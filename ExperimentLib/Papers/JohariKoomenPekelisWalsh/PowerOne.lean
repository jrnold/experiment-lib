/-
The normal-mixture mSPRT is a test of power one (Johari, Pekelis & Walsh, arXiv:1512.04922v3,
§5.2, the display after eqs. (8)–(9), cited from Robbins & Siegmund 1974).

For independent `N(θ, σ²)` observations with `θ ≠ θ₀`, the statistic `normalMixLR σ² τ² θ₀ n S_n`
reaches every threshold `1/α` almost surely: `P_θ(T(α) < ∞) = 1`. The proof is the strong law of
large numbers (`ProbabilityTheory.strong_law_ae_real`) and a deterministic lower bound.

* `exists_nat_normalMixLR_ge`: if `|s − θ₀| ≥ d > 0`, then `normalMixLR σ² τ² θ₀ n s ≥ 1/α` for
  all `n` past an explicit `N` (the statistic grows at least like `√n`).
* `IsIIDNormal.tendsto_sampleMean` (in `Statistics/Sequential/NormalMartingale.lean`): the
  sample mean converges to `θ` almost surely.
* `normalMixLR_power_one`, `normalMixLR_power_one_measure`: power one for the normal case. The
  paper's claim is for any exponential family and mixing distribution; only the normal mixture
  is formalized.
-/
module

public import ExperimentLib.Papers.JohariKoomenPekelisWalsh.NormalMSPRT
public import Mathlib.Probability.StrongLaw

@[expose] public section

open MeasureTheory Finset Filter ProbabilityTheory Real Topology
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory

namespace ExperimentLib
namespace JohariKoomenPekelisWalsh

open Statistics.Sequential

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Deterministic growth of the statistic.** If the sample mean stays at distance at least
`d > 0` from the null value, `normalMixLR σ² τ² θ₀ n s ≥ 1/α` for all large `n`. -/
theorem exists_nat_normalMixLR_ge {σ2 τ2 α : ℝ} (hσ : 0 < σ2) (hτ : 0 < τ2) (hα : 0 < α)
    (θ₀ : ℝ) {d : ℝ} (hd : 0 < d) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ s : ℝ, d ≤ |s - θ₀| → 1 / α ≤ normalMixLR σ2 τ2 θ₀ n s := by
  set B : ℝ := τ2 ^ 2 * (d ^ 2) ^ 2 / (4 * σ2 * (σ2 + τ2) ^ 3) with hB
  have hBpos : 0 < B := by positivity
  refine ⟨⌈(1 / α) ^ 2 / B⌉₊ + 1, fun n hn s hs => ?_⟩
  have hn1 : 1 ≤ n := le_trans (Nat.le_add_left 1 _) hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hnpos : (0 : ℝ) < n := by linarith
  have hD : 0 < σ2 + n * τ2 := by positivity
  have hDle : σ2 + n * τ2 ≤ n * (σ2 + τ2) := by nlinarith
  have hδ : d ^ 2 ≤ (s - θ₀) ^ 2 := by
    rw [← sq_abs (s - θ₀)]
    exact pow_le_pow_left₀ hd.le hs 2
  -- `n` is large
  have hnB : (1 / α) ^ 2 ≤ B * n := by
    have h1 : (1 / α) ^ 2 / B ≤ n :=
      (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hn)
    rw [div_le_iff₀ hBpos] at h1
    linarith
  -- lower bound on `r · E²`
  set E : ℝ := n ^ 2 * τ2 * (s - θ₀) ^ 2 / (2 * σ2 * (σ2 + n * τ2)) with hE
  have hE0 : 0 ≤ E := by positivity
  have hrE : B * n ≤ σ2 / (σ2 + n * τ2) * E ^ 2 := by
    have e1 : σ2 / (σ2 + n * τ2) * E ^ 2 =
        (n : ℝ) ^ 4 * τ2 ^ 2 * ((s - θ₀) ^ 2) ^ 2 / (4 * σ2 * (σ2 + n * τ2) ^ 3) := by
      rw [hE]
      field_simp
      ring
    have e2 : B * n =
        (n : ℝ) ^ 4 * τ2 ^ 2 * (d ^ 2) ^ 2 / (4 * σ2 * (n * (σ2 + τ2)) ^ 3) := by
      rw [hB]
      field_simp
    rw [e1, e2]
    gcongr
  -- `E ≤ exp E`, so `(1/α)² ≤ (√r · exp E)²`
  have hexp : E ≤ exp E := by linarith [add_one_le_exp E]
  have hsr : 0 ≤ √(σ2 / (σ2 + n * τ2)) := sqrt_nonneg _
  have hsq : (1 / α) ^ 2 ≤ (√(σ2 / (σ2 + n * τ2)) * exp E) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    calc (1 / α) ^ 2 ≤ B * n := hnB
      _ ≤ σ2 / (σ2 + n * τ2) * E ^ 2 := hrE
      _ ≤ σ2 / (σ2 + n * τ2) * exp E ^ 2 := by
          gcongr
  exact (sq_le_sq₀ (by positivity) (mul_nonneg hsr (exp_pos _).le)).1 hsq

/-- **The normal mSPRT is a test of power one.** For independent `N(θ, σ²)` observations with
`θ ≠ θ₀`, almost surely the statistic reaches `1/α`: `P_θ(T(α) < ∞) = 1`. -/
theorem normalMixLR_power_one {X : ℕ → Ω → ℝ} {θ θ₀ : ℝ} {σ2 τ2 : ℝ≥0}
    (h : IsIIDNormal μ X θ σ2) (hσ : σ2 ≠ 0) (hτ : τ2 ≠ 0) (hθ : θ ≠ θ₀) {α : ℝ} (hα : 0 < α) :
    ∀ᵐ ω ∂μ, ∃ n, 1 / α ≤ normalMixLR σ2 τ2 θ₀ n (sampleMean X n ω) := by
  have hd : 0 < |θ - θ₀| / 2 := by
    have : 0 < |θ - θ₀| := abs_pos.2 (sub_ne_zero.2 hθ)
    linarith
  obtain ⟨N, hN⟩ := exists_nat_normalMixLR_ge (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hσ))
    (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hτ)) hα θ₀ hd
  filter_upwards [h.tendsto_sampleMean] with ω hω
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hω (|θ - θ₀| / 2) hd
  refine ⟨max N N₁, hN _ (le_max_left _ _) _ ?_⟩
  have hclose : |sampleMean X (max N N₁) ω - θ| < |θ - θ₀| / 2 := by
    have := hN₁ (max N N₁) (le_max_right _ _)
    rwa [Real.dist_eq] at this
  have htri : |θ - θ₀| ≤ |sampleMean X (max N N₁) ω - θ| + |sampleMean X (max N N₁) ω - θ₀| := by
    have h1 : θ - θ₀ = -(sampleMean X (max N N₁) ω - θ) + (sampleMean X (max N N₁) ω - θ₀) := by
      ring
    rw [h1]
    exact (abs_add_le _ _).trans (by rw [abs_neg])
  linarith

/-- Power one as a probability: `P_θ(∃ n, Λ_n ≥ 1/α) = 1` for `θ ≠ θ₀`. -/
theorem normalMixLR_power_one_measure [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {θ θ₀ : ℝ}
    {σ2 τ2 : ℝ≥0} (h : IsIIDNormal μ X θ σ2) (hσ : σ2 ≠ 0) (hτ : τ2 ≠ 0) (hθ : θ ≠ θ₀) {α : ℝ}
    (hα : 0 < α) :
    μ {ω | ∃ n, 1 / α ≤ normalMixLR σ2 τ2 θ₀ n (sampleMean X n ω)} = 1 := by
  have hpow := normalMixLR_power_one (τ2 := τ2) h hσ hτ hθ hα
  rw [measure_congr (eventuallyEqSet_univ.2 hpow), measure_univ]

end JohariKoomenPekelisWalsh
end ExperimentLib
