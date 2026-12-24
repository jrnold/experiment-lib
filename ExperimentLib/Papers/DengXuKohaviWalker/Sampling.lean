/-
Deng, Xu, Kohavi & Walker (2013), §3.2.2: two counterexamples to `var(Δcv) = var(Δ)(1 − ρ²)`.

The CUPED estimators under independent sampling (`yCV`, `deltaCV` and their moments, eqs.
(3)–(7)) are the shared ones in `Statistics/DesignBased/IIDSampling.lean` and
`Statistics/Regression/ControlVariateSampling.lean`; `Paper.lean` points at them.

- `common_theta_counterexample`: with `Y₀ = X`, `Y₁ = 2X`, both arms have `ρ² = 1`, so the
  §3.2.2 claim with a per-arm `ρ` gives `var(Δcv) = 0`, yet `var(Δcv) ≥ 1/2` for every common
  `θ`. The arms have equal sizes, and with `ρ` from the pooled arms the claim is exact here.
- `pooled_theta_counterexample`: with `Y₀ = X`, `Y₁ = 5X`, nine treated users and one control, the
  claim fails for the per-arm and the pooled `ρ` at every common `θ`, and the pooled `θ` gives
  `var(Δcv) > var(Δ)`.
-/
module

public import ExperimentLib.Statistics.DesignBased.Designs
public import ExperimentLib.Statistics.Regression.ControlVariateSampling
public import ExperimentLib.Papers.DengXuKohaviWalker.ControlVariate

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased
open ExperimentLib.Statistics.DesignBased ExperimentLib.Statistics.Regression

namespace ExperimentLib
namespace DengXuKohaviWalker

/-! ### Counterexample: equal per-user correlation is not enough -/

/-- A fair coin on `Bool`. -/
noncomputable abbrev coin : FiniteDesign Bool :=
  ExperimentLib.Statistics.DesignBased.fairCoin

/-- `X = ±1` on the coin. -/
def xpm (b : Bool) : ℝ := if b then 1 else -1

lemma coin_Var_xpm : coin.Var xpm = 1 := by
  unfold FiniteDesign.Var FiniteDesign.E coin xpm
  simp only [coinDesign]
  norm_num [Fintype.sum_bool]

lemma coin_Var_mul (c : ℝ) : coin.Var (fun b => c * xpm b) = c ^ 2 := by
  rw [coin.Var_const_mul, coin_Var_xpm, mul_one]

lemma coin_Cov_mul (c : ℝ) : coin.Cov (fun b => c * xpm b) xpm = c := by
  rw [coin.Cov_const_mul_left, coin.Cov_self, coin_Var_xpm, mul_one]

/-- **§3.2.2 with a per-arm `ρ` can fail when treatment changes `var Y`.** Take `Y₀ = X = ±1` and
`Y₁ = 2X`, one user per arm. Each arm has `ρ² = cor(Y, X)² = 1`, so `var(Δcv) = var(Δ)(1 − ρ²)`
would be `0`, but `var Δ = 5` and every common `θ` leaves `var Δcv = (2 − θ)² + (1 − θ)² ≥ 1/2`.
The per-arm optima are `θ = 2` and `θ = 1`. -/
theorem common_theta_counterexample :
    corr coin (fun b => 2 * xpm b) xpm ^ 2 = 1 ∧ corr coin xpm xpm ^ 2 = 1 ∧
      thetaStar coin (fun b => 2 * xpm b) xpm = 2 ∧ thetaStar coin xpm xpm = 1 ∧
      (expDesign coin 1 1).Var (deltaCV (fun b => 2 * xpm b) xpm xpm xpm 0) = 5 ∧
      ∀ θ, (expDesign coin 1 1).Var (deltaCV (fun b => 2 * xpm b) xpm xpm xpm θ) =
          (2 - θ) ^ 2 + (1 - θ) ^ 2 ∧
        1 / 2 ≤ (expDesign coin 1 1).Var (deltaCV (fun b => 2 * xpm b) xpm xpm xpm θ) := by
  have hvar : ∀ θ, (expDesign coin 1 1).Var (deltaCV (fun b => 2 * xpm b) xpm xpm xpm θ) =
      (2 - θ) ^ 2 + (1 - θ) ^ 2 := by
    intro θ
    rw [Var_deltaCV]
    have h1 : coin.Var (fun u => 2 * xpm u - θ * xpm u) = (2 - θ) ^ 2 := by
      rw [← coin_Var_mul]; exact coin.Var_congr fun u => by ring
    have h2 : coin.Var (fun u => xpm u - θ * xpm u) = (1 - θ) ^ 2 := by
      rw [← coin_Var_mul]; exact coin.Var_congr fun u => by ring
    rw [h1, h2]; norm_num
  have hxx : coin.Cov xpm xpm = 1 := by rw [coin.Cov_self, coin_Var_xpm]
  refine ⟨?_, ?_, ?_, ?_, ?_, fun θ => ⟨hvar θ, ?_⟩⟩
  · rw [corr_sq, coin_Cov_mul, coin_Var_mul, coin_Var_xpm]; norm_num
  · rw [corr_sq, hxx, coin_Var_xpm]; norm_num
  · rw [thetaStar, coin_Cov_mul, coin_Var_xpm]; norm_num
  · rw [thetaStar, hxx, coin_Var_xpm]; norm_num
  · rw [hvar]; norm_num
  · rw [hvar]; nlinarith [sq_nonneg (2 * θ - 3)]

/-! ### Counterexample: unbalanced arms and the pooled population -/

/-- The pooled population of nine treated users and one control: the arm (`true` for treatment)
has probability `9/10` or `1/10`, and the coin is independent of it. -/
noncomputable def pooledCoin : FiniteDesign (Bool × Bool) where
  p z := (if z.1 then 9 / 10 else 1 / 10) * (1 / 2)
  p_nonneg z := by split_ifs <;> norm_num
  p_sum := by rw [Fintype.sum_prod_type]; norm_num [Fintype.sum_bool]

/-- The observed outcome in the pooled population: `5X` in treatment and `X` in control. -/
def pooledY (z : Bool × Bool) : ℝ := if z.1 then 5 * xpm z.2 else xpm z.2

/-- The covariate in the pooled population. -/
def pooledX (z : Bool × Bool) : ℝ := xpm z.2

lemma pooledCoin_moments : pooledCoin.Var pooledY = 113 / 5 ∧ pooledCoin.Var pooledX = 1 ∧
    pooledCoin.Cov pooledY pooledX = 23 / 5 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [FiniteDesign.Var, FiniteDesign.Cov, FiniteDesign.E, pooledCoin, pooledY, pooledX,
      xpm, Fintype.sum_prod_type, Fintype.sum_bool]
    norm_num

/-- **§3.2.2 fails with unbalanced arms, for the per-arm and the pooled `ρ`.** Take `X = ±1`,
`Y₀ = X`, `Y₁ = 5X`, `nt = 9`, and `nc = 1`. The pooled population of the two arms has
`θ = cov(Y, X)/var X = 23/5` and `ρ² = 529/565`; within each arm `ρ² = 1`. With the pooled `θ`,
`var Δcv = 584/45` exceeds `var Δ = 34/9`. Every common `θ` leaves `var Δcv ≥ 8/5`, which is above
`var Δ (1 − ρ²)` for both values of `ρ²` (`136/565` and `0`). -/
theorem pooled_theta_counterexample :
    let V := fun θ => (expDesign coin 9 1).Var (deltaCV (fun b => 5 * xpm b) xpm xpm xpm θ)
    (thetaStar pooledCoin pooledY pooledX = 23 / 5 ∧
        corr pooledCoin pooledY pooledX ^ 2 = 529 / 565) ∧
      (corr coin (fun b => 5 * xpm b) xpm ^ 2 = 1 ∧ corr coin xpm xpm ^ 2 = 1) ∧
      V 0 = 34 / 9 ∧ V (thetaStar pooledCoin pooledY pooledX) = 584 / 45 ∧
      V 0 < V (thetaStar pooledCoin pooledY pooledX) ∧
      ∀ θ, 8 / 5 ≤ V θ ∧ V 0 * (1 - corr pooledCoin pooledY pooledX ^ 2) < V θ ∧
        V 0 * (1 - corr coin xpm xpm ^ 2) < V θ := by
  intro V
  have hV : ∀ θ, V θ = (5 - θ) ^ 2 / 9 + (1 - θ) ^ 2 := by
    intro θ
    simp only [V]
    rw [Var_deltaCV]
    have h1 : coin.Var (fun u => 5 * xpm u - θ * xpm u) = (5 - θ) ^ 2 := by
      rw [← coin_Var_mul]; exact coin.Var_congr fun u => by ring
    have h2 : coin.Var (fun u => xpm u - θ * xpm u) = (1 - θ) ^ 2 := by
      rw [← coin_Var_mul]; exact coin.Var_congr fun u => by ring
    rw [h1, h2]; norm_num
  obtain ⟨hvY, hvX, hc⟩ := pooledCoin_moments
  have hθ : thetaStar pooledCoin pooledY pooledX = 23 / 5 := by
    rw [thetaStar, hc, hvX]; norm_num
  have hρ : corr pooledCoin pooledY pooledX ^ 2 = 529 / 565 := by
    rw [corr_sq, hc, hvX, hvY]; norm_num
  have hxx : coin.Cov xpm xpm = 1 := by rw [coin.Cov_self, coin_Var_xpm]
  have hρ1 : corr coin (fun b => 5 * xpm b) xpm ^ 2 = 1 := by
    rw [corr_sq, coin_Cov_mul, coin_Var_mul, coin_Var_xpm]; norm_num
  have hρ0 : corr coin xpm xpm ^ 2 = 1 := by
    rw [corr_sq, hxx, coin_Var_xpm]; norm_num
  have hmin : ∀ θ, 8 / 5 ≤ V θ := by
    intro θ; rw [hV]; nlinarith [sq_nonneg (5 * θ - 7)]
  refine ⟨⟨hθ, hρ⟩, ⟨hρ1, hρ0⟩, ?_, ?_, ?_, fun θ => ⟨hmin θ, ?_, ?_⟩⟩
  · rw [hV]; norm_num
  · rw [hθ, hV]; norm_num
  · rw [hθ, hV, hV]; norm_num
  · rw [hρ, hV 0]; linarith [hmin θ]
  · rw [hρ0, hV 0]; linarith [hmin θ]

end DengXuKohaviWalker
end ExperimentLib
