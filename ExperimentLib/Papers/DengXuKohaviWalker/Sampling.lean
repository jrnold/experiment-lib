/-
Deng, Xu, Kohavi & Walker (2013), §3.2.2: the common-`θ` counterexample.

The CUPED estimators under independent sampling (`yCV`, `deltaCV` and their moments, eqs.
(3)–(7)) are the shared ones in `Statistics/DesignBased/IIDSampling.lean` and
`Statistics/Regression/ControlVariateSampling.lean`; `Paper.lean` points at them.

- `common_theta_counterexample`: with `Y₀ = X`, `Y₁ = 2X`, both arms have `ρ² = 1`, so the
  §3.2.2 claim gives `var(Δcv) = 0`, yet `var(Δcv) ≥ 1/2` for every common `θ`.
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

/-- **§3.2.2 claim fails when treatment changes `var Y`.** Take `Y₀ = X = ±1` and `Y₁ = 2X`,
one user per arm. Both arms have `ρ² = cor(Y, X)² = 1`, so `var(Δcv) = var(Δ)(1 − ρ²)` would
be `0`, but `var Δ = 5` and every common `θ` leaves `var Δcv = (2 − θ)² + (1 − θ)² ≥ 1/2`.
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

end DengXuKohaviWalker
end ExperimentLib
