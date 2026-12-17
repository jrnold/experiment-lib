/-
Satisfiability witnesses for Deng, Lu & Chen (arXiv:1602.05549v1): each theorem applied to a
concrete model, with every hypothesis discharged.

The model is the two-flip coin of `Examples.lean`: `H₀` two fair flips, `H₁` two independent
`3/4`-coins, observations `Coin.obs`, and the proper rule `Coin.stop` (stop after the first flip
if it is heads). The prior is `ρ = 1/2`. Example 1 uses the prefix observations of the path space
`Fin 2 → Bool` and the hitting time of "the data seen so far are all heads".
-/
module

public import ExperimentLib.Papers.DengLuChen.Examples

@[expose] public section

open scoped BigOperators
open Finset

namespace ExperimentLib
namespace DengLuChen
namespace WitnessApplied

open Coin

/-- Eq. (1) on the coin: with prior `ρ = 1/2`, heads on the first flip gives posterior odds
`3/2` at the stopping time. -/
theorem postOdds_model : postOdds obs μ₀ μ₁ stop (1 / 2) (true, false) = 3 / 2 := by
  rw [postOdds, bfStop_stop]; norm_num

/-- Theorem 1 (and the Important Remark of §4) on the coin, for `f = τ`. -/
theorem calib_model :
    ∑ ω, (stop ω : ℝ) * μ₁ ω = ∑ ω, (stop ω : ℝ) * bfStop obs μ₀ μ₁ stop ω * μ₀ ω :=
  calib μ₀_nonneg ac stop_isStoppingTime (fun ω => (stop ω : ℝ))
    (obsAt_comp (obsAt_tau stop_isStoppingTime) (fun t : ℕ => (t : ℝ)))

/-- Eq. (2) on the coin with prior `ρ = 1/2`. -/
theorem post_atom_model (K : ℝ) :
    ∑ ω ∈ univ.filter (fun ω => postOdds obs μ₀ μ₁ stop (1 / 2) ω = K), 1 / 2 * μ₁ ω
      = K * ∑ ω ∈ univ.filter (fun ω => postOdds obs μ₀ μ₁ stop (1 / 2) ω = K),
          (1 - 1 / 2) * μ₀ ω :=
  post_atom (by norm_num) μ₀_nonneg ac stop_isStoppingTime K

/-- §3.2, the false discovery rate bound, on the coin with prior `ρ = 1/2`. -/
theorem fdr_bound_model (K : ℝ) :
    (1 + K) * ∑ ω ∈ univ.filter (fun ω => K ≤ postOdds obs μ₀ μ₁ stop (1 / 2) ω),
        (1 - 1 / 2) * μ₀ ω
      ≤ ∑ ω ∈ univ.filter (fun ω => K ≤ postOdds obs μ₀ μ₁ stop (1 / 2) ω),
          (1 / 2 * μ₁ ω + (1 - 1 / 2) * μ₀ ω) :=
  fdr_bound (by norm_num) μ₀_nonneg ac stop_isStoppingTime K

/-- Eq. (5) on the coin. -/
theorem calib_atom_model (K : ℝ) :
    ∑ ω ∈ univ.filter (fun ω => bfStop obs μ₀ μ₁ stop ω = K), μ₁ ω
      = K * ∑ ω ∈ univ.filter (fun ω => bfStop obs μ₀ μ₁ stop ω = K), μ₀ ω :=
  calib_atom μ₀_nonneg ac stop_isStoppingTime K

/-- Eq. (6) on the coin. -/
theorem calib_fixed_model (t : ℕ) (K : ℝ) :
    ∑ ω ∈ univ.filter (fun ω => bf obs μ₀ μ₁ t ω = K), μ₁ ω
      = K * ∑ ω ∈ univ.filter (fun ω => bf obs μ₀ μ₁ t ω = K), μ₀ ω :=
  calib_fixed μ₀_nonneg ac t K

/-- Eqs. (7) and (8) on the coin. -/
theorem calib_time_model (t : ℕ) (K : ℝ) :
    ∑ ω ∈ univ.filter (fun ω => stop ω = t ∧ bfStop obs μ₀ μ₁ stop ω = K), μ₁ ω
      = K * ∑ ω ∈ univ.filter (fun ω => stop ω = t ∧ bfStop obs μ₀ μ₁ stop ω = K), μ₀ ω :=
  calib_time μ₀_nonneg ac stop_isStoppingTime t K

/-- Example 1 on the path space `Fin 2 → Bool` with prefix observations: the capped hitting time
of "the data seen so far are all heads" is a stopping time. -/
theorem hitTime_isStoppingTime_model :
    IsStoppingTime (fun t (ω : Fin 2 → Bool) => prefixObs t ω)
      (hitTime (fun t ω => prefixObs t ω = prefixObs t (fun _ => true)) 2) :=
  hitTime_isStoppingTime (obs := fun t (ω : Fin 2 → Bool) => prefixObs t ω)
    (fun _ _ _ _ hst h => prefixObs_mono hst h)
    (fun t ω => prefixObs t ω = prefixObs t (fun _ => true)) (fun _ _ _ h => by rw [h]) 2

end WitnessApplied
end DengLuChen
end ExperimentLib
