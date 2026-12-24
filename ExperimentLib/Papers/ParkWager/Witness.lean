/-
Non-vacuity witness for Park & Wager (arXiv:2603.25032v2), Theorem 1 for HT
(`tendstoInDistribution_htPW_of_var`).

The population: the complete graph `Kₙ`, `π = 1/2`, and the same outcome functions at every unit,
`fᵢ(1, x) = x` and `fᵢ(0, x) = 0`: a treated unit's outcome is the share of its treated neighbors,
a control unit's outcome is `0`. These lie in `ℱ` with `C = 1`. With `ρₙ = 1`, Conditions 1(a), 3(a)
(`C′ = 1`) and 3(b) (`c′ = 1/2`, for `n ≥ 2`) hold. For `n ≥ 2`, `ψᵢ = 1 + (n − 1)/(n − 1) = 2`, so
`π(1 − π)(1/n) ∑ ψᵢ² = 1` and `√n (τ̂_HT − τ̄) → N(0, 1)` (`tendstoInDistribution_htPW_complete`).

The limit matches the paper: `Kₙ` converges to `L ≡ 1`, and for this `f` the paper's `V^HT` is
`π(1 − π) E[(R + Q)²]` with `R = 1`, `Q = 1`, which is `1`. The graph is `Graph.complete` and the
outcome functions are `shareOutcome`
(`Statistics/DesignBased/AnonymousInterference/Examples.lean`).

Two smaller witnesses, for the forms with matrices or bare sequences: `edgeDensity_tendsto` along
the graphs of `gap_sequence`, and `interpret_a` at `ρₙ = 2`, `α = 0`. The witnesses for the
paper's own statements are `isolateFirst_edgeDensity` and `isolateFirst_tendsto` (`Kernel.lean`) and
`interpret_complete` (`DegreeProfile.lean`).
-/
module

public import ExperimentLib.Statistics.DesignBased.AnonymousInterference.HTCLT
public import ExperimentLib.Statistics.DesignBased.AnonymousInterference.Examples
public import ExperimentLib.Papers.ParkWager.Gaps
public import ExperimentLib.Papers.ParkWager.Remarks

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal BigOperators
open Causalean.Experimentation.DesignBased
open ExperimentLib.Statistics.DesignBased.AnonymousInterference

namespace ExperimentLib

namespace ParkWager

namespace Witness

/-- **Witness for Theorem 1 (HT).** On `Kₙ` with `π = 1/2` and `fᵢ(1, x) = x`, `fᵢ(0, x) = 0`,
[`√n (τ̂_HT − τ̄) → N(0, 1)`](goal). -/
theorem tendstoInDistribution_htPW_complete (hπ0 : (0 : ℝ) < 1 / 2) (hπ1 : (1 / 2 : ℝ) < 1) :
    TendstoInDistribution (fun (n : ℕ) z => Real.sqrt (n : ℝ) *
        (htPW (1 / 2) (share (Graph.complete (Fin n))) (shareOutcome n) z
          - adePW (bern (Fin n) (1 / 2) hπ0.le hπ1.le) (share (Graph.complete (Fin n)))
              (shareOutcome n)))
      atTop id (fun n => (bern (Fin n) (1 / 2) hπ0.le hπ1.le).toMeasure) (gaussianReal 0 1) := by
  refine tendstoInDistribution_htPW_of_var (1 / 2) hπ0 hπ1 (fun n => Graph.complete (Fin n))
    shareOutcome shareOutcomeDeriv shareOutcomeDeriv2 1 zero_le_one shareOutcome_classF (fun _ => 1)
    (fun _ => one_pos) ?_ 1 (1 / 2) zero_le_one (by norm_num) ?_ ?_ 1 ?_ HasLaw.id
  · simpa using tendsto_natCast_atTop_atTop
  · refine Eventually.of_forall fun n => ?_
    simp only [Graph.card_N_complete_fin, one_pow, mul_one, one_mul]
    calc ∑ _i : Fin n, (((n - 1 : ℕ) : ℝ)) ^ 4 ≤ ∑ _i : Fin n, (n : ℝ) ^ 4 :=
          Finset.sum_le_sum fun _ _ => pow_le_pow_left₀ (Nat.cast_nonneg _)
            (by exact_mod_cast Nat.sub_le n 1) 4
      _ = (n : ℝ) ^ 5 := by simp [Finset.card_univ]; ring
  · filter_upwards [eventually_ge_atTop 2] with n hn i
    rw [Graph.card_N_complete_fin, Nat.cast_sub (by omega : 1 ≤ n)]
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    push_cast
    linarith
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    simp only [psi_complete_shareOutcome n hn, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, NNReal.coe_one]
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    field_simp
    norm_num

/-- **Witness for the remark after Definition 3.** Along the graphs `Bₙ` of `gap_sequence`
(`Kₙ₊₁` with every edge at unit `0` deleted), which converge to `L ≡ 1` in cut norm at `ρ = 1`,
[the edge densities converge to `1`](goal). -/
theorem edgeDensity_tendsto_gap :
    Tendsto (fun n : ℕ => (1 : ℝ)⁻¹
        * ((∑ i, ∑ j, adj (isolate (Graph.complete (Fin (n + 1))) 0) i j)
        / (Fintype.card (Fin (n + 1)) : ℝ) ^ 2)
      - (∑ _i : Fin (n + 1), ∑ _j : Fin (n + 1), (1 : ℝ)) / (Fintype.card (Fin (n + 1)) : ℝ) ^ 2)
      atTop (𝓝 0) :=
  edgeDensity_tendsto (ι := fun n => Fin (n + 1))
    (fun n => isolate (Graph.complete (Fin (n + 1))) 0) (fun _ _ _ => 1) (fun _ => 1) gap_sequence.1

/-- **Witness for Lemma 10(a).** With `ρₙ = 2` and `α = 0`, `log ρₙ / log n > 0` for `n ≥ 2`, so
[eventually `n⁰ ≤ 2`](goal). -/
theorem interpret_a_const_two :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (0 : ℝ) ≤ (fun _ : ℕ => (2 : ℝ)) n :=
  interpret_a (fun _ => 2) (fun _ => two_pos) 0 <| by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    exact div_pos (Real.log_pos one_lt_two) (Real.log_pos hn1)

end Witness

end ParkWager

end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.ParkWager.Witness

@[deprecated (since := "2026-12-13")] alias witness_thm1 := tendstoInDistribution_htPW_complete

end ExperimentLib.ParkWager.Witness
