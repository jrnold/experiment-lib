/-
Park & Wager (arXiv:2603.25032v2): claims made in passing, without proof.

* After Definition 3: cut-norm convergence gives `‖Aₙ‖₁/ρₙ → ‖L‖₁`. `edgeDensity_tendsto` is the
  form with matrices `Lₙ` on the grid; `graphTendsto_edgeDensity` (`Kernel.lean`) is the paper's
  claim, for a limit kernel on `[0, 1]²`.
* After Condition 3: in the dense case `ρₙ = 1`, Condition 3(a) holds automatically
  (`sum_deg_pow_four_le`: `∑ᵢ degᵢ⁴ ≤ n⁵`).
* Lemma 10(a) (`interpret`): if `log ρₙ / log n > α` eventually, then `ρₙ ≥ n^α` eventually
  (`interpret_a`). `interpret_of_conditions` (`DegreeProfile.lean`) derives such an `α > −1` from
  Condition 1(b) and proves the whole lemma.
-/
module

public import ExperimentLib.Papers.ParkWager.CutNorm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

open scoped BigOperators Topology
open Finset Filter

namespace ExperimentLib

namespace ParkWager

variable {U : Type*} [Fintype U] [DecidableEq U]

omit [DecidableEq U] in
/-- The [normalized total mass](goal) `(1/n²) ∑ᵢⱼ Mᵢⱼ` of [a matrix](hyp:M) is at most its cut
norm in absolute value. -/
theorem abs_mass_le_cutNorm (M : U → U → ℝ) :
    |(∑ i, ∑ j, M i j) / (Fintype.card U : ℝ) ^ 2| ≤ cutNorm M := by
  rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Fintype.card U : ℝ) ^ 2)]
  exact le_cutNorm M univ univ

/-- **Edge densities converge.** Along [graphs `Aₙ`](hyp:A) with [step kernels `Lₙ`](hyp:L), if
[`‖ρₙ⁻¹Aₙ − Lₙ‖_□ → 0`](hyp:hA) then [`ρₙ⁻¹ ‖Aₙ‖₁ − ‖Lₙ‖₁ → 0`](goal), where `‖M‖₁` is
`(1/n²) ∑ᵢⱼ Mᵢⱼ` (the matrices are non-negative when `Lₙ ≥ 0`). -/
theorem edgeDensity_tendsto {ι : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
    (A : ∀ n, Graph (ι n)) (L : ∀ n, ι n → ι n → ℝ) (ρ : ℕ → ℝ)
    (hA : Tendsto (fun n => cutNorm (fun i j => (ρ n)⁻¹ * adj (A n) i j - L n i j)) atTop (𝓝 0)) :
    Tendsto (fun n => (ρ n)⁻¹ * ((∑ i, ∑ j, adj (A n) i j) / (Fintype.card (ι n) : ℝ) ^ 2)
      - (∑ i, ∑ j, L n i j) / (Fintype.card (ι n) : ℝ) ^ 2) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero (fun n => abs_nonneg _) (fun n => le_of_eq_of_le (congrArg abs ?_)
    (abs_mass_le_cutNorm _)) hA
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- **Dense case, Condition 3(a).** For [any graph on `n` units](hyp:G),
[`∑ᵢ degᵢ⁴ ≤ 1 · n⁵ · 1⁴`](goal), so Condition 3(a) holds with `ρₙ = 1` and `C′ = 1`. -/
theorem sum_deg_pow_four_le (G : Graph U) :
    ∑ i, ((G.N i).card : ℝ) ^ 4 ≤ 1 * (Fintype.card U : ℝ) ^ 5 * 1 ^ 4 := by
  calc ∑ i, ((G.N i).card : ℝ) ^ 4 ≤ ∑ _i : U, (Fintype.card U : ℝ) ^ 4 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (Nat.cast_nonneg _)
          (by exact_mod_cast Finset.card_le_univ _) 4
    _ = 1 * (Fintype.card U : ℝ) ^ 5 * 1 ^ 4 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

/-- **Lemma 10(a) (`interpret`).** For [scale factors `ρₙ > 0`](hyp:hρ), if [eventually
`log ρₙ / log n > α`](hyp:h) then [eventually `ρₙ ≥ n^α`](goal). -/
theorem interpret_a (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n) (α : ℝ)
    (h : ∀ᶠ n : ℕ in atTop, α < Real.log (ρ n) / Real.log n) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ α ≤ ρ n := by
  filter_upwards [h, eventually_ge_atTop 2] with n hn h2
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hlog : 0 < Real.log n := Real.log_pos hn1
  have hlt : α * Real.log n < Real.log (ρ n) := (lt_div_iff₀ hlog).mp hn
  rw [Real.rpow_def_of_pos (by linarith), mul_comm]
  calc Real.exp (α * Real.log n) ≤ Real.exp (Real.log (ρ n)) := Real.exp_le_exp.mpr hlt.le
    _ = ρ n := Real.exp_log (hρ n)

end ParkWager

end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.ParkWager

@[deprecated (since := "2026-12-13")] alias dense_cond3a := sum_deg_pow_four_le

end ExperimentLib.ParkWager
