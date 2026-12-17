/-
Kojevnikov, Marmer & Song (2021), arXiv:1903.01059v6: satisfiability witnesses that apply each
theorem to a concrete model, with every hypothesis discharged.
-/
module

public import ExperimentLib.Papers.KojevnikovMarmerSong.Witness

/-!
# Witnesses that apply the theorems

The model is the i.i.d. Rademacher array of `Witness.lean`: `n + 1` fair `±1` signs
(`Witness.coins n`, `Witness.rad n`) on nodes pairwise at distance 2 (`Witness.isoDist n`), which
is ψ-dependent with `θ ≡ 0` and `C = 0`, has `E|Yᵢ|⁵ ≤ 1`, mean zero, and `Var(∑ Yᵢ) = n + 1`.
The asymptotic results (Theorem 3.1, Proposition 3.1) use the whole array; the finite ones use
`n = 1` (two nodes). Proposition 3.1 uses `g = sin`.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Real Finset Filter Topology
open scoped ENNReal

namespace ExperimentLib
namespace KMS
namespace WitnessApplied

open Witness

/-- The Rademacher array is ψ-dependent with `θ ≡ 0` and `C = 0` (Assumption 2.1(a)). -/
theorem rad_psi (n : ℕ) : IsPsiDependent (coins n) (rad n) (isoDist n) (fun _ ↦ 0) 0 :=
  isPsiDependent_of_iIndepFun (rad_indep n) (rad_meas n) (fun i ↦ by simp [isoDist]) 0

lemma isoDist_eq_zero (n : ℕ) (i j : Fin (n + 1)) (h : isoDist n i j = 0) : i = j := by
  unfold isoDist at h; split_ifs at h with hij
  · exact hij

lemma isoDist_le (n : ℕ) (i j : Fin (n + 1)) : isoDist n i j ≤ 2 := by
  unfold isoDist; split_ifs <;> omega

lemma card_tendsto : Tendsto (fun n ↦ (Fintype.card (Fin (n + 1)) : ℝ)) atTop atTop := by
  simp only [Fintype.card_fin]
  exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)

lemma shell_tendsto :
    Tendsto (fun n ↦ (∑ s ∈ Icc 1 2, deltaShell (isoDist n) s 1 * (fun _ : ℕ ↦ (0 : ℝ)) s) /
      Fintype.card (Fin (n + 1))) atTop (𝓝 0) := by
  simp

/-- Lemma 2.1: halving the Rademacher signs keeps ψ-dependence with the same coefficients. -/
theorem isPsiDependent_smul_model :
    IsPsiDependent (coins 1) (fun i ω ↦ (fun _ ↦ (1 / 2 : ℝ)) i * rad 1 i ω) (isoDist 1)
      (fun _ ↦ 0) 0 :=
  isPsiDependent_smul (rad_psi 1) (fun _ ↦ 1 / 2) (fun _ ↦ by norm_num [abs_of_pos])

/-- Theorem 3.1 for the Rademacher array. -/
theorem lln_model :
    Tendsto (fun n ↦ ∫ ω, |(∑ i, (rad n i ω - ∫ ω', rad n i ω' ∂coins n)) /
      Fintype.card (Fin (n + 1))| ∂coins n) atTop (𝓝 0) :=
  lln (θ := fun _ _ ↦ 0) (D := fun _ ↦ 2) rad_moment (by norm_num) rad_psi isoDist_eq_zero
    isoDist_le card_tendsto shell_tendsto

/-- Proposition 3.1 for the Rademacher array and `g = sin`. -/
theorem lln_lipschitz_model :
    Tendsto (fun n ↦ variance (fun ω ↦ (Fintype.card (Fin (n + 1)) : ℝ)⁻¹ *
      ∑ i, sin (rad n i ω)) (coins n)) atTop (𝓝 0) :=
  lln_lipschitz (θ := fun _ _ ↦ 0) (D := fun _ ↦ 2) rad_meas rad_psi isoDist_eq_zero isoDist_le
    continuous_sin.measurable (B := 1) (L := 1) abs_sin_le_one
    (fun x y ↦ by rw [one_mul]; exact abs_sin_sub_sin_le x y) card_tendsto shell_tendsto

/-- Corollary A.1 for the two-node array, nodes `0` and `1` at distance `2`. -/
theorem abs_pcov_pair_le_model :
    |pcov (coins 1) (rad 1 0) (rad 1 1)| ≤
      (4 * 0 * max 1 ((fun _ : ℕ ↦ (0 : ℝ)) 2) + (3 * 1 + 1 * (1 + 1))) *
        (min ((fun _ : ℕ ↦ (0 : ℝ)) 2) 1) ^ (1 - 2 / (5 : ℝ)) :=
  abs_pcov_pair_le (rad_moment 1) (by norm_num) (rad_psi 1) le_rfl (s := 2) (by norm_num) le_rfl
    (by simp [isoDist])

/-- Corollary A.2 (`a = 2, b = 1`) for the two-node array: `|Y₀| Y₀` against `Y₁`. -/
theorem abs_pcov_triple_le_model :
    |pcov (coins 1) (fun ω ↦ |rad 1 0 ω| * rad 1 0 ω) (rad 1 1)| ≤
      (12 * 0 * max 1 ((fun _ : ℕ ↦ (0 : ℝ)) 2) + (4 * 1 + 2 * 1 * (1 + 1))) *
        (min ((fun _ : ℕ ↦ (0 : ℝ)) 2) 1) ^ (1 - 3 / (5 : ℝ)) :=
  abs_pcov_triple_le (rad_moment 1) (by norm_num) (rad_psi 1) le_rfl (s := 2) (by norm_num)
    le_rfl (by simp [isoDist]) (by simp [isoDist])

/-- Lemma A.2 for the two-node array, with `σ = √2` and `m = 1`. -/
theorem wasserstein_le_model :
    TauCeti.wassersteinEDist 1 ((coins 1).map (fun ω ↦ (∑ i, rad 1 i ω) / sqrt ((1 + 1 : ℕ) : ℝ)))
        (gaussianReal 0 1) ≤
      ENNReal.ofReal (keyBound 0 1 5 (fun _ ↦ 0) (isoDist 1) 1 (sqrt ((1 + 1 : ℕ) : ℝ))) :=
  wasserstein_le (rad_moment 1) (by norm_num) (rad_psi 1) le_rfl (fun _ ↦ le_rfl) (rad_mean 1)
    (sqrt_pos.mpr (by norm_num)) (rad_var 1) one_pos

/-- Lemma A.3 for the two-node array, with `σ = √2` and `m = 1`. -/
theorem kolmogorov_le_model (t : ℝ) :
    |(coins 1).real {ω | (∑ i, rad 1 i ω) / sqrt ((1 + 1 : ℕ) : ℝ) ≤ t} -
        cdf (gaussianReal 0 1) t| ≤
      2 * sqrt (keyBound 0 1 5 (fun _ ↦ 0) (isoDist 1) 1 (sqrt ((1 + 1 : ℕ) : ℝ))) :=
  kolmogorov_le (rad_moment 1) (by norm_num) (rad_psi 1) le_rfl (fun _ ↦ le_rfl) (rad_mean 1)
    (sqrt_pos.mpr (by norm_num)) (rad_var 1) one_pos t

end WitnessApplied
end KMS
end ExperimentLib
