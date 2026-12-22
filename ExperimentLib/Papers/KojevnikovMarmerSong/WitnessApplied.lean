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
`n = 1` (two nodes). Proposition 3.1 uses `g = sin`. Theorem 3.2 (`clt_model`) uses the whole array
with `mₙ = 1`: only the shell `s = 0` contributes, and there `c_n(0, 1; k) = 1` (`cn_isoDist`).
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

/-- Corollary A.2 (`a = b = 2`, constant not specified) for the two-node array: `Y₀²` against
`Y₁²`. -/
theorem exists_abs_pcov_quad_le_model :
    ∃ K : ℝ, |pcov (coins 1) (fun ω ↦ rad 1 0 ω * rad 1 0 ω) (fun ω ↦ rad 1 1 ω * rad 1 1 ω)| ≤
      K * max 1 ((fun _ : ℕ ↦ (0 : ℝ)) 2) *
        (min ((fun _ : ℕ ↦ (0 : ℝ)) 2) 1) ^ (1 - 4 / (5 : ℝ)) := by
  obtain ⟨K, hK⟩ := exists_abs_pcov_quad_le (C := 0) (p := 5) 1 (by norm_num) le_rfl
  exact ⟨K, hK (rad_moment 1) (rad_psi 1) (s := 2) (by norm_num) le_rfl (by simp [isoDist])
    (by simp [isoDist]) (by simp [isoDist]) (by simp [isoDist])⟩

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

/-- On nodes pairwise at distance 2, `c_n(0, 1; k) = 1`: the shell at `0` is the node itself. -/
lemma cn_isoDist (n : ℕ) (k : ℝ) : cn (isoDist n) 0 1 k = 1 := by
  have hs : ∀ i, shell (isoDist n) 0 i = {i} := fun i ↦ by
    ext j
    simp only [shell, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h ↦ (isoDist_eq_zero n i j h).symm, fun h ↦ by simp [h, isoDist]⟩
  have ho : ∀ i, outer (isoDist n) 1 0 i i = 1 := fun i ↦ by simp [outer, ball_isoDist]
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hΔ : ∀ q : ℝ, bigDelta (isoDist n) 0 1 q = 1 := fun q ↦ by
    simp [bigDelta, hs, ho, hn]
  have hδ : ∀ q : ℝ, deltaShell (isoDist n) 0 q = 1 := fun q ↦ by
    simp [deltaShell, hs, hn]
  have : Nonempty (Set.Ioi (1 : ℝ)) := ⟨⟨2, by norm_num⟩⟩
  simp only [cn, hΔ, hδ, one_rpow, mul_one, ciInf_const]

/-- With `θ ≡ 0` only the shell `s = 0` contributes to the rate sums of `clt`. -/
lemma sum_cn_isoDist (n : ℕ) (k : ℝ) {a : ℝ} (ha : 0 < a) :
    ∑ s ∈ range (2 + 1), cn (isoDist n) s 1 k * thetaPrime (fun _ ↦ 0) s ^ a = 1 := by
  simp [thetaPrime, cn_isoDist, zero_rpow ha.ne']

/-- Theorem 3.2 (`clt`) for the Rademacher array: `θ ≡ 0`, `C = 0`, `M = 1`, `p = 5`, `mₙ = 1`,
`σₙ = √(n+1)`. The two rate sums are `1/√(n+1)` and `1/(n+1)`. -/
theorem clt_model :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ t : ℝ,
      |(coins n).real {ω | (∑ i, rad n i ω) / sqrt ((n + 1 : ℕ) : ℝ) ≤ t} -
        cdf (gaussianReal 0 1) t| ≤ ε := by
  have hN : ∀ n : ℕ, (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := fun n ↦ Nat.cast_pos.mpr n.succ_pos
  have hNt : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  refine clt (Ω := fun n ↦ Fin (n + 1) → Bool) (P := coins) (ι := fun n ↦ Fin (n + 1))
    (Y := rad) (d := isoDist) (θ := fun _ _ ↦ 0) (C := 0) (p := 5) (M := 1) (Θ := 0)
    (σ := fun n ↦ sqrt ((n + 1 : ℕ) : ℝ)) (m := fun _ ↦ 1)
    rad_moment (by norm_num) rad_psi le_rfl zero_le_one (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)
    (fun n i ↦ rad_mean n i) (fun n ↦ sqrt_pos.mpr (hN n)) rad_var (fun _ ↦ one_pos)
    (fun n i j ↦ by simp only [isoDist, eq_comm]) (D := fun _ ↦ 2) isoDist_le ?_ ?_ ?_ ?_
  · refine (tendsto_const_nhds (x := (1 : ℝ)).div_atTop (tendsto_sqrt_atTop.comp hNt)).congr
      fun n ↦ ?_
    have hs := sqrt_pos.mpr (hN n)
    have h3 : sqrt ((n + 1 : ℕ) : ℝ) ^ 3 = ((n + 1 : ℕ) : ℝ) * sqrt ((n + 1 : ℕ) : ℝ) := by
      rw [pow_succ, sq_sqrt (hN n).le]
    have hne := (hN n).ne'
    rw [sum_cn_isoDist n 1 (by norm_num), Fintype.card_fin, h3, Function.comp_apply]
    field_simp
  · refine (tendsto_const_nhds (x := (1 : ℝ)).div_atTop hNt).congr fun n ↦ ?_
    have h4 : sqrt ((n + 1 : ℕ) : ℝ) ^ 4 = ((n + 1 : ℕ) : ℝ) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_sqrt (hN n).le]
    have hne := (hN n).ne'
    rw [sum_cn_isoDist n 2 (by norm_num), Fintype.card_fin, h4]
    field_simp
  · simp only [zero_rpow_pos (by norm_num : (0 : ℝ) < 1 - 1 / 5), mul_zero, zero_div]
    exact tendsto_const_nhds
  · simp only [zero_rpow_pos (by norm_num : (0 : ℝ) < 1 - 2 / 5), mul_zero, zero_div]
    exact tendsto_const_nhds

end WitnessApplied
end KMS
end ExperimentLib
