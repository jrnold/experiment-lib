/-
M13d (continued): Step 1 of Theorem 3 on the square grid.

`expHat_clt` assumes the remainder is negligible, `Var(kₙ ∑ Rᵢ) → 0` with `kₙ = √Mₙ/n`.
On Leung's grid design this follows from `var_sum_remZ_le` and the packing counts:

  `Var(kₙ ∑ Rᵢ) ≤ (Mₙ/n) · (2 (W₄ ψ(rₙ/2))² (6rₙ/ρ₀ + 1)² + 6 W₄² Ψ₀ · c_ann · Sψ)`
  (`var_sum_remZ_grid_le`),

and with `rₙ² ≤ c n/Mₙ` the right-hand side is `≲ ψ(rₙ/2)² + Mₙ/n → 0` whenever the clusters
grow (`rₙ → ∞`) and `Mₙ = o(n)` (`step1_grid_tendsto`) — exactly Leung's conditions.
-/
module

public import ExperimentLib.Papers.Leung2022.LeungCLT
public import ExperimentLib.Papers.Leung2022.LeungGrid
@[expose] public section

open scoped BigOperators
open Finset Filter Topology
open Causalean.Experimentation.DesignBased

namespace ExperimentLib.Leung

variable {U : Type*} [Fintype U] [DecidableEq U]

omit [DecidableEq U] in
/-- **Step 1 on the grid, explicit.** Under the hypotheses of `expHat_bias_var_le`, for any
`k`, `Var(k ∑ᵢ Rᵢ) ≤ k² n (2(W₄ψ(r/2))² (6r/ρ₀+1)² + 6W₄²Ψ₀ · 4(1/ρ₀+1)(2/ρ₀+1) Sψ)`. -/
theorem var_sum_remZ_grid_le {ρ₀ : ℝ} (hρ : 0 < ρ₀) (r : ℝ) (hr : 0 < r) (pos : U → ℝ × ℝ)
    (hsep : ∀ i j, i ≠ j → ρ₀ ≤ dist (pos i) (pos j))
    (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (μ : U → (U → Bool) → ℝ)
    (ψ : ℝ → ℝ) (Ψ₀ : ℝ) (hψ0 : ∀ s, 0 ≤ ψ s) (hψmax : ∀ s, ψ s ≤ Ψ₀) (hanti : Antitone ψ)
    (hψ : ∀ i (s : ℝ) (d d' : U → Bool), (∀ j ∈ ballU pos i s, d j = d' j) →
      |μ i d - μ i d'| ≤ ψ s)
    (Sψ : ℝ) (hS : ∀ N : ℕ, ∑ s ∈ Finset.range N, ((s : ℝ) + 1) * ψ (s / 6) ≤ Sψ) (k : ℝ) :
    let W := 1 / p ^ 4 + 1 / (1 - p) ^ 4
    (design (C := cells r pos) p hp0.le hp1.le).Var
        (fun z => k * ∑ i, remZ p hp0 hp1 (gridClus r pos) (gridΓ r pos) μ i z)
      ≤ k ^ 2 * (Fintype.card U : ℝ) * (2 * (W * ψ (r / 2)) ^ 2 * (2 * (3 * r) / ρ₀ + 1) ^ 2
          + 6 * W ^ 2 * Ψ₀ * (4 * (1 / ρ₀ + 1) * (2 / ρ₀ + 1) * Sψ)) := by
  intro W
  have hΨ : 0 ≤ Ψ₀ := (hψ0 0).trans (hψmax 0)
  have hW0 : 0 ≤ W := by
    have : (0 : ℝ) < p ^ 4 := pow_pos hp0 _
    have : (0 : ℝ) < (1 - p) ^ 4 := pow_pos (by linarith) _
    positivity
  have hK : 0 ≤ 6 * W ^ 2 * Ψ₀ := by positivity
  have hv := var_sum_remZ_le p hp0 hp1 (gridClus r pos) pos (r / 2) (2 * r) (gridΓ r pos)
    (fun i => le_rfl) (fun i j hj => Finset.mem_image_of_mem _ hj) (card_gridΓ_le r hr pos)
    (gridClus_diam r hr pos) μ ψ Ψ₀ hψ0 hψmax hψ
  have hv' : (design (C := cells r pos) p hp0.le hp1.le).Var
      (fun z => k * ∑ i, remZ p hp0 hp1 (gridClus r pos) (gridΓ r pos) μ i z)
      = k ^ 2 * (design (C := cells r pos) p hp0.le hp1.le).Var
          (fun z => ∑ i, remZ p hp0 hp1 (gridClus r pos) (gridΓ r pos) μ i z) :=
    FiniteDesign.Var_const_mul _ _ _
  rw [hv', mul_assoc]
  refine mul_le_mul_of_nonneg_left (hv.trans ?_) (sq_nonneg k)
  have hrow : ∀ i, (∑ j, (if dist (pos i) (pos j) < 2 * (r / 2) + 2 * r
      then 2 * (W * ψ (r / 2)) ^ 2
      else 6 * W ^ 2 * Ψ₀ * ψ ((dist (pos i) (pos j) - 2 * r) / 2)))
      ≤ 2 * (W * ψ (r / 2)) ^ 2 * (2 * (3 * r) / ρ₀ + 1) ^ 2
        + 6 * W ^ 2 * Ψ₀ * (4 * (1 / ρ₀ + 1) * (2 / ρ₀ + 1) * Sψ) := by
    intro i
    rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    have h0 : 0 ≤ 2 * (W * ψ (r / 2)) ^ 2 := by positivity
    refine add_le_add ?_ ?_
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (card_near_le hρ r hr pos hsep i) h0
    · exact mul_le_mul_of_nonneg_left (far_sum_le hρ r pos hsep ψ hψ0 hanti Sψ hS i) hK
  calc ∑ i, ∑ j, _ ≤ ∑ _i : U, (2 * (W * ψ (r / 2)) ^ 2 * (2 * (3 * r) / ρ₀ + 1) ^ 2
        + 6 * W ^ 2 * Ψ₀ * (4 * (1 / ρ₀ + 1) * (2 / ρ₀ + 1) * Sψ)) :=
        Finset.sum_le_sum fun i _ => hrow i
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **Step 1 → 0.** With `k = √M/n`, `r² ≤ c n/M`, and `0 < M ≤ n`, the step-1 bound is at
most `2W₄² (72c/ρ₀² + 2) ψ(r/2)² + (M/n) · 6W₄²Ψ₀ c_ann Sψ`: it vanishes when
`ψ(rₙ/2) → 0` (growing clusters) and `Mₙ/n → 0`. -/
theorem var_sum_remZ_bound_le {ρ₀ r n M c W ψr Ψ₀ Sψ : ℝ} (hρ : 0 < ρ₀) (hM : 0 < M) (hMn : M ≤ n)
    (hr2 : r ^ 2 ≤ c * n / M) :
    (Real.sqrt M / n) ^ 2 * n * (2 * (W * ψr) ^ 2 * (2 * (3 * r) / ρ₀ + 1) ^ 2
        + 6 * W ^ 2 * Ψ₀ * (4 * (1 / ρ₀ + 1) * (2 / ρ₀ + 1) * Sψ))
      ≤ 2 * W ^ 2 * (72 * c / ρ₀ ^ 2 + 2) * ψr ^ 2
        + M / n * (6 * W ^ 2 * Ψ₀ * (4 * (1 / ρ₀ + 1) * (2 / ρ₀ + 1) * Sψ)) := by
  have hn : 0 < n := lt_of_lt_of_le hM hMn
  have hk : (Real.sqrt M / n) ^ 2 * n = M / n := by
    rw [div_pow, Real.sq_sqrt hM.le]; field_simp
  rw [hk, mul_add]
  refine add_le_add ?_ le_rfl
  have hsq : (2 * (3 * r) / ρ₀ + 1) ^ 2 ≤ 72 * r ^ 2 / ρ₀ ^ 2 + 2 := by
    have := sq_nonneg (6 * r / ρ₀ - 1)
    have e : (2 * (3 * r) / ρ₀ + 1) ^ 2 = (6 * r / ρ₀) ^ 2 + 2 * (6 * r / ρ₀) + 1 := by ring
    have e2 : 72 * r ^ 2 / ρ₀ ^ 2 = 2 * (6 * r / ρ₀) ^ 2 := by field_simp; ring
    nlinarith
  have hr2m : r ^ 2 * M ≤ c * n := (le_div_iff₀ hM).mp hr2
  have hMn' : M / n ≤ 1 := (div_le_one hn).mpr hMn
  have key : M / n * (72 * r ^ 2 / ρ₀ ^ 2 + 2) ≤ 72 * c / ρ₀ ^ 2 + 2 := by
    have h1 : M / n * (72 * r ^ 2 / ρ₀ ^ 2) ≤ 72 * c / ρ₀ ^ 2 := by
      rw [show M / n * (72 * r ^ 2 / ρ₀ ^ 2) = 72 * (r ^ 2 * M) / (n * ρ₀ ^ 2) by
        field_simp]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hr2m (sq_nonneg ρ₀)]
    nlinarith
  have hA : 0 ≤ 2 * (W * ψr) ^ 2 := by positivity
  calc M / n * (2 * (W * ψr) ^ 2 * (2 * (3 * r) / ρ₀ + 1) ^ 2)
      ≤ M / n * (2 * (W * ψr) ^ 2 * (72 * r ^ 2 / ρ₀ ^ 2 + 2)) := by gcongr
    _ = 2 * (W * ψr) ^ 2 * (M / n * (72 * r ^ 2 / ρ₀ ^ 2 + 2)) := by ring
    _ ≤ 2 * (W * ψr) ^ 2 * (72 * c / ρ₀ ^ 2 + 2) := mul_le_mul_of_nonneg_left key hA
    _ = _ := by ring

end ExperimentLib.Leung

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.Leung

@[deprecated (since := "2026-12-13")] alias step1_grid_le := var_sum_remZ_grid_le
@[deprecated (since := "2026-12-13")] alias step1_bound_le := var_sum_remZ_bound_le

end ExperimentLib.Leung
