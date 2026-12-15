/-
Lemma B.1 of Lindon, Ham, Tingley & Bojinov (arXiv:2210.08589v5) for one tested coefficient.

With `ry = (I - P_X)Y`, `rz = Z̃ = (I - P_X)Z`, `δ̂ = ⟪ry, rz⟫/‖rz‖²` (Frisch–Waugh–Lovell) and
any `k = Xβ` in `C(X)`, `norm_sub_sub_smul_sq_eq` splits the residual sum of squares of the linear
model as `‖Y - Xβ - δZ‖² = ‖Xβ̃(δ) - Xβ‖² + ‖Z̃‖²(δ̂ - δ)² + ‖(I - P_W)Y‖²`, where
`Xβ̃(δ) = P_X(Y - δZ)`, and `residual_W` identifies `ry - δ̂ rz` as `(I - P_W)Y`.
-/
module

public import ExperimentLib.Papers.LindonHamTingley.FWL

@[expose] public section

open scoped InnerProductSpace

namespace ExperimentLib
namespace LindonHamTingley

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- `ry - δ̂ rz` is the residual of `Y` on `C(W) = C(X) ⊔ span{Z}`. -/
theorem residual_W {K : Submodule ℝ V} {Y Z ry rz : V} (hY : IsResidual K Y ry)
    (hZ : IsResidual K Z rz) (hrz : rz ≠ 0) :
    IsResidual (K ⊔ Submodule.span ℝ {Z}) Y (ry - (⟪ry, rz⟫_ℝ / ‖rz‖ ^ 2) • rz) :=
  fwl_residual hY hZ hrz

/-- **Lemma B.1** (`d = 1`). -/
theorem norm_sub_sub_smul_sq_eq {K : Submodule ℝ V} {Y Z ry rz k : V} (hY : IsResidual K Y ry)
    (hZ : IsResidual K Z rz) (hrz : rz ≠ 0) (hk : k ∈ K) (δ : ℝ) :
    ‖Y - k - δ • Z‖ ^ 2 = ‖(Y - ry) - δ • (Z - rz) - k‖ ^ 2 +
      ‖rz‖ ^ 2 * (⟪ry, rz⟫_ℝ / ‖rz‖ ^ 2 - δ) ^ 2 +
        ‖ry - (⟪ry, rz⟫_ℝ / ‖rz‖ ^ 2) • rz‖ ^ 2 := by
  set δh := ⟪ry, rz⟫_ℝ / ‖rz‖ ^ 2 with hδh
  have hn : ‖rz‖ ^ 2 ≠ 0 := by
    have := norm_pos_iff.2 hrz
    positivity
  have hmem : (Y - ry) - δ • (Z - rz) - k ∈ K := K.sub_mem (K.sub_mem hY.1 (K.smul_mem δ hZ.1)) hk
  have hperp : ⟪(Y - ry) - δ • (Z - rz) - k, ry - δ • rz⟫_ℝ = 0 := by
    rw [real_inner_comm, inner_sub_left, real_inner_smul_left, hY.2 _ hmem, hZ.2 _ hmem]
    ring
  have h1 : Y - k - δ • Z = ((Y - ry) - δ • (Z - rz) - k) + (ry - δ • rz) := by
    simp only [smul_sub]; abel
  have hperp2 : ⟪ry - δh • rz, (δh - δ) • rz⟫_ℝ = 0 := by
    rw [real_inner_smul_right, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      hδh]
    field_simp
    ring
  have h2 : ry - δ • rz = (ry - δh • rz) + (δh - δ) • rz := by
    rw [sub_smul]; abel
  rw [h1, norm_add_sq_real, hperp, h2, norm_add_sq_real, hperp2, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs]
  ring

end LindonHamTingley
end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.LindonHamTingley

@[deprecated (since := "2026-12-13")] alias lemma_B_1 := norm_sub_sub_smul_sq_eq

end ExperimentLib.LindonHamTingley
