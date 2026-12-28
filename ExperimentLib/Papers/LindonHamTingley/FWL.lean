/-
Frisch–Waugh–Lovell residuals, Proposition 4.7 and Corollary 4.4 of Lindon, Ham, Tingley &
Bojinov (arXiv:2210.08589v5), for scalar blocks.

Residuals are characterized without projections: `r` is the residual of `z` on a subspace `K`
when `z - r ∈ K` and `r ⊥ K` (`IsResidual`); it is unique (`IsResidual.unique`).

* `fwl_residual`, `fwl_norm_sq`: the residual of `z₁` on `K ⊔ span{z₂}` is
  `r₁ - (⟪r₁, r₂⟫/‖r₂‖²) r₂`, with squared norm `‖r₁‖² - ⟪r₁, r₂⟫²/‖r₂‖²`, where `rᵢ` is the
  residual of `zᵢ` on `K`.
* `gram_inv_zero_zero_eq_inv_norm_sq` (**Proposition 4.7**, `d₁ = d₂ = 1`):
  `((Z̃'Z̃)⁻¹)₁₁ = (Z̃₁*'Z̃₁*)⁻¹`.
* Corollary 4.4 (`k = 1`, `d = 2`): the printed reparameterization keeps `Z̃† = Z̃E'`, the
  residual on `C(X)` alone. `printed_not_residual` shows this is not the residual on
  `C(X†) = C([X, ZN])` unless `E M N = 0`; `printedQuad_counterexample` shows that the printed
  statistic differs from the classical `F` numerator (`PrintedContrast.lean` refutes the
  test-martingale claim itself). `sq_mul_correctedGram_eq_classicalQuad` proves the repair:
  with the true residual `(I - P_{X†}) Z E'` (squared norm `correctedGram`) and `δ̂† = Eδ̂/(EE')`,
  the statistic is the classical `F` numerator `(Eδ̂)²/(E M⁻¹ E')`.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section

open scoped InnerProductSpace

namespace ExperimentLib
namespace LindonHamTingley

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- `r` is the residual of `z` on the subspace `K`: `z - r ∈ K` and `r ⊥ K`. -/
def IsResidual (K : Submodule ℝ V) (z r : V) : Prop :=
  z - r ∈ K ∧ ∀ x ∈ K, ⟪r, x⟫_ℝ = 0

/-- Residuals are unique. -/
theorem IsResidual.unique {K : Submodule ℝ V} {z r r' : V} (h : IsResidual K z r)
    (h' : IsResidual K z r') : r = r' := by
  have hmem : r - r' ∈ K := by
    have : r - r' = (z - r') - (z - r) := by abel
    rw [this]
    exact K.sub_mem h'.1 h.1
  have hzero : ⟪r - r', r - r'⟫_ℝ = 0 := by
    rw [inner_sub_left, h.2 _ hmem, h'.2 _ hmem, sub_zero]
  exact sub_eq_zero.1 (inner_self_eq_zero.1 hzero)

/-- Residuals are linear. -/
theorem IsResidual.linComb {K : Submodule ℝ V} {z₁ z₂ r₁ r₂ : V} (h₁ : IsResidual K z₁ r₁)
    (h₂ : IsResidual K z₂ r₂) (a b : ℝ) : IsResidual K (a • z₁ + b • z₂) (a • r₁ + b • r₂) := by
  refine ⟨?_, fun x hx => ?_⟩
  · have : a • z₁ + b • z₂ - (a • r₁ + b • r₂) = a • (z₁ - r₁) + b • (z₂ - r₂) := by
      simp only [smul_sub]; abel
    rw [this]
    exact K.add_mem (K.smul_mem a h₁.1) (K.smul_mem b h₂.1)
  · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, h₁.2 x hx, h₂.2 x hx]
    ring

/-- **Frisch–Waugh–Lovell.** The residual of `z₁` on `K ⊔ span{z₂}` is
`r₁ - (⟪r₁, r₂⟫/‖r₂‖²) r₂`. -/
theorem fwl_residual {K : Submodule ℝ V} {z₁ z₂ r₁ r₂ : V} (h₁ : IsResidual K z₁ r₁)
    (h₂ : IsResidual K z₂ r₂) (hr₂ : r₂ ≠ 0) :
    IsResidual (K ⊔ Submodule.span ℝ {z₂}) z₁ (r₁ - (⟪r₁, r₂⟫_ℝ / ‖r₂‖ ^ 2) • r₂) := by
  set c := ⟪r₁, r₂⟫_ℝ / ‖r₂‖ ^ 2 with hc
  have hn : ‖r₂‖ ^ 2 ≠ 0 := by
    have := norm_pos_iff.2 hr₂
    positivity
  constructor
  · have : z₁ - (r₁ - c • r₂) = ((z₁ - r₁) - c • (z₂ - r₂)) + c • z₂ := by
      simp only [smul_sub]; abel
    rw [this]
    exact Submodule.add_mem_sup (K.sub_mem h₁.1 (K.smul_mem c h₂.1))
      (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self z₂))
  · intro x hx
    obtain ⟨k, hk, y, hy, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hy
    have hz : ⟪r₁ - c • r₂, z₂⟫_ℝ = 0 := by
      have hsplit : z₂ = r₂ + (z₂ - r₂) := by abel
      rw [hsplit, inner_add_right, inner_sub_left, inner_sub_left, real_inner_smul_left,
        real_inner_smul_left, h₁.2 _ h₂.1, h₂.2 _ h₂.1, real_inner_self_eq_norm_sq, hc]
      field_simp
      ring
    rw [inner_add_right, real_inner_smul_right, hz, inner_sub_left, real_inner_smul_left,
      h₁.2 k hk, h₂.2 k hk]
    ring

/-- The squared norm of the Frisch–Waugh–Lovell residual. -/
theorem fwl_norm_sq (r₁ r₂ : V) (hr₂ : r₂ ≠ 0) :
    ‖r₁ - (⟪r₁, r₂⟫_ℝ / ‖r₂‖ ^ 2) • r₂‖ ^ 2 = ‖r₁‖ ^ 2 - ⟪r₁, r₂⟫_ℝ ^ 2 / ‖r₂‖ ^ 2 := by
  have hn : ‖r₂‖ ^ 2 ≠ 0 := by
    have := norm_pos_iff.2 hr₂
    positivity
  rw [norm_sub_sq_real, norm_smul, real_inner_smul_right, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp
  ring

/-- **Proposition 4.7** (`d₁ = d₂ = 1`). With `rᵢ = (I - P_X) zᵢ` and `w = (I - P_{[X, z₂]}) z₁`,
the `(1,1)` entry of the inverse of the Gram matrix of `(r₁, r₂)` is `1/‖w‖²`. -/
theorem gram_inv_zero_zero_eq_inv_norm_sq {K : Submodule ℝ V} {z₁ z₂ r₁ r₂ w : V}
    (h₁ : IsResidual K z₁ r₁)
    (h₂ : IsResidual K z₂ r₂) (hw : IsResidual (K ⊔ Submodule.span ℝ {z₂}) z₁ w)
    (hr₂ : r₂ ≠ 0) (hdet : ‖r₁‖ ^ 2 * ‖r₂‖ ^ 2 - ⟪r₁, r₂⟫_ℝ ^ 2 ≠ 0) :
    (!![‖r₁‖ ^ 2, ⟪r₁, r₂⟫_ℝ; ⟪r₁, r₂⟫_ℝ, ‖r₂‖ ^ 2])⁻¹ 0 0 = (‖w‖ ^ 2)⁻¹ := by
  have hwe := hw.unique (fwl_residual h₁ h₂ hr₂)
  have hn : ‖r₂‖ ^ 2 ≠ 0 := by
    have := norm_pos_iff.2 hr₂
    positivity
  rw [hwe, fwl_norm_sq r₁ r₂ hr₂, Matrix.inv_def, Matrix.det_fin_two_of]
  simp only [Matrix.adjugate_fin_two_of, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.empty_val', Matrix.cons_val_fin_one, smul_eq_mul]
  rw [Ring.inverse_eq_inv']
  field_simp

/-! ### Corollary 4.4 for one contrast of two coefficients -/

/-- `e'Mx` for the symmetric `2 × 2` matrix `M = [[a, b], [b, c]]`. -/
def bil (a b c : ℝ) (e x : ℝ × ℝ) : ℝ :=
  e.1 * (a * x.1 + b * x.2) + e.2 * (b * x.1 + c * x.2)

/-- `e'M⁻¹e` for `M = [[a, b], [b, c]]`. -/
noncomputable def invQuad (a b c : ℝ) (e : ℝ × ℝ) : ℝ :=
  (c * e.1 ^ 2 - 2 * b * e.1 * e.2 + a * e.2 ^ 2) / (a * c - b ^ 2)

/-- The classical `F` numerator `(Eδ̂)'(E M⁻¹ E')⁻¹(Eδ̂)` for one contrast. -/
noncomputable def classicalQuad (a b c : ℝ) (e δ : ℝ × ℝ) : ℝ :=
  (e.1 * δ.1 + e.2 * δ.2) ^ 2 / invQuad a b c e

/-- The printed estimator `δ̂† = (EME')⁻¹EMδ̂` of Corollary 4.4. -/
noncomputable def printedEst (a b c : ℝ) (e δ : ℝ × ℝ) : ℝ := bil a b c e δ / bil a b c e e

/-- The printed statistic `δ̂†'(Z̃†'Z̃†)δ̂†` with `Z̃† = Z̃E'`. -/
noncomputable def printedQuad (a b c : ℝ) (e δ : ℝ × ℝ) : ℝ :=
  printedEst a b c e δ ^ 2 * bil a b c e e

/-- The null-space direction `N = (-e₂, e₁)` of the contrast `e`. -/
def nullDir (e : ℝ × ℝ) : ℝ × ℝ := (-e.2, e.1)

/-- The squared norm of the correct design column `(I - P_{[X, ZN]}) Z E'`. -/
noncomputable def correctedGram (a b c : ℝ) (e : ℝ × ℝ) : ℝ :=
  bil a b c e e - bil a b c e (nullDir e) ^ 2 / bil a b c (nullDir e) (nullDir e)

/-- **The printed design is not the residual.** If `rₑ = (I - P_X) Z E'` and
`r_N = (I - P_X) Z N` have `⟪rₑ, r_N⟫ = E M N ≠ 0`, then `rₑ` is not the residual of `ZE'` on
`C([X, ZN])`, contrary to the step `(I - P_{X†}) Z E' = (I - P_X) Z E'` in the proof. -/
theorem printed_not_residual {K : Submodule ℝ V} {ze zn re rn : V} (hn : IsResidual K zn rn)
    (hne : ⟪re, rn⟫_ℝ ≠ 0) : ¬ IsResidual (K ⊔ Submodule.span ℝ {zn}) ze re := by
  intro h
  have hzn : zn ∈ K ⊔ Submodule.span ℝ {zn} :=
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self zn)
  have hk : zn - rn ∈ K ⊔ Submodule.span ℝ {zn} := Submodule.mem_sup_left hn.1
  have h1 := h.2 _ hzn
  have h2 := h.2 _ hk
  rw [inner_sub_right, h1, zero_sub, neg_eq_zero] at h2
  exact hne h2

/-- **Corollary 4.4: the printed statistic is not the `F` numerator.** With
`Z̃'Z̃ = [[2, 1], [1, 1]]`, the contrast `E = (1, 0)`, and `δ̂ = (0, 1)`, the printed statistic is
`1/2` but the classical `F` numerator is `0`. The last conjunct evaluates the printed linear map
`δ̂ ↦ δ̂†` at `(0, 1)`: `δ̂†` is linear in `δ̂`, so by hand its mean at the null value
`δ = (0, 1)` is `1/2`. -/
theorem printedQuad_counterexample :
    printedQuad 2 1 1 (1, 0) (0, 1) = 1 / 2 ∧ classicalQuad 2 1 1 (1, 0) (0, 1) = 0 ∧
      bil 2 1 1 (1, 0) (nullDir (1, 0)) ≠ 0 ∧ printedEst 2 1 1 (1, 0) (0, 1) = 1 / 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [printedQuad, printedEst, classicalQuad, invQuad, bil, nullDir]

/-- **Corollary 4.4, corrected** (`k = 1`, `d = 2`). For positive definite
`M = [[a, b], [b, c]]` and a contrast `e ≠ 0`, the corrected design column has squared norm
`correctedGram`, and with `δ̂† = Eδ̂/(EE')` the statistic `δ̂†² · correctedGram` is the classical
`F` numerator `(Eδ̂)²/(E M⁻¹ E')`. -/
theorem sq_mul_correctedGram_eq_classicalQuad {a b c : ℝ} (ha : 0 < a) (hdet : 0 < a * c - b ^ 2)
    {e : ℝ × ℝ}
    (he : e ≠ 0) (δ : ℝ × ℝ) :
    ((e.1 * δ.1 + e.2 * δ.2) / (e.1 ^ 2 + e.2 ^ 2)) ^ 2 * correctedGram a b c e =
      classicalQuad a b c e δ := by
  obtain ⟨e1, e2⟩ := e
  obtain ⟨d1, d2⟩ := δ
  have he' : e1 ≠ 0 ∨ e2 ≠ 0 := by
    by_contra h
    simp only [not_or, not_not] at h
    exact he (by rw [h.1, h.2]; rfl)
  have hS : 0 < e1 ^ 2 + e2 ^ 2 := by
    rcases he' with h | h
    · have : 0 < e1 ^ 2 := by positivity
      positivity
    · have : 0 < e2 ^ 2 := by positivity
      positivity
  have hpd : ∀ x y : ℝ, x ≠ 0 ∨ y ≠ 0 → 0 < a * x ^ 2 + 2 * b * x * y + c * y ^ 2 := by
    intro x y hxy
    have key : a * (a * x ^ 2 + 2 * b * x * y + c * y ^ 2) =
        (a * x + b * y) ^ 2 + (a * c - b ^ 2) * y ^ 2 := by ring
    by_contra hQ
    have hQ := not_lt.1 hQ
    rcases eq_or_ne y 0 with hy | hy
    · have hx : x ≠ 0 := hxy.resolve_right (not_not.2 hy)
      subst hy
      have : 0 < x ^ 2 := by positivity
      nlinarith
    · have : 0 < y ^ 2 := by positivity
      nlinarith [sq_nonneg (a * x + b * y), mul_pos hdet this]
  have hD : 0 < c * e1 ^ 2 - 2 * b * e1 * e2 + a * e2 ^ 2 := by
    have := hpd e2 (-e1) (he'.symm.imp id neg_ne_zero.2)
    nlinarith
  simp only [correctedGram, classicalQuad, invQuad, bil, nullDir]
  have hnn : -e2 * (a * -e2 + b * e1) + e1 * (b * -e2 + c * e1) =
      c * e1 ^ 2 - 2 * b * e1 * e2 + a * e2 ^ 2 := by ring
  rw [hnn]
  have hpoly : (e1 * (a * e1 + b * e2) + e2 * (b * e1 + c * e2)) *
      (c * e1 ^ 2 - 2 * b * e1 * e2 + a * e2 ^ 2) -
        (e1 * (a * -e2 + b * e1) + e2 * (b * -e2 + c * e1)) ^ 2 =
      (a * c - b ^ 2) * (e1 ^ 2 + e2 ^ 2) ^ 2 := by ring
  generalize e1 * (a * e1 + b * e2) + e2 * (b * e1 + c * e2) = Q at hpoly ⊢
  generalize e1 * (a * -e2 + b * e1) + e2 * (b * -e2 + c * e1) = B at hpoly ⊢
  generalize c * e1 ^ 2 - 2 * b * e1 * e2 + a * e2 ^ 2 = D at hpoly hD ⊢
  generalize e1 ^ 2 + e2 ^ 2 = S at hpoly hS ⊢
  generalize a * c - b ^ 2 = dt at hpoly hdet ⊢
  generalize e1 * d1 + e2 * d2 = t
  have hQ : Q = (dt * S ^ 2 + B ^ 2) / D := by
    rw [eq_div_iff hD.ne']
    linarith
  subst hQ
  field_simp
  ring

/-- The corrected design column of `sq_mul_correctedGram_eq_classicalQuad` is the
Frisch–Waugh–Lovell residual of `ZE'` on `C([X, ZN])`: its squared norm is `correctedGram` of the
Gram matrix of `(r₁, r₂)`. -/
theorem correctedGram_eq_residual {K : Submodule ℝ V} {z₁ z₂ r₁ r₂ w : V}
    (h₁ : IsResidual K z₁ r₁) (h₂ : IsResidual K z₂ r₂) (e : ℝ × ℝ)
    (hn : -e.2 • r₁ + e.1 • r₂ ≠ 0)
    (hw : IsResidual (K ⊔ Submodule.span ℝ {-e.2 • z₁ + e.1 • z₂}) (e.1 • z₁ + e.2 • z₂) w) :
    ‖w‖ ^ 2 = correctedGram (‖r₁‖ ^ 2) ⟪r₁, r₂⟫_ℝ (‖r₂‖ ^ 2) e := by
  have he := h₁.linComb h₂ e.1 e.2
  have hN := h₁.linComb h₂ (-e.2) e.1
  rw [hw.unique (fwl_residual he hN hn), fwl_norm_sq _ _ hn]
  have hq : ∀ x y u v : ℝ, ⟪x • r₁ + y • r₂, u • r₁ + v • r₂⟫_ℝ =
      bil (‖r₁‖ ^ 2) ⟪r₁, r₂⟫_ℝ (‖r₂‖ ^ 2) (x, y) (u, v) := by
    intro x y u v
    simp only [bil, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_comm r₁ r₂]
    ring
  have hnorm : ∀ x y : ℝ, ‖x • r₁ + y • r₂‖ ^ 2 =
      bil (‖r₁‖ ^ 2) ⟪r₁, r₂⟫_ℝ (‖r₂‖ ^ 2) (x, y) (x, y) := by
    intro x y
    rw [← real_inner_self_eq_norm_sq, hq]
  rw [hnorm, hnorm, hq]
  rfl

end LindonHamTingley
end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.LindonHamTingley

@[deprecated (since := "2026-12-13")] alias prop_4_7 := gram_inv_zero_zero_eq_inv_norm_sq
@[deprecated (since := "2026-12-13")]
alias cor_4_4_printed_counterexample := printedQuad_counterexample
@[deprecated (since := "2026-12-13")]
alias cor_4_4_corrected := sq_mul_correctedGram_eq_classicalQuad

end ExperimentLib.LindonHamTingley
