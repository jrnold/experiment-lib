/-
M26: the regression on observed exposure (`src/clustersel/regression.py`;
`docs/notes/regression-estimator.md`, "The estimator and its scoring" and "Lean").

**Estimator.** For a unit-level assignment `d`, OLS of the outcome on `xᵢ = (1, Dᵢ, sᵢ, cᵢ)`
(`regX`), with `sᵢ` the treated share of unit `i`'s neighbors (`treatedShare`, `0` without
neighbors) and `cᵢ = 1` if `i` has a neighbor (`hasNbr`). The estimate is `τ̂ = b_D + π b_s`
with `π` the share of units with a neighbor (`nbrShare`, as in M22). For a fixed assignment
`τ̂ = w ⬝ Y` with `w = X (XᵀX)⁻¹ a` and `a = (0, 1, π, 0)` (`regW`, `regHat`,
`regHat_eq_coef`).

**Singular draws.** Mathlib's matrix inverse is `0` on a singular matrix, so `w = 0` and
`τ̂ = 0` on a draw whose `XᵀX` is singular (`RegNonsingular` fails: an empty arm,
`not_regNonsingular_const`, or `s` collinear with `(1, D, c)`). Every theorem either assumes
the draw is nonsingular or conditions on nonsingularity (`regNs`, `regCondE`), so that value
never enters a statement. The Python marks those draws `nan` and drops them. The Python also
drops `c` when it is constant and `s` when no unit has a neighbor; this file's four-column
design is the case in which `c` varies, where the two fits are the same.

**Results.**
* OLS for any design matrix: `transpose_mulVec_olsW` (`Xᵀ w = a`), `olsW_dotProduct_add`
  (a vector in the column space adds exactly its contrast), `olsW_eq_of` (uniqueness),
  `olsW_mul_of_involutive` (a column change `X ↦ X T` with `T² = 1`, `Tᵀ a = −a` negates `w`).
* The weight identities `w ⬝ 1 = 0`, `w ⬝ D = 1`, `w ⬝ s = π`, `w ⬝ c = 0`
  (`regW_sum_one`, `regW_sum_treat`, `regW_sum_share`, `regW_sum_hasNbr`).
* Under `Y = α + τ_d D + φ s` on the analysis graph, `τ̂ = τ_d + φ π + w ⬝ α` on every
  nonsingular draw (`regHat_linearOutcome`), and `τ_d + φ π` is the GATE, so the effect terms
  add no error (`regHat_linearOutcome_sub_baseline`). With unequal spillovers the interaction
  `(φ₁ − φ₀) D s` is not in the column space (`regHat_linearOutcome_unequal`).
* Conditional on a nonsingular draw, for any design, the bias is the baseline term
  `E[w ⬝ α | ns]` (`regBias_linearOutcome`). It is zero when `α ∈ span(1, c)`
  (`regBias_linearOutcome_span`) and, for every `α`, at `p = 1/2` (`regBias_linearOutcome_half`),
  because flipping every cluster negates `w` (`regW_not`) and `regBias` at `p` is minus `regBias`
  at `1 − p` (`regBias_linearOutcome_flip`). It is not zero in general:
  `RegressionExample.regBias_example` has bias `23(1 − 2p)/15` on five units.
* When the truth's graph `H` differs from the analysis graph `G` (`reg:new`):
  `τ̂ = τ_d + φ w ⬝ s_H + w ⬝ α` (`regHat_linearOutcome_other`), and the conditional bias is
  `−φ u + E[w ⬝ α | ns]` with `u = π_H − E[w ⬝ s_H | ns]` (`regUncovered`,
  `regBias_linearOutcome_other`), the `uncovered` of `regression_components`; `u = 0` when
  `H = G` (`regUncovered_self`).
-/
module

public import PaperLib.Statistics.LinearModel.MultipleOLS
public import ExperimentLib.Results.LinearExposure
@[expose] public section

open scoped BigOperators Matrix
open Finset Matrix
open Causalean.Experimentation.DesignBased

namespace ExperimentLib

/-! ### OLS contrasts for any design matrix -/

section OLS

variable {U K : Type*} [Fintype U] [Fintype K] [DecidableEq K]

/-- For [a design matrix](hyp:X) and [a contrast](hyp:a), the [OLS contrast weights](goal)
`w = X (XᵀX)⁻¹ a`, so that `a ⬝ β̂ = w ⬝ Y` (`olsW_dotProduct`). They are `0` when `XᵀX` is
singular. -/
noncomputable def olsW (X : Matrix U K ℝ) (a : K → ℝ) : U → ℝ := X *ᵥ ((Xᵀ * X)⁻¹ *ᵥ a)

/-- For [a design matrix](hyp:X) and [an outcome vector](hyp:Y), the [OLS
coefficients](goal) `β̂ = (XᵀX)⁻¹ Xᵀ Y`: PaperLib's `multipleOlsEstimate`. -/
noncomputable abbrev olsCoef (X : Matrix U K ℝ) (Y : U → ℝ) : K → ℝ :=
  ProbabilityTheory.multipleOlsEstimate X Y

/-- The weights give the contrast of the coefficients: `w ⬝ Y = a ⬝ β̂`, singular or not. -/
theorem olsW_dotProduct (X : Matrix U K ℝ) (a : K → ℝ) (Y : U → ℝ) :
    olsW X a ⬝ᵥ Y = a ⬝ᵥ olsCoef X Y := by
  have hsymm : ((Xᵀ * X)⁻¹)ᵀ = (Xᵀ * X)⁻¹ := by
    rw [transpose_nonsing_inv, transpose_mul, transpose_transpose]
  unfold olsW olsCoef ProbabilityTheory.multipleOlsEstimate ProbabilityTheory.gramMatrix
  calc (X *ᵥ ((Xᵀ * X)⁻¹ *ᵥ a)) ⬝ᵥ Y = ((Xᵀ * X)⁻¹ *ᵥ a) ⬝ᵥ (Xᵀ *ᵥ Y) := by
        rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
    _ = a ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ Y)) := by
        rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hsymm, dotProduct_comm]

/-- **The normal equations.** When `XᵀX` is nonsingular, `Xᵀ w = a`: each column's
`w`-weighted sum is its entry of the contrast. -/
theorem transpose_mulVec_olsW (X : Matrix U K ℝ) (a : K → ℝ) (h : (Xᵀ * X).det ≠ 0) :
    Xᵀ *ᵥ olsW X a = a := by
  unfold olsW
  rw [mulVec_mulVec, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h), one_mulVec]

/-- A vector in the column space is weighted to its contrast: `w ⬝ (X γ) = a ⬝ γ`. -/
theorem olsW_dotProduct_mulVec (X : Matrix U K ℝ) (a : K → ℝ) (h : (Xᵀ * X).det ≠ 0)
    (γ : K → ℝ) : olsW X a ⬝ᵥ (X *ᵥ γ) = a ⬝ᵥ γ := by
  rw [dotProduct_mulVec, ← mulVec_transpose, transpose_mulVec_olsW X a h]

/-- **Column-space effects add no error.** For [a nonsingular design](hyp:h), an outcome
`X γ + α` has contrast estimate `a ⬝ γ + w ⬝ α`: the part in the column space is reproduced
exactly. -/
theorem olsW_dotProduct_add (X : Matrix U K ℝ) (a : K → ℝ) (h : (Xᵀ * X).det ≠ 0)
    (γ : K → ℝ) (α : U → ℝ) : olsW X a ⬝ᵥ (X *ᵥ γ + α) = a ⬝ᵥ γ + olsW X a ⬝ᵥ α := by
  rw [dotProduct_add, olsW_dotProduct_mulVec X a h]

/-- **Uniqueness.** For [a nonsingular design](hyp:h), a vector `X u` in the column space with
`Xᵀ (X u) = a` is the weight vector. -/
theorem olsW_eq_of (X : Matrix U K ℝ) (a : K → ℝ) (h : (Xᵀ * X).det ≠ 0) (u : K → ℝ)
    (hu : Xᵀ *ᵥ (X *ᵥ u) = a) : olsW X a = X *ᵥ u := by
  have hu' : (Xᵀ * X) *ᵥ u = a := by rw [← mulVec_mulVec, hu]
  unfold olsW
  congr 1
  rw [← hu', mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h), one_mulVec]

/-- Full column rank gives a nonsingular `XᵀX`. -/
theorem det_gram_ne_zero (X : Matrix U K ℝ) (h : ∀ v, X *ᵥ v = 0 → v = 0) :
    (Xᵀ * X).det ≠ 0 := by
  intro h0
  obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.mpr h0
  have hXv : (X *ᵥ v) ⬝ᵥ (X *ᵥ v) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hv, zero_dotProduct]
  exact hv0 (h v (dotProduct_self_eq_zero.mp hXv))

/-- A nonzero `v` with `X v = 0` makes `XᵀX` singular. -/
theorem det_gram_eq_zero (X : Matrix U K ℝ) (v : K → ℝ) (hv0 : v ≠ 0) (hv : X *ᵥ v = 0) :
    (Xᵀ * X).det = 0 :=
  exists_mulVec_eq_zero_iff.mp ⟨v, hv0, by rw [← mulVec_mulVec, hv, mulVec_zero]⟩

/-- A column change by [an involution](hyp:hT) keeps `det (XᵀX)`. -/
theorem det_gram_mul_of_involutive (X : Matrix U K ℝ) (T : Matrix K K ℝ) (hT : T * T = 1) :
    ((X * T)ᵀ * (X * T)).det = (Xᵀ * X).det := by
  have hd : T.det * T.det = 1 := by rw [← det_mul, hT, det_one]
  rw [transpose_mul, show Tᵀ * Xᵀ * (X * T) = Tᵀ * (Xᵀ * X) * T by
    simp only [Matrix.mul_assoc], det_mul, det_mul, det_transpose]
  calc T.det * (Xᵀ * X).det * T.det = (T.det * T.det) * (Xᵀ * X).det := by ring
    _ = (Xᵀ * X).det := by rw [hd, one_mul]

/-- **A column change that negates the contrast negates the weights.** If `X' = X T` with
[`T² = 1`](hyp:hT) and [`Tᵀ a = −a`](hyp:ha), then `w(X') = −w(X)`, singular or not. -/
theorem olsW_mul_of_involutive (X : Matrix U K ℝ) (T : Matrix K K ℝ) (hT : T * T = 1)
    (a : K → ℝ) (ha : Tᵀ *ᵥ a = -a) : olsW (X * T) a = -olsW X a := by
  by_cases h : (Xᵀ * X).det = 0
  · have h' : ((X * T)ᵀ * (X * T)).det = 0 := by rw [det_gram_mul_of_involutive X T hT, h]
    have hi : (Xᵀ * X)⁻¹ = 0 :=
      nonsing_inv_apply_not_isUnit _ (by rw [h]; exact not_isUnit_zero)
    have hi' : ((X * T)ᵀ * (X * T))⁻¹ = 0 :=
      nonsing_inv_apply_not_isUnit _ (by rw [h']; exact not_isUnit_zero)
    unfold olsW
    rw [hi, hi']
    simp
  · have h' : ((X * T)ᵀ * (X * T)).det ≠ 0 := by rwa [det_gram_mul_of_involutive X T hT]
    have hX : (X * T) *ᵥ (T *ᵥ -((Xᵀ * X)⁻¹ *ᵥ a)) = -olsW X a := by
      rw [mulVec_mulVec, Matrix.mul_assoc, hT, Matrix.mul_one, mulVec_neg]
      rfl
    rw [olsW_eq_of (X * T) a h' _ (by
      rw [hX, transpose_mul, ← mulVec_mulVec, mulVec_neg, transpose_mulVec_olsW X a h,
        mulVec_neg, ha, neg_neg]), hX]

end OLS

/-! ### The regression on observed exposure -/

section Regression

variable {U C : Type*} [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C]

/-- For [a graph](hyp:G) and [a unit](hyp:i), the [has-a-neighbor indicator](goal)
`cᵢ = |Nᵢ|/max(1, |Nᵢ|)`: `1` if the unit has a neighbor and `0` otherwise
(`hasNbr_eq_ite`). Its mean is `nbrShare G` (`nbrShare_eq`). -/
noncomputable def hasNbr (G : Graph U) (i : U) : ℝ := ((G.N i).card : ℝ) / G.degC i

omit [Fintype U] in
lemma hasNbr_eq_ite (G : Graph U) (i : U) :
    hasNbr G i = if (G.N i).Nonempty then 1 else 0 := by
  unfold hasNbr Graph.degC
  split_ifs with hne
  · have h1 : (1 : ℝ) ≤ (G.N i).card := by exact_mod_cast hne.card_pos
    rw [max_eq_right h1, div_self (by linarith)]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

lemma nbrShare_eq (G : Graph U) : nbrShare G = (1 / (Fintype.card U : ℝ)) * ∑ i, hasNbr G i :=
  rfl

/-- For [a graph](hyp:G) and [a unit-level assignment](hyp:d), the [regression design
matrix](goal) with rows `(1, Dᵢ, sᵢ, cᵢ)`. -/
noncomputable def regX (G : Graph U) (d : U → Bool) : Matrix U (Fin 4) ℝ :=
  Matrix.of fun i => ![1, if d i then 1 else 0, treatedShare G i d, hasNbr G i]

/-- For [a graph](hyp:G), the [contrast](goal) `a = (0, 1, π, 0)`, so `a ⬝ β̂ = b_D + π b_s`. -/
noncomputable def regA (G : Graph U) : Fin 4 → ℝ := ![0, 1, nbrShare G, 0]

/-- For [a graph](hyp:G) and [a unit-level assignment](hyp:d), the [regression
weights](goal) `w = X (XᵀX)⁻¹ a`, with `τ̂ = w ⬝ Y`. -/
noncomputable def regW (G : Graph U) (d : U → Bool) : U → ℝ := olsW (regX G d) (regA G)

/-- For [a graph](hyp:G) and [a unit-level assignment](hyp:d), [the draw is
nonsingular](goal): `XᵀX` is invertible, so the OLS fit is unique. -/
def RegNonsingular (G : Graph U) (d : U → Bool) : Prop := ((regX G d)ᵀ * regX G d).det ≠ 0

/-- For [an analysis graph](hyp:G), [a clustering](hyp:clus), [potential outcomes](hyp:μ) and
[a cluster assignment](hyp:z), the [regression estimate](goal) `τ̂ = w ⬝ Y` of the GATE. It is
`0` on a singular draw. -/
noncomputable def regHat (G : Graph U) (clus : U → C) (μ : U → (U → Bool) → ℝ)
    (z : C → Bool) : ℝ :=
  regW G (lift clus z) ⬝ᵥ fun i => μ i (lift clus z)

omit [Fintype C] [DecidableEq C] in
/-- **The estimate is `b_D + π b_s`**, the definition in `clustersel.regression`. -/
theorem regHat_eq_coef (G : Graph U) (clus : U → C) (μ : U → (U → Bool) → ℝ) (z : C → Bool) :
    regHat G clus μ z
      = olsCoef (regX G (lift clus z)) (fun i => μ i (lift clus z)) 1
        + nbrShare G * olsCoef (regX G (lift clus z)) (fun i => μ i (lift clus z)) 2 := by
  unfold regHat regW
  rw [olsW_dotProduct]
  simp [regA, dotProduct, Fin.sum_univ_four]

section Weights

variable (G : Graph U) (d : U → Bool)

lemma regX_mulVec_transpose_apply (v : U → ℝ) (j : Fin 4) :
    ((regX G d)ᵀ *ᵥ v) j = ∑ i, regX G d i j * v i := by
  simp [mulVec, dotProduct, transpose_apply]

/-- `w ⬝ 1 = 0` on every nonsingular draw. -/
theorem regW_sum_one (h : RegNonsingular G d) : ∑ i, regW G d i = 0 := by
  have := congrFun (transpose_mulVec_olsW (regX G d) (regA G) h) 0
  rw [regX_mulVec_transpose_apply] at this
  simpa [regX, regA, regW] using this

/-- `w ⬝ D = 1` on every nonsingular draw. -/
theorem regW_sum_treat (h : RegNonsingular G d) :
    ∑ i, regW G d i * (if d i then 1 else 0) = 1 := by
  have := congrFun (transpose_mulVec_olsW (regX G d) (regA G) h) 1
  rw [regX_mulVec_transpose_apply] at this
  simpa [regX, regA, regW, mul_comm] using this

/-- `w ⬝ s = π` on every nonsingular draw. -/
theorem regW_sum_share (h : RegNonsingular G d) :
    ∑ i, regW G d i * treatedShare G i d = nbrShare G := by
  have := congrFun (transpose_mulVec_olsW (regX G d) (regA G) h) 2
  rw [regX_mulVec_transpose_apply] at this
  simpa [regX, regA, regW, mul_comm] using this

/-- `w ⬝ c = 0` on every nonsingular draw. -/
theorem regW_sum_hasNbr (h : RegNonsingular G d) : ∑ i, regW G d i * hasNbr G i = 0 := by
  have := congrFun (transpose_mulVec_olsW (regX G d) (regA G) h) 3
  rw [regX_mulVec_transpose_apply] at this
  simpa [regX, regA, regW, mul_comm] using this

/-- **An empty arm makes the draw singular**: with every unit treated (or every unit in
control) the `D` column is the intercept (or zero). -/
theorem not_regNonsingular_const (b : Bool) (hd : ∀ i, d i = b) : ¬RegNonsingular G d := by
  unfold RegNonsingular
  rw [not_not]
  refine det_gram_eq_zero (regX G d) (if b then ![1, -1, 0, 0] else ![0, 1, 0, 0]) ?_ ?_
  · cases b <;> intro h0
    · simpa using congrFun h0 1
    · simpa using congrFun h0 0
  · funext i
    cases b <;> simp [regX, mulVec, dotProduct, Fin.sum_univ_four, hd i]

end Weights

/-! ### The linear exposure model on the analysis graph -/

section Linear

variable (G : Graph U) (clus : U → C) (α : U → ℝ) (τd φ φ₁ φ₀ : ℝ)

omit [Fintype U] in
/-- With equal spillovers, the linear exposure outcome is `α + X (0, τ_d, φ, 0)`. -/
lemma linearOutcome_equal_eq (d : U → Bool) :
    (fun i => linearOutcome G α τd φ φ i d) = regX G d *ᵥ ![0, τd, φ, 0] + α := by
  funext i
  simp only [linearOutcome, regX, mulVec, dotProduct, Fin.sum_univ_four, Pi.add_apply,
    Matrix.of_apply]
  cases d i <;> simp <;> ring

omit [Fintype C] [DecidableEq C] in
/-- **The per-draw identity.** On [every nonsingular draw](hyp:h), under the linear exposure
model with equal spillovers on the analysis graph, `τ̂ = τ_d + φ π + w ⬝ α`. -/
theorem regHat_linearOutcome (z : C → Bool) (h : RegNonsingular G (lift clus z)) :
    regHat G clus (linearOutcome G α τd φ φ) z
      = τd + φ * nbrShare G + regHat G clus (fun i _ => α i) z := by
  unfold regHat regW
  rw [linearOutcome_equal_eq, olsW_dotProduct_add _ _ h]
  simp [regA, dotProduct, Fin.sum_univ_four]
  ring

omit [Fintype C] [DecidableEq C] in
/-- **The effect terms add no error.** On [every nonsingular draw](hyp:h) of a nonempty
population, the estimate under `α + τ_d D + φ s` minus the estimate under `α` alone
is the GATE `τ_d + φ π`. -/
theorem regHat_linearOutcome_sub_baseline [Nonempty U] (z : C → Bool)
    (h : RegNonsingular G (lift clus z)) :
    regHat G clus (linearOutcome G α τd φ φ) z - regHat G clus (fun i _ => α i) z
      = gate (linearOutcome G α τd φ φ) := by
  rw [regHat_linearOutcome G clus α τd φ z h, gate_linearOutcome]
  ring

omit [Fintype C] [DecidableEq C] in
/-- **Unequal spillovers.** On [every nonsingular draw](hyp:h), `τ̂ = τ_d + φ₀ π +
(φ₁ − φ₀) w ⬝ (D s) + w ⬝ α`; the GATE is `τ_d + φ₁ π`, so the interaction adds the error
`(φ₁ − φ₀)(w ⬝ (D s) − π)`. -/
theorem regHat_linearOutcome_unequal (z : C → Bool) (h : RegNonsingular G (lift clus z)) :
    regHat G clus (linearOutcome G α τd φ₁ φ₀) z
      = τd + φ₀ * nbrShare G
        + (φ₁ - φ₀) * ∑ i, regW G (lift clus z) i
            * ((if lift clus z i then 1 else 0) * treatedShare G i (lift clus z))
        + regHat G clus (fun i _ => α i) z := by
  have hY : (fun i => linearOutcome G α τd φ₁ φ₀ i (lift clus z))
      = regX G (lift clus z) *ᵥ ![0, τd, φ₀, 0]
        + ((φ₁ - φ₀) • fun i => (if lift clus z i then (1 : ℝ) else 0)
            * treatedShare G i (lift clus z)) + α := by
    funext i
    simp only [linearOutcome, regX, mulVec, dotProduct, Fin.sum_univ_four, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.of_apply]
    cases lift clus z i <;> simp <;> ring
  unfold regHat regW
  rw [hY, add_assoc, olsW_dotProduct_add _ _ h, dotProduct_add, dotProduct_smul]
  simp [regA, dotProduct, Fin.sum_univ_four, smul_eq_mul]
  ring

omit [Fintype C] [DecidableEq C] in
/-- A baseline in the span of `(1, c)` is weighted to zero on [every nonsingular
draw](hyp:h). -/
theorem regHat_span (b₀ b₁ : ℝ) (z : C → Bool) (h : RegNonsingular G (lift clus z)) :
    regHat G clus (fun i _ => b₀ + b₁ * hasNbr G i) z = 0 := by
  have hY : (fun i => b₀ + b₁ * hasNbr G i) = regX G (lift clus z) *ᵥ ![b₀, 0, 0, b₁] := by
    funext i
    simp [regX, mulVec, dotProduct, Fin.sum_univ_four, mul_comm]
  unfold regHat regW
  rw [show (fun i => (fun i (_ : U → Bool) => b₀ + b₁ * hasNbr G i) i (lift clus z))
      = fun i => b₀ + b₁ * hasNbr G i from rfl, hY, olsW_dotProduct_mulVec _ _ h]
  simp [regA, dotProduct, Fin.sum_univ_four]

end Linear

/-! ### Conditioning on a nonsingular draw -/

section Conditional

variable (G : Graph U) (clus : U → C)

open Classical in
/-- For [an analysis graph](hyp:G) and [a clustering](hyp:clus), the [indicator of a
nonsingular draw](goal) as a function of the cluster assignment. -/
noncomputable def regNs (z : C → Bool) : ℝ := if RegNonsingular G (lift clus z) then 1 else 0

/-- For [a design](hyp:Dz), [an analysis graph](hyp:G), [a clustering](hyp:clus) and [a
statistic](hyp:f), the [expectation conditional on a nonsingular draw](goal)
`E[f 1_ns] / P(ns)`. -/
noncomputable def regCondE (Dz : FiniteDesign (C → Bool)) (f : (C → Bool) → ℝ) : ℝ :=
  Dz.E (fun z => regNs G clus z * f z) / Dz.E (regNs G clus)

/-- For [a design](hyp:Dz), [an analysis graph](hyp:G), [a clustering](hyp:clus) and
[potential outcomes](hyp:μ), the [conditional bias](goal) `E[τ̂ | ns] − GATE`. -/
noncomputable def regBias (Dz : FiniteDesign (C → Bool)) (μ : U → (U → Bool) → ℝ) : ℝ :=
  regCondE G clus Dz (regHat G clus μ) - gate μ

variable {G clus}

/-- A pointwise identity on nonsingular draws passes to the conditional expectation. -/
lemma regCondE_congr (Dz : FiniteDesign (C → Bool)) {f g : (C → Bool) → ℝ}
    (h : ∀ z, RegNonsingular G (lift clus z) → f z = g z) :
    regCondE G clus Dz f = regCondE G clus Dz g := by
  unfold regCondE
  congr 1
  refine Dz.E_congr fun z => ?_
  unfold regNs
  split_ifs with hz
  · rw [h z hz]
  · simp

lemma regCondE_add_const (Dz : FiniteDesign (C → Bool)) (hP : Dz.E (regNs G clus) ≠ 0)
    (c : ℝ) (f : (C → Bool) → ℝ) :
    regCondE G clus Dz (fun z => c + f z) = c + regCondE G clus Dz f := by
  unfold regCondE
  rw [show (fun z => regNs G clus z * (c + f z))
      = fun z => regNs G clus z * c + regNs G clus z * f z from funext fun z => by ring,
    FiniteDesign.E_add, FiniteDesign.E_mul_const]
  field_simp

lemma regCondE_add (Dz : FiniteDesign (C → Bool)) (f g : (C → Bool) → ℝ) :
    regCondE G clus Dz (fun z => f z + g z) = regCondE G clus Dz f + regCondE G clus Dz g := by
  unfold regCondE
  rw [show (fun z => regNs G clus z * (f z + g z))
      = fun z => regNs G clus z * f z + regNs G clus z * g z from funext fun z => by ring,
    FiniteDesign.E_add, add_div]

lemma regCondE_const_mul (Dz : FiniteDesign (C → Bool)) (c : ℝ) (f : (C → Bool) → ℝ) :
    regCondE G clus Dz (fun z => c * f z) = c * regCondE G clus Dz f := by
  unfold regCondE
  rw [show (fun z => regNs G clus z * (c * f z)) = fun z => c * (regNs G clus z * f z) from
    funext fun z => by ring, FiniteDesign.E_const_mul, mul_div_assoc]

variable (G clus) (α : U → ℝ) (τd φ : ℝ)

/-- **The conditional bias is the baseline term.** For [any design](hyp:Dz) with [a nonsingular
draw of positive probability](hyp:hP), under the linear exposure model with equal spillovers on
the analysis graph, `E[τ̂ | ns] − GATE = E[w ⬝ α | ns]`. -/
theorem regBias_linearOutcome [Nonempty U] (Dz : FiniteDesign (C → Bool))
    (hP : Dz.E (regNs G clus) ≠ 0) :
    regBias G clus Dz (linearOutcome G α τd φ φ)
      = regCondE G clus Dz (regHat G clus fun i _ => α i) := by
  unfold regBias
  rw [regCondE_congr Dz (g := fun z => (τd + φ * nbrShare G) + regHat G clus (fun i _ => α i) z)
    fun z hz => regHat_linearOutcome G clus α τd φ z hz, regCondE_add_const Dz hP,
    gate_linearOutcome]
  ring

/-- **Exact conditional unbiasedness when `α ∈ span(1, c)`**, for [any design](hyp:Dz) with
[a nonsingular draw of positive probability](hyp:hP). -/
theorem regBias_linearOutcome_span [Nonempty U] (Dz : FiniteDesign (C → Bool))
    (hP : Dz.E (regNs G clus) ≠ 0) (b₀ b₁ : ℝ) :
    regBias G clus Dz (linearOutcome G (fun i => b₀ + b₁ * hasNbr G i) τd φ φ) = 0 := by
  rw [regBias_linearOutcome G clus _ τd φ Dz hP,
    regCondE_congr Dz (g := fun _ => 0) fun z hz => regHat_span G clus b₀ b₁ z hz]
  simp [regCondE]

end Conditional

/-! ### Flipping every cluster: exact unbiasedness at `p = 1/2` -/

section Flip

variable (G : Graph U) (clus : U → C)

/-- The [column change of a global flip](goal) `D ↦ 1 − D`, `s ↦ c − s`: `X(¬d) = X(d) T`. -/
def regFlipT : Matrix (Fin 4) (Fin 4) ℝ := !![1, 1, 0, 0; 0, -1, 0, 0; 0, 0, -1, 0; 0, 0, 1, 1]

lemma regFlipT_mul_self : regFlipT * regFlipT = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [regFlipT, Matrix.mul_apply, Fin.sum_univ_four]

omit [Fintype U] in
/-- Flipping every unit turns the treated share into the control share: `s(¬d) = c − s(d)`. -/
lemma treatedShare_not (i : U) (d : U → Bool) :
    treatedShare G i (fun k => !d k) = hasNbr G i - treatedShare G i d := by
  unfold treatedShare hasNbr
  rw [← sub_div]
  congr 1
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  cases h : d k <;> simp [h]

omit [Fintype U] in
lemma regX_not (d : U → Bool) : regX G (fun k => !d k) = regX G d * regFlipT := by
  ext i j
  fin_cases j <;> cases h : d i <;>
    simp [regX, regFlipT, Matrix.mul_apply, Fin.sum_univ_four, treatedShare_not, h] <;> ring

lemma regFlipT_transpose_mulVec_regA : regFlipTᵀ *ᵥ regA G = -regA G := by
  funext j
  fin_cases j <;> simp [regFlipT, regA, mulVec, dotProduct, Fin.sum_univ_four]

/-- **Flipping every unit negates the weights**, singular or not. -/
theorem regW_not (d : U → Bool) : regW G (fun k => !d k) = -regW G d := by
  unfold regW
  rw [regX_not, olsW_mul_of_involutive _ _ regFlipT_mul_self _
    (regFlipT_transpose_mulVec_regA G)]

theorem regNonsingular_not (d : U → Bool) :
    RegNonsingular G (fun k => !d k) ↔ RegNonsingular G d := by
  unfold RegNonsingular
  rw [regX_not, det_gram_mul_of_involutive _ _ regFlipT_mul_self]

/-- The global flip of a cluster assignment. -/
def flipZ (z : C → Bool) : C → Bool := fun c => !z c

omit [Fintype C] [DecidableEq C] in
lemma flipZ_involutive : Function.Involutive (flipZ (C := C)) := fun z => by
  funext c
  simp [flipZ]

omit [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C] in
lemma lift_flipZ (z : C → Bool) : lift clus (flipZ z) = fun i => !lift clus z i := rfl

omit [Fintype C] [DecidableEq C] in
lemma regNs_flipZ (z : C → Bool) : regNs G clus (flipZ z) = regNs G clus z := by
  unfold regNs
  rw [lift_flipZ]
  by_cases h : RegNonsingular G (lift clus z)
  · rw [if_pos ((regNonsingular_not G _).mpr h), if_pos h]
  · rw [if_neg (mt (regNonsingular_not G _).mp h), if_neg h]

omit [Fintype C] [DecidableEq C] in
lemma regHat_flipZ (α : U → ℝ) (z : C → Bool) :
    regHat G clus (fun i _ => α i) (flipZ z) = -regHat G clus (fun i _ => α i) z := by
  unfold regHat
  rw [lift_flipZ, regW_not, neg_dotProduct]

/-- Under Bernoulli cluster randomization, the flip of a draw at `p` has the law of a draw at
`1 − p`. -/
lemma E_design_flipZ (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : (C → Bool) → ℝ) :
    (design (C := C) p hp0 hp1).E (fun z => f (flipZ z))
      = (design (C := C) (1 - p) (by linarith) (by linarith)).E f := by
  simp only [FiniteDesign.E, design, clusterDesign, bernoulliDesign, prodDesign_p]
  refine Fintype.sum_equiv (flipZ_involutive (C := C)).toPerm _ _ fun z => ?_
  simp only [Function.Involutive.coe_toPerm]
  congr 1
  refine Finset.prod_congr rfl fun c _ => ?_
  cases h : z c <;> simp [flipZ, coinDesign, h]

variable (α : U → ℝ) (τd φ : ℝ)

theorem E_regNs_flip (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (design (C := C) p hp0 hp1).E (regNs G clus)
      = (design (C := C) (1 - p) (by linarith) (by linarith)).E (regNs G clus) := by
  rw [← E_design_flipZ p hp0 hp1]
  exact FiniteDesign.E_congr _ fun z => (regNs_flipZ G clus z).symm

/-- **The baseline term changes sign with `p ↦ 1 − p`.** Under Bernoulli(`p`) cluster
randomization, `E_p[w ⬝ α | ns] = −E_{1−p}[w ⬝ α | ns]`; also `P_p(ns) = P_{1−p}(ns)`
(`E_regNs_flip`). -/
theorem regCondE_baseline_flip (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    regCondE G clus (design (C := C) p hp0 hp1) (regHat G clus fun i _ => α i)
      = -regCondE G clus (design (C := C) (1 - p) (by linarith) (by linarith))
          (regHat G clus fun i _ => α i) := by
  have hnum : (design (C := C) p hp0 hp1).E
        (fun z => regNs G clus z * regHat G clus (fun i _ => α i) z)
      = -(design (C := C) (1 - p) (by linarith) (by linarith)).E
        (fun z => regNs G clus z * regHat G clus (fun i _ => α i) z) := by
    rw [← E_design_flipZ p hp0 hp1, ← FiniteDesign.E_neg]
    exact FiniteDesign.E_congr _ fun z => by rw [regNs_flipZ, regHat_flipZ]; ring
  unfold regCondE
  rw [hnum, E_regNs_flip G clus p hp0 hp1, neg_div]

/-- **The conditional bias at `p` is minus the conditional bias at `1 − p`**, for every
baseline, under Bernoulli(`p`) cluster randomization with [a nonsingular draw of positive
probability](hyp:hP). -/
theorem regBias_linearOutcome_flip [Nonempty U] (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hP : (design (C := C) p hp0 hp1).E (regNs G clus) ≠ 0) :
    regBias G clus (design (C := C) p hp0 hp1) (linearOutcome G α τd φ φ)
      = -regBias G clus (design (C := C) (1 - p) (by linarith) (by linarith))
          (linearOutcome G α τd φ φ) := by
  have hP' := hP
  rw [E_regNs_flip G clus p hp0 hp1] at hP'
  rw [regBias_linearOutcome G clus α τd φ _ hP, regBias_linearOutcome G clus α τd φ _ hP',
    regCondE_baseline_flip]

/-- **Exact conditional unbiasedness at `p = 1/2`, for every baseline.** Under Bernoulli(1/2)
cluster randomization with [a nonsingular draw of positive probability](hyp:hP), the
regression is unbiased for the GATE conditional on a nonsingular draw, for every graph,
clustering and baseline `α`. -/
theorem regBias_linearOutcome_half [Nonempty U]
    (hP : (design (C := C) (1 / 2) (by norm_num) (by norm_num)).E (regNs G clus) ≠ 0) :
    regBias G clus (design (C := C) (1 / 2) (by norm_num) (by norm_num))
      (linearOutcome G α τd φ φ) = 0 := by
  have h := regBias_linearOutcome_flip G clus α τd φ (1 / 2) (by norm_num) (by norm_num) hP
  have hd : design (C := C) (1 - 1 / 2) (by norm_num) (by norm_num)
      = design (C := C) (1 / 2) (by norm_num) (by norm_num) := by
    congr 1
    norm_num
  rw [hd] at h
  linarith

end Flip

/-! ### A truth on a different graph (`reg:new`) -/

section Other

variable (G H : Graph U) (clus : U → C) (α : U → ℝ) (τd φ : ℝ)

omit [Fintype C] [DecidableEq C] in
/-- **The per-draw identity when the truth's graph differs.** For [a regression on graph
`G`](hyp:G) of [outcomes linear in the exposure on graph `H`](hyp:H), on [every nonsingular
draw](hyp:h), `τ̂ = τ_d + φ w ⬝ s_H + w ⬝ α`. -/
theorem regHat_linearOutcome_other (z : C → Bool) (h : RegNonsingular G (lift clus z)) :
    regHat G clus (linearOutcome H α τd φ φ) z
      = τd + φ * (regW G (lift clus z) ⬝ᵥ fun i => treatedShare H i (lift clus z))
        + regHat G clus (fun i _ => α i) z := by
  have hY : (fun i => linearOutcome H α τd φ φ i (lift clus z))
      = regX G (lift clus z) *ᵥ ![0, τd, 0, 0]
        + ((φ • fun i => treatedShare H i (lift clus z)) + α) := by
    funext i
    simp only [linearOutcome, regX, mulVec, dotProduct, Fin.sum_univ_four, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.of_apply]
    cases lift clus z i <;> simp <;> ring
  unfold regHat regW
  rw [hY, olsW_dotProduct_add _ _ h, dotProduct_add, dotProduct_smul]
  simp [regA, dotProduct, Fin.sum_univ_four, smul_eq_mul]
  ring

/-- For [a design](hyp:Dz), [the analysis graph](hyp:G), [the truth's graph](hyp:H) and [a
clustering](hyp:clus), the regression's [uncovered share](goal)
`u = π_H − E[w ⬝ s_H | ns]` (`uncovered` in `regression_components`). -/
noncomputable def regUncovered (Dz : FiniteDesign (C → Bool)) : ℝ :=
  nbrShare H - regCondE G clus Dz fun z => regW G (lift clus z) ⬝ᵥ
    fun i => treatedShare H i (lift clus z)

/-- **The conditional bias when the truth's graph differs**: `−φ u + E[w ⬝ α | ns]` for [any
design](hyp:Dz) with [a nonsingular draw of positive probability](hyp:hP). -/
theorem regBias_linearOutcome_other [Nonempty U] (Dz : FiniteDesign (C → Bool))
    (hP : Dz.E (regNs G clus) ≠ 0) :
    regBias G clus Dz (linearOutcome H α τd φ φ)
      = -φ * regUncovered G H clus Dz + regCondE G clus Dz (regHat G clus fun i _ => α i) := by
  set v : (C → Bool) → ℝ := fun z => regW G (lift clus z) ⬝ᵥ
    fun i => treatedShare H i (lift clus z) with hv
  unfold regBias regUncovered
  rw [regCondE_congr Dz (g := fun z => τd + (fun z => φ * v z) z
      + regHat G clus (fun i _ => α i) z)
    fun z hz => regHat_linearOutcome_other G H clus α τd φ z hz,
    regCondE_add, regCondE_add_const Dz hP, regCondE_const_mul, gate_linearOutcome]
  ring

/-- With the truth on the analysis graph the uncovered share is zero (`reg:exp`). -/
theorem regUncovered_self (Dz : FiniteDesign (C → Bool)) (hP : Dz.E (regNs G clus) ≠ 0) :
    regUncovered G G clus Dz = 0 := by
  unfold regUncovered
  rw [regCondE_congr Dz (f := fun z => regW G (lift clus z) ⬝ᵥ
      fun i => treatedShare G i (lift clus z)) (g := fun _ => nbrShare G) fun z hz => by
    rw [← regW_sum_share G _ hz]; rfl]
  unfold regCondE
  rw [FiniteDesign.E_mul_const]
  field_simp
  ring

end Other

end Regression

/-! ### A five-unit counterexample: the regression is biased at `p ≠ 1/2` -/

namespace RegressionExample

/-- The [five-unit analysis graph](goal): units 0 and 1 are adjacent and both are adjacent to
units 2 and 3; unit 4 has no neighbor, so `c` varies and `π = 4/5`. -/
def G5 : Graph (Fin 5) where
  N := ![{1, 2, 3}, {0, 2, 3}, {0, 1}, {0, 1}, ∅]
  symm := by decide
  irrefl := by decide

/-- The [clustering](goal) `{0}, {1, 2}, {3, 4}`. -/
def clus5 : Fin 5 → Fin 3 := ![0, 1, 1, 2, 2]

/-- The [baseline](goal) `α = (1, 0, 0, 0, 0)`. -/
def α5 : Fin 5 → ℝ := ![1, 0, 0, 0, 0]

lemma nbrShare_G5 : nbrShare G5 = 4 / 5 := by
  simp [nbrShare, Fin.sum_univ_five, G5, Graph.degC]
  norm_num

lemma hasNbr_G5 (i : Fin 5) : hasNbr G5 i = ![1, 1, 1, 1, 0] i := by
  fin_cases i <;> simp [hasNbr, G5, Graph.degC]

lemma treatedShare_G5 (d : Fin 5 → Bool) (i : Fin 5) :
    treatedShare G5 i d = ![((if d 1 then 1 else 0) + (if d 2 then 1 else 0)
        + (if d 3 then 1 else 0)) / 3,
      ((if d 0 then 1 else 0) + (if d 2 then 1 else 0) + (if d 3 then 1 else 0)) / 3,
      ((if d 0 then 1 else 0) + (if d 1 then 1 else 0)) / 2,
      ((if d 0 then 1 else 0) + (if d 1 then 1 else 0)) / 2, 0] i := by
  fin_cases i <;> simp [treatedShare, G5, Graph.degC, -Finset.sum_boole] <;> ring


lemma regA_G5 : regA G5 = ![0, 1, 4 / 5, 0] := by
  rw [regA, nbrShare_G5]

/-- Reading off one draw: an explicit design matrix of full column rank and a solution `u` of
the normal equations give a nonsingular draw with weights `w = X u`. -/
lemma regW_G5_of (z : Fin 3 → Bool) (X : Matrix (Fin 5) (Fin 4) ℝ) (u : Fin 4 → ℝ)
    (hX : regX G5 (lift clus5 z) = X) (hinj : ∀ v, X *ᵥ v = 0 → v = 0)
    (hu : Xᵀ *ᵥ (X *ᵥ u) = ![0, 1, 4 / 5, 0]) :
    RegNonsingular G5 (lift clus5 z) ∧ regW G5 (lift clus5 z) = X *ᵥ u := by
  have hns : RegNonsingular G5 (lift clus5 z) := by
    unfold RegNonsingular
    rw [hX]
    exact det_gram_ne_zero X hinj
  refine ⟨hns, ?_⟩
  unfold regW
  rw [olsW_eq_of _ _ hns u (by rw [hX, regA_G5, hu]), hX]

/-- The design matrix when only cluster 0 is treated. -/
noncomputable def XA : Matrix (Fin 5) (Fin 4) ℝ :=
  !![1, 1, 0, 1; 1, 0, 1/3, 1; 1, 0, 1/2, 1; 1, 0, 1/2, 1; 1, 0, 0, 0]

/-- The design matrix when only cluster 1 is treated. -/
noncomputable def XB : Matrix (Fin 5) (Fin 4) ℝ :=
  !![1, 0, 2/3, 1; 1, 1, 1/3, 1; 1, 1, 1/2, 1; 1, 0, 1/2, 1; 1, 0, 0, 0]

/-- The design matrix when only cluster 2 is treated. -/
noncomputable def XC : Matrix (Fin 5) (Fin 4) ℝ :=
  !![1, 0, 1/3, 1; 1, 0, 1/3, 1; 1, 0, 0, 1; 1, 1, 0, 1; 1, 1, 0, 0]

/-- Only cluster 0 treated: nonsingular, with `w = (1, −39/5, 17/5, 17/5, 0)`. -/
lemma regW_A : RegNonsingular G5 (lift clus5 ![true, false, false])
    ∧ regW G5 (lift clus5 ![true, false, false]) = ![1, -39/5, 17/5, 17/5, 0] := by
  have h := regW_G5_of ![true, false, false] XA ![0, 156/5, 336/5, -151/5]
    (by ext i j; fin_cases i <;> fin_cases j <;>
      simp [regX, treatedShare_G5, hasNbr_G5, lift, clus5, XA])
    (fun v hv => by
      have h0 := congrFun hv 0; have h1 := congrFun hv 1; have h2 := congrFun hv 2
      have h4 := congrFun hv 4
      simp [mulVec, dotProduct, Fin.sum_univ_four, XA] at h0 h1 h2 h4
      funext j; fin_cases j <;> simp <;> linarith)
    (by funext j; fin_cases j <;>
      simp [mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_five, XA] <;> norm_num)
  refine ⟨h.1, ?_⟩
  rw [h.2]
  funext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_four, XA] <;> norm_num

/-- Only cluster 1 treated: nonsingular, with `w = (12/5, −12/5, 17/5, −17/5, 0)`. -/
lemma regW_B : RegNonsingular G5 (lift clus5 ![false, true, false])
    ∧ regW G5 (lift clus5 ![false, true, false]) = ![12/5, -12/5, 17/5, -17/5, 0] := by
  have h := regW_G5_of ![false, true, false] XB ![0, 34/5, 174/5, -104/5]
    (by ext i j; fin_cases i <;> fin_cases j <;>
      (simp [regX, treatedShare_G5, hasNbr_G5, lift, clus5, XB]; try norm_num))
    (fun v hv => by
      have h0 := congrFun hv 0; have h1 := congrFun hv 1; have h2 := congrFun hv 2
      have h3 := congrFun hv 3; have h4 := congrFun hv 4
      simp [mulVec, dotProduct, Fin.sum_univ_four, XB] at h0 h1 h2 h3 h4
      funext j; fin_cases j <;> simp <;> linarith)
    (by funext j; fin_cases j <;>
      simp [mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_five, XB] <;> norm_num)
  refine ⟨h.1, ?_⟩
  rw [h.2]
  funext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_four, XB] <;> norm_num

/-- Only cluster 2 treated: nonsingular, with `w = (6/5, 6/5, −17/5, 1, 0)`. -/
lemma regW_C : RegNonsingular G5 (lift clus5 ![false, false, true])
    ∧ regW G5 (lift clus5 ![false, false, true]) = ![6/5, 6/5, -17/5, 1, 0] := by
  have h := regW_G5_of ![false, false, true] XC ![-22/5, 22/5, 69/5, 1]
    (by ext i j; fin_cases i <;> fin_cases j <;>
      simp [regX, treatedShare_G5, hasNbr_G5, lift, clus5, XC])
    (fun v hv => by
      have h0 := congrFun hv 0; have h2 := congrFun hv 2; have h3 := congrFun hv 3
      have h4 := congrFun hv 4
      simp [mulVec, dotProduct, Fin.sum_univ_four, XC] at h0 h2 h3 h4
      funext j; fin_cases j <;> simp <;> linarith)
    (by funext j; fin_cases j <;>
      simp [mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_five, XC] <;> norm_num)
  refine ⟨h.1, ?_⟩
  rw [h.2]
  funext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_four, XC] <;> norm_num

lemma regHat_A : regHat G5 clus5 (fun i _ => α5 i) ![true, false, false] = 1 := by
  rw [regHat, regW_A.2]
  simp [dotProduct, Fin.sum_univ_five, α5]

lemma regHat_B : regHat G5 clus5 (fun i _ => α5 i) ![false, true, false] = 12 / 5 := by
  rw [regHat, regW_B.2]
  simp [dotProduct, Fin.sum_univ_five, α5]

lemma regHat_C : regHat G5 clus5 (fun i _ => α5 i) ![false, false, true] = 6 / 5 := by
  rw [regHat, regW_C.2]
  simp [dotProduct, Fin.sum_univ_five, α5]

lemma flip_A : (![false, true, true] : Fin 3 → Bool) = flipZ ![true, false, false] := by
  funext c; fin_cases c <;> rfl

lemma flip_B : (![true, false, true] : Fin 3 → Bool) = flipZ ![false, true, false] := by
  funext c; fin_cases c <;> rfl

lemma flip_C : (![true, true, false] : Fin 3 → Bool) = flipZ ![false, false, true] := by
  funext c; fin_cases c <;> rfl

lemma regNs_of {z : Fin 3 → Bool} (h : RegNonsingular G5 (lift clus5 z)) :
    regNs G5 clus5 z = 1 := by
  unfold regNs
  rw [if_pos h]

lemma regNs_const (b : Bool) : regNs G5 clus5 ![b, b, b] = 0 := by
  unfold regNs
  rw [if_neg (not_regNonsingular_const G5 _ b fun i => by fin_cases i <;> rfl)]

lemma regNs_A : regNs G5 clus5 ![true, false, false] = 1 := regNs_of regW_A.1
lemma regNs_B : regNs G5 clus5 ![false, true, false] = 1 := regNs_of regW_B.1
lemma regNs_C : regNs G5 clus5 ![false, false, true] = 1 := regNs_of regW_C.1
lemma regNs_A' : regNs G5 clus5 ![false, true, true] = 1 := by
  rw [flip_A, regNs_flipZ, regNs_A]
lemma regNs_B' : regNs G5 clus5 ![true, false, true] = 1 := by
  rw [flip_B, regNs_flipZ, regNs_B]
lemma regNs_C' : regNs G5 clus5 ![true, true, false] = 1 := by
  rw [flip_C, regNs_flipZ, regNs_C]
lemma regHat_A' : regHat G5 clus5 (fun i _ => α5 i) ![false, true, true] = -1 := by
  rw [flip_A, regHat_flipZ, regHat_A]
lemma regHat_B' : regHat G5 clus5 (fun i _ => α5 i) ![true, false, true] = -(12 / 5) := by
  rw [flip_B, regHat_flipZ, regHat_B]
lemma regHat_C' : regHat G5 clus5 (fun i _ => α5 i) ![true, true, false] = -(6 / 5) := by
  rw [flip_C, regHat_flipZ, regHat_C]

/-- The cluster assignments `Fin 3 → Bool` as triples. -/
def boolFin3Equiv : (Fin 3 → Bool) ≃ Bool × Bool × Bool where
  toFun z := (z 0, z 1, z 2)
  invFun t := ![t.1, t.2.1, t.2.2]
  left_inv z := by funext c; fin_cases c <;> rfl
  right_inv _ := rfl

lemma sum_fin3_bool (f : (Fin 3 → Bool) → ℝ) :
    ∑ z, f z = ∑ t : Bool × Bool × Bool, f ![t.1, t.2.1, t.2.2] :=
  Fintype.sum_equiv boolFin3Equiv _ _ fun z => congrArg f (boolFin3Equiv.left_inv z).symm

/-- Three of the eight draws are an empty arm; the other six are nonsingular: `P(ns) = 3p(1 − p)`. -/
theorem E_regNs_G5 (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (design (C := Fin 3) p hp0 hp1).E (regNs G5 clus5) = 3 * p * (1 - p) := by
  simp only [FiniteDesign.E, design, clusterDesign, bernoulliDesign, prodDesign_p]
  rw [sum_fin3_bool]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, regNs_const, regNs_A, regNs_B, regNs_C,
    regNs_A', regNs_B', regNs_C']
  simp [Fin.prod_univ_three, coinDesign]
  ring

/-- `E_p[w ⬝ α 1_ns] = p(1 − p)(1 − 2p) · 23/5`: the draws with one treated cluster and their
flips have opposite weights and probabilities `p(1 − p)²` and `p²(1 − p)`. -/
theorem E_regNs_regHat_G5 (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (design (C := Fin 3) p hp0 hp1).E
        (fun z => regNs G5 clus5 z * regHat G5 clus5 (fun i _ => α5 i) z)
      = p * (1 - p) * (1 - 2 * p) * (23 / 5) := by
  simp only [FiniteDesign.E, design, clusterDesign, bernoulliDesign, prodDesign_p]
  rw [sum_fin3_bool]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, regNs_const, regNs_A, regNs_B, regNs_C,
    regNs_A', regNs_B', regNs_C', regHat_A, regHat_B, regHat_C, regHat_A', regHat_B',
    regHat_C']
  simp [Fin.prod_univ_three, coinDesign]
  ring

/-- **The regression is biased at `p ≠ 1/2`.** On the five-unit graph `G5` with clusters
`{0}, {1, 2}, {3, 4}` and baseline `α = (1, 0, 0, 0, 0)`, under Bernoulli(`p`) cluster
randomization and the linear exposure model with equal spillovers, for every `τ_d`, `φ` and
`p ∈ (0, 1)`, `E[τ̂ | ns] − GATE = 23(1 − 2p)/15`. -/
theorem regBias_example (τd φ p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    regBias G5 clus5 (design (C := Fin 3) p hp0.le hp1.le) (linearOutcome G5 α5 τd φ φ)
      = 23 * (1 - 2 * p) / 15 := by
  have hpos : 0 < 3 * p * (1 - p) := by
    have : 0 < 1 - p := by linarith
    positivity
  have hP : (design (C := Fin 3) p hp0.le hp1.le).E (regNs G5 clus5) ≠ 0 := by
    rw [E_regNs_G5]; exact hpos.ne'
  have hp' : p ≠ 0 := hp0.ne'
  have h1p : 1 - p ≠ 0 := by linarith
  rw [regBias_linearOutcome G5 clus5 α5 τd φ _ hP]
  unfold regCondE
  rw [E_regNs_regHat_G5, E_regNs_G5]
  field_simp
  ring

/-- The conditional bias is nonzero at every `p ∈ (0, 1)` other than `1/2`. -/
theorem regBias_example_ne_zero (τd φ p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hp : p ≠ 1 / 2) :
    regBias G5 clus5 (design (C := Fin 3) p hp0.le hp1.le) (linearOutcome G5 α5 τd φ φ) ≠ 0 := by
  rw [regBias_example τd φ p hp0 hp1]
  intro h
  exact hp (by linarith)

end RegressionExample

end ExperimentLib
