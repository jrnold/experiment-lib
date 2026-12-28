module

public import ExperimentLib.Papers.Lin2013.Comparison

/-!
# Lin (2013): more than two treatment groups

Corollary 1.1, remark (iv). With limiting shares `pA` and `pB` of groups `A` and `B`, `pA + pB < 1`,
the limiting variance of `√n` times the error of an adjusted estimator of `ā - b̄` has the form
`avarMulti`. This file compares its values at the slopes `(0, 0)` and `(Q_a, Q_b)`. It does not
prove the central limit theorem for such designs.

## Main results

* `avarMulti_two`: with two groups the formula is that of Theorem 1.
* `Conditions.avarMulti_lt`, `Conditions.avarMulti_le`: adjustment with separate slopes does not
  increase the variance, and lowers it unless `Q_a = Q_b = 0`.

## References

* [lin2013]
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory
open ExperimentLib.Statistics.Regression ExperimentLib.Statistics.DesignBased
open scoped Matrix Topology Matrix.Norms.Elementwise

namespace ExperimentLib.Lin2013

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {S : Populations κ} {p : ℝ}

/-- The variance `lim σ²_{a'} / pA + lim σ²_{b'} / pB - lim σ²_{a' - b'}` of the contrast between
groups `A` and `B` in a design with limiting shares `pA` and `pB`, where `a'` and `b'` are the
prediction errors for the slopes `qa` and `qb`. -/
noncomputable def Populations.avarMulti (S : Populations κ) (pA pB : ℝ) (qa qb : κ → ℝ) : ℝ :=
  (1 - pA) / pA * limVar (fun n ↦ resid (S.a n) (S.z n) qa) +
    (1 - pB) / pB * limVar (fun n ↦ resid (S.b n) (S.z n) qb) +
    2 * limCov (fun n ↦ resid (S.a n) (S.z n) qa) (fun n ↦ resid (S.b n) (S.z n) qb)

omit [DecidableEq κ] in
/-- With two groups `avarMulti` is the variance in Theorem 1. -/
theorem avarMulti_two (S : Populations κ) (p : ℝ) (qa qb : κ → ℝ) :
    S.avarMulti p (1 - p) qa qb = S.avar p qa qb := by
  rw [Populations.avarMulti, Populations.avar, sub_sub_cancel]

/-- **Corollary 1.1, remark (iv)**: with more than two groups the variance is lower with separate
slopes than without adjustment, unless the covariates are uncorrelated with `a` and `b`. -/
theorem Conditions.avarMulti_lt (h : Conditions S p) {pA pB : ℝ} (hA : 0 < pA) (hB : 0 < pB)
    (hAB : pA + pB < 1) (hq : S.Qa ≠ 0 ∨ S.Qb ≠ 0) :
    S.avarMulti pA pB S.Qa S.Qb < S.avarMulti pA pB 0 0 := by
  obtain ⟨l, hl⟩ := h.exists_isLimit
  have ha : ∀ u, limVar (fun n ↦ resid (S.a n) (S.z n) u) =
      l.vyy true true - 2 * (u ⬝ᵥ (l.szz *ᵥ S.Qa)) + u ⬝ᵥ (l.szz *ᵥ u) := fun u ↦ by
    have := hl.limCov_eq true true u u
    rw [← hl.szz_mulVec_Qa] at this
    refine this.trans ?_
    ring
  have hb : ∀ u, limVar (fun n ↦ resid (S.b n) (S.z n) u) =
      l.vyy false false - 2 * (u ⬝ᵥ (l.szz *ᵥ S.Qb)) + u ⬝ᵥ (l.szz *ᵥ u) := fun u ↦ by
    have := hl.limCov_eq false false u u
    rw [← hl.szz_mulVec_Qb] at this
    refine this.trans ?_
    ring
  have hc : ∀ u v, limCov (fun n ↦ resid (S.a n) (S.z n) u)
      (fun n ↦ resid (S.b n) (S.z n) v) = l.vyy true false - v ⬝ᵥ (l.szz *ᵥ S.Qa) -
        u ⬝ᵥ (l.szz *ᵥ S.Qb) + u ⬝ᵥ (l.szz *ᵥ v) := fun u v ↦ by
    have := hl.limCov_eq true false u v
    rwa [← hl.szz_mulVec_Qa, ← hl.szz_mulVec_Qb] at this
  set x := (1 - pA) / pA with hx
  set y := (1 - pB) / pB with hy
  have hx0 : 0 < x := div_pos (by linarith) hA
  have hxy : 1 < x * y := by
    rw [hx, hy, div_mul_div_comm, one_lt_div (by positivity)]
    nlinarith
  have hform : ∀ u : κ → ℝ, 0 ≤ u ⬝ᵥ (l.szz *ᵥ u) ∧ (u ≠ 0 → 0 < u ⬝ᵥ (l.szz *ᵥ u)) := fun u ↦ by
    have h1 := hl.posDef.dotProduct_mulVec_pos (x := u)
    have h2 := hl.posDef.posSemidef.dotProduct_mulVec_nonneg u
    simp only [star_trivial] at h1 h2
    exact ⟨h2, h1⟩
  -- Complete the square.
  have hsq : (S.Qa + x⁻¹ • S.Qb) ⬝ᵥ (l.szz *ᵥ (S.Qa + x⁻¹ • S.Qb)) =
      S.Qa ⬝ᵥ (l.szz *ᵥ S.Qa) + 2 * x⁻¹ * (S.Qa ⬝ᵥ (l.szz *ᵥ S.Qb)) +
        x⁻¹ ^ 2 * (S.Qb ⬝ᵥ (l.szz *ᵥ S.Qb)) := by
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [hl.form_comm S.Qb S.Qa]
    ring
  have hdiff : S.avarMulti pA pB 0 0 - S.avarMulti pA pB S.Qa S.Qb =
      x * ((S.Qa + x⁻¹ • S.Qb) ⬝ᵥ (l.szz *ᵥ (S.Qa + x⁻¹ • S.Qb))) +
        (y - x⁻¹) * (S.Qb ⬝ᵥ (l.szz *ᵥ S.Qb)) := by
    simp only [Populations.avarMulti, ← hx, ← hy, ha, hb, hc, zero_dotProduct, Matrix.mulVec_zero,
      dotProduct_zero, hsq]
    rw [hl.form_comm S.Qb S.Qa]
    field_simp
    ring
  have hy' : 0 < y - x⁻¹ := by
    rw [sub_pos, inv_lt_iff_one_lt_mul₀ hx0]; linarith
  have h1 := (hform (S.Qa + x⁻¹ • S.Qb)).1
  have h2 := (hform S.Qb).1
  have hpos : 0 < x * ((S.Qa + x⁻¹ • S.Qb) ⬝ᵥ (l.szz *ᵥ (S.Qa + x⁻¹ • S.Qb))) +
        (y - x⁻¹) * (S.Qb ⬝ᵥ (l.szz *ᵥ S.Qb)) := by
    by_cases h0 : S.Qb = 0
    · have h3 : S.Qa ≠ 0 := hq.resolve_right (not_not.2 h0)
      have h4 := (hform S.Qa).2 h3
      rw [h0]
      simp only [smul_zero, add_zero, zero_dotProduct, mul_zero]
      positivity
    · have h4 := (hform S.Qb).2 h0
      have h5 := mul_pos hy' h4
      have h6 := mul_nonneg hx0.le h1
      linarith
  linarith

/-- **Corollary 1.1, remark (iv)**: with more than two groups adjustment with separate slopes does
not increase the variance. -/
theorem Conditions.avarMulti_le (h : Conditions S p) {pA pB : ℝ} (hA : 0 < pA) (hB : 0 < pB)
    (hAB : pA + pB < 1) : S.avarMulti pA pB S.Qa S.Qb ≤ S.avarMulti pA pB 0 0 := by
  by_cases hq : S.Qa ≠ 0 ∨ S.Qb ≠ 0
  · exact (h.avarMulti_lt hA hB hAB hq).le
  · push Not at hq
    rw [hq.1, hq.2]

end ExperimentLib.Lin2013
