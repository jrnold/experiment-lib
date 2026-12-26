module

public import ExperimentLib.Statistics.Regression.RandomizedOLS
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real

/-!
# Least squares under randomization with common covariates

In a regression that adjusts an experiment for covariates, the row of regressors of unit `i` in arm
`g` is a linear image `C g n *ᵥ w n i` of one covariate row `w n i` that does not depend on the
arm. The matrices `C g n` say how the treatment dummies, the interactions, the centering, and the
weights enter. This file derives the conditions `RandomizedOLSLimits` from the second moments of
the covariates.

## Main definitions

* `CovariateLimits w y H m`: bounded fourth moments, and second moments of the covariates and
  outcomes that converge to `H` and `m g`.
* `factorRows C w`: the regressors `C g n *ᵥ w n i`.

## Main results

* `CovariateLimits.randomizedOLSLimits`: the conditions of the limit theorems hold when `H` is
  invertible, the matrices `C g n` converge, and the limits separate coefficient vectors.

## References

* [lin2013]
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory TauCeti
open scoped Topology Matrix Matrix.Norms.Elementwise

namespace ExperimentLib.Statistics.Regression

variable {G D J : Type*} [Fintype G] [DecidableEq G] [Fintype D] [DecidableEq D] [Fintype J]
  [DecidableEq J] {ι : ℕ → Type*} [∀ n, Fintype (ι n)]

/-- Regressors that are linear images of a common covariate row. -/
def factorRows (C : G → ℕ → Matrix D J ℝ) (w : ∀ n, ι n → J → ℝ) : G → ∀ n, ι n → D → ℝ :=
  fun g n i ↦ C g n *ᵥ w n i

/-- Moment conditions on the covariates `w` and the arm outcomes `y g`: bounded fourth moments and
convergent second moments. -/
structure CovariateLimits (w : ∀ n, ι n → J → ℝ) (y : G → ∀ n, ι n → ℝ) (H : Matrix J J ℝ)
    (m : G → J → ℝ) : Prop where
  bound_w : ∃ K, ∀ n j, fpMean (fun i ↦ w n i j ^ 4) ≤ K
  bound_y : ∃ K, ∀ g n, fpMean (fun i ↦ y g n i ^ 4) ≤ K
  gram : ∀ j k, Tendsto (fun n ↦ fpMean fun i ↦ w n i j * w n i k) atTop (𝓝 (H j k))
  cross : ∀ g j, Tendsto (fun n ↦ fpMean fun i ↦ w n i j * y g n i) atTop (𝓝 (m g j))

variable {w : ∀ n, ι n → J → ℝ} {y : G → ∀ n, ι n → ℝ} {H : Matrix J J ℝ} {m : G → J → ℝ}
  {C : G → ℕ → Matrix D J ℝ} {C' : G → Matrix D J ℝ} {p : G → ℝ} {β : D → ℝ}

omit [Fintype D] [DecidableEq D] [DecidableEq J] [Fintype J] [Fintype G] [DecidableEq G] in
private lemma fpMean_sum_mul {ι : Type*} [Fintype ι] {κ : Type*} (s : Finset κ) (c : κ → ℝ)
    (q : κ → ι → ℝ) :
    fpMean (fun i ↦ ∑ k ∈ s, c k * q k i) = ∑ k ∈ s, c k * fpMean (q k) := by
  simp only [fpMean_def, Finset.mul_sum, ← mul_div_assoc, ← Finset.sum_div]
  rw [Finset.sum_comm]

omit [Fintype G] [DecidableEq G] [DecidableEq J] in
/-- Limits of the mean product of two linear forms in the covariates. -/
lemma CovariateLimits.tendsto_form_mul (h : CovariateLimits w y H m) {u v : ℕ → J → ℝ}
    {u' v' : J → ℝ} (hu : Tendsto u atTop (𝓝 u')) (hv : Tendsto v atTop (𝓝 v')) :
    Tendsto (fun n ↦ fpMean fun i ↦ (u n ⬝ᵥ w n i) * (v n ⬝ᵥ w n i)) atTop
      (𝓝 (u' ⬝ᵥ (H *ᵥ v'))) := by
  have hu' := tendsto_pi_nhds.1 hu
  have hv' := tendsto_pi_nhds.1 hv
  have hlim : Tendsto (fun n ↦ ∑ j, u n j * ∑ k, v n k * fpMean fun i ↦ w n i j * w n i k) atTop
      (𝓝 (∑ j, u' j * ∑ k, v' k * H j k)) :=
    tendsto_finsetSum _ fun j _ ↦ (hu' j).mul
      (tendsto_finsetSum _ fun k _ ↦ (hv' k).mul (h.gram j k))
  have hval : ∑ j, u' j * ∑ k, v' k * H j k = u' ⬝ᵥ (H *ᵥ v') := by
    simp only [dotProduct, Matrix.mulVec, mul_comm (v' _)]
  rw [hval] at hlim
  refine hlim.congr fun n ↦ ?_
  have : ∀ i, (u n ⬝ᵥ w n i) * (v n ⬝ᵥ w n i) =
      ∑ j, u n j * ∑ k, v n k * (w n i j * w n i k) := fun i ↦ by
    simp only [dotProduct]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  simp only [this]
  rw [fpMean_sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [fpMean_sum_mul]

omit [Fintype G] [DecidableEq G] [DecidableEq J] in
/-- Limits of the mean product of a linear form in the covariates and an outcome. -/
lemma CovariateLimits.tendsto_form_mul_outcome (h : CovariateLimits w y H m) (g : G)
    {u : ℕ → J → ℝ} {u' : J → ℝ} (hu : Tendsto u atTop (𝓝 u')) :
    Tendsto (fun n ↦ fpMean fun i ↦ (u n ⬝ᵥ w n i) * y g n i) atTop (𝓝 (u' ⬝ᵥ m g)) := by
  have hu' := tendsto_pi_nhds.1 hu
  have hlim : Tendsto (fun n ↦ ∑ j, u n j * fpMean fun i ↦ w n i j * y g n i) atTop
      (𝓝 (∑ j, u' j * m g j)) :=
    tendsto_finsetSum _ fun j _ ↦ (hu' j).mul (h.cross g j)
  refine hlim.congr fun n ↦ ?_
  have : ∀ i, (u n ⬝ᵥ w n i) * y g n i = ∑ j, u n j * (w n i j * y g n i) := fun i ↦ by
    simp only [dotProduct, Finset.sum_mul, mul_assoc]
  simp only [this]
  rw [fpMean_sum_mul]

omit [Fintype G] [DecidableEq G] [DecidableEq J] [DecidableEq D] [∀ n, Fintype (ι n)] in
lemma factorRows_dotProduct (g : G) (n : ℕ) (i : ι n) (v : D → ℝ) :
    factorRows C w g n i ⬝ᵥ v = ((C g n)ᵀ *ᵥ v) ⬝ᵥ w n i := by
  rw [factorRows, Matrix.mulVec_transpose, dotProduct_comm, Matrix.dotProduct_mulVec]

omit [Fintype G] [DecidableEq G] [DecidableEq J] [DecidableEq D] in
/-- The limiting second moment matrix of the covariates is positive semidefinite. -/
lemma CovariateLimits.dotProduct_mulVec_nonneg (h : CovariateLimits w y H m) (v : J → ℝ) :
    0 ≤ v ⬝ᵥ (H *ᵥ v) := by
  refine ge_of_tendsto' (h.tendsto_form_mul (tendsto_const_nhds (x := v))
    (tendsto_const_nhds (x := v))) fun n ↦ ?_
  rw [fpMean_def]
  exact div_nonneg (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _) (Nat.cast_nonneg _)

omit [Fintype G] [DecidableEq G] [DecidableEq D] in
/-- The limiting second moment matrix of the covariates is positive definite when it is
invertible. -/
lemma CovariateLimits.posDef (h : CovariateLimits w y H m) (hH : IsUnit H.det) : H.PosDef := by
  have hsymm : H.IsSymm := by
    ext j k
    refine tendsto_nhds_unique ((h.gram k j).congr fun n ↦ ?_) (h.gram j k)
    simp only [mul_comm]
  have hpsd : H.PosSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr hsymm) fun v ↦ by
      rw [star_trivial]; exact h.dotProduct_mulVec_nonneg v
  exact hpsd.posDef_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 hH)

omit [Fintype G] [DecidableEq G] [DecidableEq J] in
/-- The Gram matrix across arms is invertible when the limits `C' g` of the arm matrices together
separate coefficient vectors. -/
lemma isUnit_det_sum_factor [Fintype G] (hH : H.PosDef) (hp : ∀ g, 0 < p g)
    (hsep : ∀ v : D → ℝ, (∀ g, (C' g)ᵀ *ᵥ v = 0) → v = 0) :
    IsUnit (∑ g, p g • (C' g * H * (C' g)ᵀ)).det := by
  have hterm : ∀ g, (C' g * H * (C' g)ᵀ).PosSemidef := fun g ↦ by
    have := hH.posSemidef.mul_mul_conjTranspose_same (C' g)
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hpsd : (∑ g, p g • (C' g * H * (C' g)ᵀ)).PosSemidef :=
    Matrix.posSemidef_sum _ fun g _ ↦ (hterm g).smul (hp g).le
  have hquad : ∀ g v, v ⬝ᵥ ((C' g * H * (C' g)ᵀ) *ᵥ v) =
      ((C' g)ᵀ *ᵥ v) ⬝ᵥ (H *ᵥ ((C' g)ᵀ *ᵥ v)) := fun g v ↦ by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose]
  refine (Matrix.isUnit_iff_isUnit_det _).1 (hpsd.posDef_iff_isUnit.1 ?_)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hpsd.isHermitian fun v hv ↦ ?_
  rw [star_trivial, Matrix.sum_mulVec, dotProduct_sum]
  obtain ⟨g₀, hg₀⟩ : ∃ g, (C' g)ᵀ *ᵥ v ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hv (hsep v hcon)
  refine Finset.sum_pos' (fun g _ ↦ ?_) ⟨g₀, Finset.mem_univ _, ?_⟩
  · rw [Matrix.smul_mulVec, dotProduct_smul, hquad, smul_eq_mul]
    refine mul_nonneg (hp g).le ?_
    simpa using hH.posSemidef.dotProduct_mulVec_nonneg ((C' g)ᵀ *ᵥ v)
  · rw [Matrix.smul_mulVec, dotProduct_smul, hquad, smul_eq_mul]
    refine mul_pos (hp g₀) ?_
    simpa using hH.dotProduct_mulVec_pos hg₀

omit [Fintype G] [DecidableEq G] [DecidableEq D] [DecidableEq J] in
/-- The limiting score of arm `g`: the covariates against the limiting residual. -/
lemma CovariateLimits.tendsto_score (h : CovariateLimits w y H m)
    (hC : ∀ g, Tendsto (C g) atTop (𝓝 (C' g))) (β : D → ℝ) (g : G) (d : D) :
    Tendsto (fun n ↦ fpMean fun i ↦ factorRows C w g n i d *
      (y g n i - factorRows C w g n i ⬝ᵥ β)) atTop
      (𝓝 ((C' g *ᵥ (m g - H *ᵥ ((C' g)ᵀ *ᵥ β))) d)) := by
  have hrow : Tendsto (fun n ↦ C g n d) atTop (𝓝 (C' g d)) := tendsto_pi_nhds.1 (hC g) d
  have hCβ : Tendsto (fun n ↦ (C g n)ᵀ *ᵥ β) atTop (𝓝 ((C' g)ᵀ *ᵥ β)) :=
    ((continuous_id.matrix_transpose.matrix_mulVec continuous_const).tendsto (C' g)).comp (hC g)
  have hlim := (h.tendsto_form_mul_outcome g hrow).sub (h.tendsto_form_mul hrow hCβ)
  have hval : C' g d ⬝ᵥ m g - C' g d ⬝ᵥ (H *ᵥ ((C' g)ᵀ *ᵥ β)) =
      (C' g *ᵥ (m g - H *ᵥ ((C' g)ᵀ *ᵥ β))) d := by
    rw [Matrix.mulVec_sub]; rfl
  rw [hval] at hlim
  refine hlim.congr fun n ↦ ?_
  rw [← fpMean_sub]
  congr 1
  ext i
  rw [factorRows_dotProduct]
  change _ = (C g n d ⬝ᵥ w n i) * _
  ring

omit [DecidableEq G] in
/-- **The limit conditions for a covariate-adjusted regression.** The regression with rows
`C g n *ᵥ w n i` satisfies `RandomizedOLSLimits` when the arm matrices converge, the limiting
second moments `H` of the covariates are invertible, the limiting arm matrices separate
coefficient vectors, and `β` solves the limiting normal equations. -/
theorem CovariateLimits.randomizedOLSLimits (h : CovariateLimits w y H m) (hH : IsUnit H.det)
    (hC : ∀ g, Tendsto (C g) atTop (𝓝 (C' g))) (hp : ∀ g, 0 < p g)
    (hsep : ∀ v : D → ℝ, (∀ g, (C' g)ᵀ *ᵥ v = 0) → v = 0)
    (hβ : ∑ g, p g • (C' g *ᵥ (m g - H *ᵥ ((C' g)ᵀ *ᵥ β))) = 0) :
    RandomizedOLSLimits (factorRows C w) y p (fun g ↦ C' g * H * (C' g)ᵀ) β where
  bound_f := by
    obtain ⟨K, hK⟩ := h.bound_w
    have hbd : ∀ g, ∃ B, ∀ n, ‖C g n‖ ≤ B := fun g ↦ by
      obtain ⟨B, hB⟩ := (hC g).norm.bddAbove_range
      exact ⟨B, fun n ↦ hB ⟨n, rfl⟩⟩
    choose B hB using hbd
    refine ⟨∑ g, |B g| ^ 4 * ((Fintype.card J : ℝ) + 1) ^ 3 * (Fintype.card J * |K|),
      fun g n d ↦ ?_⟩
    have hpt : ∀ i, factorRows C w g n i d ^ 4 ≤
        |B g| ^ 4 * ((Fintype.card J : ℝ) + 1) ^ 3 * ∑ j, w n i j ^ 4 := fun i ↦ by
      have h1 : |factorRows C w g n i d| ≤ |B g| * rowSize (w n) (fun _ ↦ 0) i := by
        have h2 := abs_dotProduct_le (w n) (fun _ ↦ 0) i (C g n d)
        rw [dotProduct_comm] at h2
        refine h2.trans ?_
        gcongr
        · exact rowSize_nonneg _ _ _
        · exact ((norm_le_pi_norm (C g n) d).trans (hB g n)).trans (le_abs_self _)
      calc factorRows C w g n i d ^ 4 = |factorRows C w g n i d| ^ 4 :=
            (Even.pow_abs (by decide) _).symm
        _ ≤ (|B g| * rowSize (w n) (fun _ ↦ 0) i) ^ 4 := by gcongr
        _ = |B g| ^ 4 * rowSize (w n) (fun _ ↦ 0) i ^ 4 := by ring
        _ ≤ |B g| ^ 4 * (((Fintype.card J : ℝ) + 1) ^ 3 * (0 ^ 4 + ∑ j, w n i j ^ 4)) := by
            gcongr
            exact rowSize_pow_four_le (w n) (fun _ ↦ 0) i
        _ = _ := by ring
    refine (fpMean_mono hpt).trans ?_
    have e := fun (c : ℝ) (q : ι n → ℝ) ↦ fpMean_smul c q
    simp only [Pi.smul_def, smul_eq_mul] at e
    rw [e]
    have h3 : fpMean (fun i ↦ ∑ j, w n i j ^ 4) ≤ Fintype.card J * |K| := by
      have := fpMean_sum_mul (Finset.univ : Finset J) (fun _ ↦ 1) fun j i ↦ w n i j ^ 4
      simp only [one_mul] at this
      rw [this]
      refine (Finset.sum_le_sum fun j _ ↦ (hK n j).trans (le_abs_self K)).trans ?_
      simp
    calc _ ≤ |B g| ^ 4 * ((Fintype.card J : ℝ) + 1) ^ 3 * (Fintype.card J * |K|) := by gcongr
      _ ≤ _ := Finset.single_le_sum
        (f := fun g ↦ |B g| ^ 4 * ((Fintype.card J : ℝ) + 1) ^ 3 * (Fintype.card J * |K|))
        (fun g _ ↦ by positivity) (Finset.mem_univ g)
  bound_y := h.bound_y
  gram g d d' := by
    have hrow : ∀ d, Tendsto (fun n ↦ C g n d) atTop (𝓝 (C' g d)) :=
      fun d ↦ tendsto_pi_nhds.1 (hC g) d
    have hlim := h.tendsto_form_mul (hrow d) (hrow d')
    have hval : C' g d ⬝ᵥ (H *ᵥ C' g d') = (C' g * H * (C' g)ᵀ) d d' := by
      rw [Matrix.mul_assoc, Matrix.mul_apply_eq_vecMul, Matrix.vecMul, dotProduct]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec]
    rw [hval] at hlim
    exact hlim
  isUnit := isUnit_det_sum_factor (h.posDef hH) hp hsep
  normal := ⟨_, fun g d ↦ h.tendsto_score hC β g d, fun d ↦ by
    have := congrFun hβ d
    simpa [Finset.sum_apply] using this⟩

end ExperimentLib.Statistics.Regression
