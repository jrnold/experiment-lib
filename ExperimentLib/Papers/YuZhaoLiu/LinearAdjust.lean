module

public import ExperimentLib.Papers.YuZhaoLiu.Splitting
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Theorem 4: variance-optimal linear adjustment

Yu, Zhao, and Liu (2026), Section 4.1, Theorem 4. Under Bernoulli randomization and
neighborhood interference, the variance of the linearly adjusted estimator
`τ̂*^LR(β) = n⁻¹ ∑ᵢ ω_{*,i} (Yᵢ − Xᵢᵀβ)` is a quadratic in `β`,
`Var τ̂* − 2 n⁻² bᵀβ + n⁻² βᵀ M β`, with `M = XᵀX/(r₁r₀)` for the direct effect and
`M = XᵀAAᵀX/(r₁r₀)` for the indirect effect. Its unique minimizer is `M⁻¹ b`, the paper's
display, and the minimum is at most `Var τ̂*` (no harm).

## Main definitions

* `lrEst`: `τ̂*^LR(β)`. `adjMat`: the matrix `A`. `bDir`, `bInd`: the vectors `∑ᵢ {…}` of
  Theorem 4. `betaDir`, `betaInd`: the displayed coefficients.

## Main results

* `quad_complete`: completing the square for a symmetric invertible `M`.
* `var_lrEst`: the variance of `τ̂*^LR(β)` for any weights with mean zero.
* `E_dirTerm_mul_dirTerm`, `E_omegaInd_mul`: the weight covariances under Bernoulli randomization.
* `var_lrEst_dir`, `var_lrEst_ind`: the quadratic forms.
* `theorem_4_dir`, `theorem_4_ind`: **Theorem 4**.
-/

@[expose] public section

open scoped BigOperators Matrix
open Finset Matrix Causalean.Experimentation.DesignBased ExperimentLib.Statistics.DesignBased

namespace ExperimentLib.YuZhaoLiu

variable {U : Type*} [Fintype U] [DecidableEq U] (g : InNbhd U) {d : ℕ}

/-! ### Quadratic minimization -/

/-- **Completing the square.** For [a symmetric](hyp:hM) [invertible](hyp:hdet) matrix `M`,
[`βᵀMβ − 2 bᵀβ = (β − β*)ᵀ M (β − β*) − β*ᵀ b`](goal) with `β* = M⁻¹ b`. -/
theorem quad_complete (M : Matrix (Fin d) (Fin d) ℝ) (hM : Mᵀ = M) (hdet : IsUnit M.det)
    (b β : Fin d → ℝ) :
    β ⬝ᵥ (M *ᵥ β) - 2 * (b ⬝ᵥ β)
      = (β - M⁻¹ *ᵥ b) ⬝ᵥ (M *ᵥ (β - M⁻¹ *ᵥ b)) - (M⁻¹ *ᵥ b) ⬝ᵥ b := by
  set βs := M⁻¹ *ᵥ b
  have hMb : M *ᵥ βs = b := by
    simp only [βs, mulVec_mulVec, mul_nonsing_inv M hdet, one_mulVec]
  have hsym : βs ⬝ᵥ (M *ᵥ β) = b ⬝ᵥ β := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hM, hMb]
  rw [mulVec_sub, hMb, sub_dotProduct, dotProduct_sub, dotProduct_sub, hsym,
    dotProduct_comm β b]
  ring

/-- **Unique minimizer of a quadratic.** If `f β = V₀ − 2c bᵀβ + c βᵀMβ` with [`c > 0`](hyp:hc),
[`M` symmetric](hyp:hM), [invertible](hyp:hdet) and [positive definite](hyp:hpos), then
[`f β = f β* + c (β − β*)ᵀM(β − β*)`](goal) with `β* = M⁻¹ b`; so `β*` is the unique
minimizer. -/
theorem quad_eq_min_add (M : Matrix (Fin d) (Fin d) ℝ) (hM : Mᵀ = M) (hdet : IsUnit M.det)
    (b : Fin d → ℝ) (V₀ c : ℝ) (β : Fin d → ℝ) :
    V₀ - 2 * c * (b ⬝ᵥ β) + c * (β ⬝ᵥ (M *ᵥ β))
      = (V₀ - 2 * c * (b ⬝ᵥ (M⁻¹ *ᵥ b)) + c * ((M⁻¹ *ᵥ b) ⬝ᵥ (M *ᵥ (M⁻¹ *ᵥ b))))
        + c * ((β - M⁻¹ *ᵥ b) ⬝ᵥ (M *ᵥ (β - M⁻¹ *ᵥ b))) := by
  have h1 := quad_complete M hM hdet b β
  have h2 := quad_complete M hM hdet b (M⁻¹ *ᵥ b)
  rw [sub_self, zero_dotProduct] at h2
  linear_combination c * h1 - c * h2

/-! ### The variance of a linearly adjusted estimator -/

/-- The [linearly adjusted estimator](goal) `τ̂*^LR(β) = n⁻¹ ∑ᵢ ω_{*,i} (Yᵢ − Xᵢᵀβ)`, for
[covariates](hyp:X) and [a coefficient vector](hyp:β). -/
noncomputable def lrEst (D : FiniteDesign (U → Bool)) (y : U → (U → Bool) → ℝ)
    (X : Matrix U (Fin d) ℝ) (est : Estimand) (β : Fin d → ℝ) (z : U → Bool) : ℝ :=
  (Fintype.card U : ℝ)⁻¹ * ∑ i, omega g D est i z * (y i z - X i ⬝ᵥ β)

omit [DecidableEq U] in
/-- **Variance of a linearly adjusted weighted sum.** For [weights with mean zero](hyp:hw),
[`Var{c ∑ᵢ wᵢ (Yᵢ − Xᵢᵀβ)} = Var(c ∑ᵢ wᵢ Yᵢ) − 2c² bᵀβ + c² βᵀ(XᵀΓX)β`](goal), with
`b = ∑ᵢ ∑ⱼ E(wᵢ wⱼ Yᵢ) Xⱼ` and `Γᵢⱼ = E(wᵢ wⱼ)`. -/
theorem var_lrEst {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω) (w Y : U → Ω → ℝ)
    (hw : ∀ i, D.E (w i) = 0) (X : Matrix U (Fin d) ℝ) (c : ℝ) (β : Fin d → ℝ) :
    D.Var (fun z => c * ∑ i, w i z * (Y i z - X i ⬝ᵥ β))
      = D.Var (fun z => c * ∑ i, w i z * Y i z)
        - 2 * c ^ 2 * ((∑ i, ∑ j, D.E (fun z => w i z * w j z * Y i z) • X j) ⬝ᵥ β)
        + c ^ 2 * (β ⬝ᵥ ((Xᵀ * Matrix.of (fun i j => D.E (fun z => w i z * w j z)) * X) *ᵥ β)) := by
  set A : Ω → ℝ := fun z => c * ∑ i, w i z * Y i z
  set L : Ω → ℝ := fun z => c * ∑ i, w i z * (X i ⬝ᵥ β)
  have hF : ∀ z, c * ∑ i, w i z * (Y i z - X i ⬝ᵥ β) = A z - L z := fun z => by
    simp only [A, L, mul_sub, sum_sub_distrib]
  have hEL : D.E L = 0 := by
    simp only [L, FiniteDesign.E_const_mul, FiniteDesign.E_sum, FiniteDesign.E_mul_const, hw,
      zero_mul, sum_const_zero, mul_zero]
  rw [D.Var_congr hF, FiniteDesign.Var_sub, FiniteDesign.Var_eq D L,
    FiniteDesign.Cov_eq, hEL]
  have hAL : D.E (fun z => A z * L z)
      = c ^ 2 * ∑ i, ∑ j, D.E (fun z => w i z * w j z * Y i z) * (X j ⬝ᵥ β) := by
    have : ∀ z, A z * L z
        = c ^ 2 * ∑ i, ∑ j, (w i z * w j z * Y i z) * (X j ⬝ᵥ β) := fun z => by
      simp only [A, L, mul_mul_mul_comm c _ c, sum_mul_sum]
      rw [sq]
      congr 1
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    rw [FiniteDesign.E_congr _ this, FiniteDesign.E_const_mul, FiniteDesign.E_sum]
    simp only [FiniteDesign.E_sum, FiniteDesign.E_mul_const]
  have hLL : D.E (fun z => L z ^ 2)
      = c ^ 2 * ∑ i, ∑ j, D.E (fun z => w i z * w j z) * ((X i ⬝ᵥ β) * (X j ⬝ᵥ β)) := by
    have : ∀ z, L z ^ 2
        = c ^ 2 * ∑ i, ∑ j, (w i z * w j z) * ((X i ⬝ᵥ β) * (X j ⬝ᵥ β)) := fun z => by
      simp only [L]
      rw [mul_pow, sq (∑ i, _), sum_mul_sum]
      congr 1
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    rw [FiniteDesign.E_congr _ this, FiniteDesign.E_const_mul, FiniteDesign.E_sum]
    simp only [FiniteDesign.E_sum, FiniteDesign.E_mul_const]
  have hb : (∑ i, ∑ j, D.E (fun z => w i z * w j z * Y i z) • X j) ⬝ᵥ β
      = ∑ i, ∑ j, D.E (fun z => w i z * w j z * Y i z) * (X j ⬝ᵥ β) := by
    simp only [sum_dotProduct, smul_dotProduct, smul_eq_mul]
  have hq : β ⬝ᵥ ((Xᵀ * Matrix.of (fun i j => D.E (fun z => w i z * w j z)) * X) *ᵥ β)
      = ∑ i, ∑ j, D.E (fun z => w i z * w j z) * ((X i ⬝ᵥ β) * (X j ⬝ᵥ β)) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    simp only [dotProduct, mulVec, Matrix.of_apply, mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring_nf
  rw [hAL, hLL, hb, hq]
  ring


/-! ### Minimizing the quadratic -/

/-- [`vᵀ(BᵀB)v = (Bv)ᵀ(Bv)`](goal). -/
theorem dotProduct_gram {m : Type*} [Fintype m] (B : Matrix m (Fin d) ℝ) (v : Fin d → ℝ) :
    v ⬝ᵥ ((Bᵀ * B) *ᵥ v) = (B *ᵥ v) ⬝ᵥ (B *ᵥ v) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- [A Gram matrix `k BᵀB` with `k > 0` and `BᵀB` nonsingular is positive definite](goal). -/
theorem gram_pos {m : Type*} [Fintype m] (B : Matrix m (Fin d) ℝ) (hB : (Bᵀ * B).det ≠ 0)
    {k : ℝ} (hk : 0 < k) {v : Fin d → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ ((k • (Bᵀ * B)) *ᵥ v) := by
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_gram]
  refine mul_pos hk (lt_of_le_of_ne (sum_nonneg fun i _ => mul_self_nonneg _) (Ne.symm ?_))
  intro h0
  have hBv : B *ᵥ v = 0 := dotProduct_self_eq_zero.mp h0
  exact hv (eq_zero_of_mulVec_eq_zero hB (by rw [← mulVec_mulVec, hBv, mulVec_zero]))

/-- **The conclusions of Theorem 4 for any quadratic.** If [`f β = V₀ − 2c bᵀβ + c βᵀMβ`](hyp:hf)
with [`c > 0`](hyp:hc), [`M` symmetric](hyp:hM), [invertible](hyp:hdet) and
[positive definite](hyp:hpos), then [`β* = M⁻¹ b` minimizes `f`, uniquely, and
`f β* ≤ f 0`](goal). -/
theorem quad_min (f : (Fin d → ℝ) → ℝ) (M : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    (V₀ c : ℝ) (hc : 0 < c) (hM : Mᵀ = M) (hdet : IsUnit M.det)
    (hpos : ∀ v, v ≠ 0 → 0 < v ⬝ᵥ (M *ᵥ v))
    (hf : ∀ β, f β = V₀ - 2 * c * (b ⬝ᵥ β) + c * (β ⬝ᵥ (M *ᵥ β))) :
    (∀ β, f (M⁻¹ *ᵥ b) ≤ f β) ∧ (∀ β, f β = f (M⁻¹ *ᵥ b) → β = M⁻¹ *ᵥ b)
      ∧ f (M⁻¹ *ᵥ b) ≤ f 0 := by
  have key : ∀ β, f β = f (M⁻¹ *ᵥ b)
      + c * ((β - M⁻¹ *ᵥ b) ⬝ᵥ (M *ᵥ (β - M⁻¹ *ᵥ b))) := fun β => by
    rw [hf β, hf (M⁻¹ *ᵥ b)]; exact quad_eq_min_add M hM hdet b V₀ c β
  have hnn : ∀ v, 0 ≤ v ⬝ᵥ (M *ᵥ v) := fun v => by
    by_cases hv : v = 0
    · simp [hv]
    · exact (hpos v hv).le
  have hle : ∀ β, f (M⁻¹ *ᵥ b) ≤ f β := fun β => by
    rw [key β]; exact le_add_of_nonneg_right (mul_nonneg hc.le (hnn _))
  refine ⟨hle, fun β hβ => ?_, hle 0⟩
  by_contra hne
  have := hpos _ (sub_ne_zero.mpr hne)
  rw [key β] at hβ
  nlinarith

/-! ### Bernoulli randomization -/

section Bernoulli

variable (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)

/-- Under [Bernoulli(`r`)](hyp:r), [`P(Z_j = 1) = r`](goal). -/
theorem bern_Pr_true (j : U) : (bernUniform U r hr0.le hr1.le).Pr (fun z => z j = true) = r :=
  (bernUniform_E_eval r hr0.le hr1.le j (fun b => if b = true then (1 : ℝ) else 0)).trans
    (by simp)

/-- Under [Bernoulli(`r`)](hyp:r), [`P(Z_j = 0) = 1 − r`](goal). -/
theorem bern_Pr_false (j : U) :
    (bernUniform U r hr0.le hr1.le).Pr (fun z => z j = false) = 1 - r :=
  (bernUniform_E_eval r hr0.le hr1.le j (fun b => if b = false then (1 : ℝ) else 0)).trans
    (by simp)

/-- Under [Bernoulli(`r`)](hyp:r), [`E(ψ_i ψ_j) = 1(i = j)/(r(1 − r))`](goal). -/
theorem E_dirTerm_mul_dirTerm (i j : U) :
    (bernUniform U r hr0.le hr1.le).E
        (fun z => dirTerm (bernUniform U r hr0.le hr1.le) i z
          * dirTerm (bernUniform U r hr0.le hr1.le) j z)
      = if i = j then (r * (1 - r))⁻¹ else 0 := by
  have h1 : (1 - r) ≠ 0 := by linarith
  split_ifs with hij
  · subst hij
    have h : ∀ z, dirTerm (bernUniform U r hr0.le hr1.le) i z
          * dirTerm (bernUniform U r hr0.le hr1.le) i z
        = (fun b : Bool => ((if b then 1 else 0) / r - (if b then 0 else 1) / (1 - r)) ^ 2)
          (z i) := fun z => by
      simp only [dirTerm]
      rw [bern_Pr_true r hr0 hr1, bern_Pr_false r hr0 hr1]
      ring
    rw [FiniteDesign.E_congr _ h]
    refine (bernUniform_E_eval r hr0.le hr1.le i
      (fun b : Bool => ((if b then 1 else 0) / r - (if b then 0 else 1) / (1 - r)) ^ 2)).trans ?_
    simp only [ite_true, Bool.false_eq_true, ite_false]
    field_simp
    ring
  · have hd : Disjoint ({i} : Finset U) {j} := disjoint_singleton.mpr hij
    rw [indepBlocks_bern r hr0 hr1 hd _ _ (dirTerm_dependsOn _ i) (dirTerm_dependsOn _ j),
      E_dirTerm _ i (by rw [bern_Pr_true r hr0 hr1]; exact hr0)
        (by rw [bern_Pr_false r hr0 hr1]; linarith), zero_mul]

/-- The [adjacency matrix](goal) `A` as a `Matrix`. -/
def adjMat : Matrix U U ℝ := Matrix.of (adj g)

/-- Under [Bernoulli(`r`)](hyp:r), [the direct-effect weights have covariance matrix
`I/(r(1 − r))`](goal). -/
theorem gamma_dir :
    Matrix.of (fun i j => (bernUniform U r hr0.le hr1.le).E
        (fun z => omega g (bernUniform U r hr0.le hr1.le) .dir i z
          * omega g (bernUniform U r hr0.le hr1.le) .dir j z))
      = (r * (1 - r))⁻¹ • (1 : Matrix U U ℝ) := by
  ext i j
  simp only [Matrix.of_apply, omega, E_dirTerm_mul_dirTerm r hr0 hr1, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

/-- Under [Bernoulli(`r`)](hyp:r), [the indirect-effect weights have covariance matrix
`AAᵀ/(r(1 − r))`](goal). -/
theorem gamma_ind :
    Matrix.of (fun i j => (bernUniform U r hr0.le hr1.le).E
        (fun z => omega g (bernUniform U r hr0.le hr1.le) .ind i z
          * omega g (bernUniform U r hr0.le hr1.le) .ind j z))
      = (r * (1 - r))⁻¹ • (adjMat g * (adjMat g)ᵀ) := by
  ext i m
  have h : ∀ z, omega g (bernUniform U r hr0.le hr1.le) .ind i z
        * omega g (bernUniform U r hr0.le hr1.le) .ind m z
      = ∑ l, ∑ l', (adj g i l * adj g m l') * (dirTerm (bernUniform U r hr0.le hr1.le) l z
        * dirTerm (bernUniform U r hr0.le hr1.le) l' z) := fun z => by
    simp only [omega, sum_mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp only [Matrix.of_apply]
  rw [FiniteDesign.E_congr _ h, FiniteDesign.E_sum]
  simp only [FiniteDesign.E_sum, FiniteDesign.E_const_mul, E_dirTerm_mul_dirTerm r hr0 hr1,
    mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
  simp only [Matrix.smul_apply, Matrix.mul_apply, adjMat, Matrix.transpose_apply,
    Matrix.of_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

end Bernoulli

/-! ### Theorem 4 -/

/-- The [vector of Theorem 4 for the direct effect](goal):
`∑ᵢ {Xᵢ E(ω_{dir,i}² Yᵢ) + ∑ⱼ Aᵢⱼ Xⱼ E(ω_{dir,i} ω_{dir,j} Yᵢ)}`. -/
noncomputable def bDir (D : FiniteDesign (U → Bool)) (y : U → (U → Bool) → ℝ)
    (X : Matrix U (Fin d) ℝ) : Fin d → ℝ :=
  ∑ i, (D.E (fun z => omega g D .dir i z ^ 2 * y i z) • X i
    + ∑ j, (adj g i j * D.E (fun z => omega g D .dir i z * omega g D .dir j z * y i z)) • X j)

/-- The [vector of Theorem 4 for the indirect effect](goal):
`∑ᵢ {Xᵢ E(ω_{ind,i}² Yᵢ) + ∑ⱼ Ãᵢⱼ Xⱼ E(ω_{ind,i} ω_{ind,j} Yᵢ)}`. -/
noncomputable def bInd (D : FiniteDesign (U → Bool)) (y : U → (U → Bool) → ℝ)
    (X : Matrix U (Fin d) ℝ) : Fin d → ℝ :=
  ∑ i, (D.E (fun z => omega g D .ind i z ^ 2 * y i z) • X i
    + ∑ j, (adj2 g i j * D.E (fun z => omega g D .ind i z * omega g D .ind j z * y i z)) • X j)

omit [Fintype U] [DecidableEq U] in
/-- Dropping vanishing terms: if [`aᵢ = 0`](hyp:hai), [`aⱼ ∈ {0, 1}`](hyp:ha) and
[`eⱼ = 0` whenever `j ≠ i` and `aⱼ = 0`](hyp:he), then
[`∑ⱼ eⱼ Xⱼ = eᵢ Xᵢ + ∑ⱼ aⱼ eⱼ Xⱼ`](goal). -/
theorem sum_smul_reduce [Fintype U] [DecidableEq U] (X : Matrix U (Fin d) ℝ) (e a : U → ℝ)
    (i : U) (hai : a i = 0) (ha : ∀ j, a j = 0 ∨ a j = 1) (he : ∀ j, j ≠ i → a j = 0 → e j = 0) :
    ∑ j, e j • X j = e i • X i + ∑ j, (a j * e j) • X j := by
  have h : ∀ j, e j • X j = (if j = i then e j • X j else 0) + (a j * e j) • X j := by
    intro j
    by_cases hj : j = i
    · subst hj; simp [hai]
    · rcases ha j with h0 | h1
      · simp [hj, h0, he j hj h0]
      · simp [hj, h1]
  rw [sum_congr rfl fun j _ => h j, sum_add_distrib, sum_ite_eq' univ i,
    ite_eq_left_iff.mpr (fun h => absurd (mem_univ i) h)]

section Bernoulli

variable (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)

/-- Under [Assumption 1](hyp:hNIA) and [Bernoulli(`r`)](hyp:r), if [`M_i` and `O_{*,j}` are
disjoint](hyp:hd), then [`E(ω_{*,i} ω_{*,j} Yᵢ) = 0`](goal). -/
theorem E_omega_omega_y_eq_zero (y : U → (U → Bool) → ℝ) (hNIA : NIA g y) (est : Estimand)
    {i j : U} (hd : Disjoint (assignNbhd g i) (wSet g est j)) :
    (bernUniform U r hr0.le hr1.le).E (fun z => omega g (bernUniform U r hr0.le hr1.le) est i z
      * omega g (bernUniform U r hr0.le hr1.le) est j z * y i z) = 0 := by
  have hF : DependsOnBlock (assignNbhd g i)
      (fun z => omega g (bernUniform U r hr0.le hr1.le) est i z * y i z) := by
    intro z z' h
    simp only
    rw [omega_dependsOn g _ est i z z' fun l hl => h l (wSet_subset g est i hl),
      hNIA i z z' (h i (mem_insert_self i _)) fun l hl => h l (mem_insert_of_mem hl)]
  have hc : ∀ z, omega g (bernUniform U r hr0.le hr1.le) est i z
      * omega g (bernUniform U r hr0.le hr1.le) est j z * y i z
      = (omega g (bernUniform U r hr0.le hr1.le) est i z * y i z)
        * omega g (bernUniform U r hr0.le hr1.le) est j z := fun z => by ring
  rw [FiniteDesign.E_congr _ hc, indepBlocks_bern r hr0 hr1 hd _ _ hF (omega_dependsOn g _ est j),
    E_omega_eq_zero g _ est (positivity_bern g r hr0 hr1 est) j, mul_zero]

/-- The variance of `τ̂*^LR(β)` as a quadratic in `β`, for [any covariance matrix
`Γ`](hyp:hΓ) of the weights and [any reduction of the linear term](hyp:hb). -/
theorem var_lrEst_quad (y : U → (U → Bool) → ℝ) (X : Matrix U (Fin d) ℝ) (est : Estimand)
    (Γ : Matrix U U ℝ) (b : Fin d → ℝ)
    (hΓ : Matrix.of (fun i j => (bernUniform U r hr0.le hr1.le).E
        (fun z => omega g (bernUniform U r hr0.le hr1.le) est i z
          * omega g (bernUniform U r hr0.le hr1.le) est j z)) = Γ)
    (hb : ∑ i, ∑ j, (bernUniform U r hr0.le hr1.le).E
        (fun z => omega g (bernUniform U r hr0.le hr1.le) est i z
          * omega g (bernUniform U r hr0.le hr1.le) est j z * y i z) • X j = b)
    (β : Fin d → ℝ) :
    (bernUniform U r hr0.le hr1.le).Var (lrEst g (bernUniform U r hr0.le hr1.le) y X est β)
      = (bernUniform U r hr0.le hr1.le).Var (htEst g (bernUniform U r hr0.le hr1.le) y est)
        - 2 * ((Fintype.card U : ℝ)⁻¹ ^ 2) * (b ⬝ᵥ β)
        + (Fintype.card U : ℝ)⁻¹ ^ 2 * (β ⬝ᵥ ((Xᵀ * Γ * X) *ᵥ β)) := by
  have := var_lrEst (bernUniform U r hr0.le hr1.le) (omega g (bernUniform U r hr0.le hr1.le) est)
    y (E_omega_eq_zero g _ est (positivity_bern g r hr0 hr1 est)) X (Fintype.card U : ℝ)⁻¹ β
  rw [hΓ, hb] at this
  exact this

/-- [`τ̂*^LR(0) = τ̂*`](goal), so their variances agree. -/
theorem var_lrEst_zero (D : FiniteDesign (U → Bool)) (y : U → (U → Bool) → ℝ)
    (X : Matrix U (Fin d) ℝ) (est : Estimand) :
    D.Var (lrEst g D y X est 0) = D.Var (htEst g D y est) :=
  D.Var_congr fun z => by simp [lrEst, htEst]

/-- **Theorem 4, direct effect.** Under [Assumption 1](hyp:hNIA), [Bernoulli(`r`)](hyp:r)
randomization and [`XᵀX` nonsingular](hyp:hX), the coefficient
`β_dir^{ora-V} = (XᵀX/(r₁r₀))⁻¹ ∑ᵢ {Xᵢ E(ω_{dir,i}² Yᵢ) + ∑ⱼ Aᵢⱼ Xⱼ E(ω_{dir,i} ω_{dir,j} Yᵢ)}`
[minimizes `Var{τ̂_dir^LR(β)}` over `β ∈ ℝᵈ`, is the unique minimizer, and
`Var{τ̂_dir^LR(β_dir^{ora-V})} ≤ Var(τ̂_dir)`](goal). -/
theorem theorem_4_dir [Nonempty U] (y : U → (U → Bool) → ℝ) (hNIA : NIA g y)
    (X : Matrix U (Fin d) ℝ) (hX : (Xᵀ * X).det ≠ 0) :
    (∀ β, (bernUniform U r hr0.le hr1.le).Var (lrEst g (bernUniform U r hr0.le hr1.le) y X .dir
          (((r * (1 - r))⁻¹ • (Xᵀ * X))⁻¹ *ᵥ bDir g (bernUniform U r hr0.le hr1.le) y X))
        ≤ (bernUniform U r hr0.le hr1.le).Var
          (lrEst g (bernUniform U r hr0.le hr1.le) y X .dir β))
    ∧ (∀ β, (bernUniform U r hr0.le hr1.le).Var
          (lrEst g (bernUniform U r hr0.le hr1.le) y X .dir β)
        = (bernUniform U r hr0.le hr1.le).Var (lrEst g (bernUniform U r hr0.le hr1.le) y X .dir
          (((r * (1 - r))⁻¹ • (Xᵀ * X))⁻¹ *ᵥ bDir g (bernUniform U r hr0.le hr1.le) y X))
        → β = ((r * (1 - r))⁻¹ • (Xᵀ * X))⁻¹ *ᵥ bDir g (bernUniform U r hr0.le hr1.le) y X)
    ∧ (bernUniform U r hr0.le hr1.le).Var (lrEst g (bernUniform U r hr0.le hr1.le) y X .dir
          (((r * (1 - r))⁻¹ • (Xᵀ * X))⁻¹ *ᵥ bDir g (bernUniform U r hr0.le hr1.le) y X))
        ≤ (bernUniform U r hr0.le hr1.le).Var (htEst g (bernUniform U r hr0.le hr1.le) y .dir) := by
  have hk : 0 < (r * (1 - r))⁻¹ := inv_pos.mpr (mul_pos hr0 (by linarith))
  have hb : ∑ i, ∑ j, (bernUniform U r hr0.le hr1.le).E
        (fun z => omega g (bernUniform U r hr0.le hr1.le) .dir i z
          * omega g (bernUniform U r hr0.le hr1.le) .dir j z * y i z) • X j
      = bDir g (bernUniform U r hr0.le hr1.le) y X := by
    refine sum_congr rfl fun i _ => ?_
    rw [sum_smul_reduce X _ (adj g i) i (by simp [adj, g.irrefl i])
      (fun j => by unfold adj; split_ifs <;> simp)
      (fun j hji hj => E_omega_omega_y_eq_zero g r hr0 hr1 y hNIA .dir (by
        simp only [wSet, disjoint_singleton_right, assignNbhd, mem_insert, not_or]
        exact ⟨hji, fun h => by simp [adj, h] at hj⟩))]
    congr 2
    exact FiniteDesign.E_congr _ fun z => by ring
  have hΓ := gamma_dir g r hr0 hr1
  have hM : Xᵀ * ((r * (1 - r))⁻¹ • (1 : Matrix U U ℝ)) * X = (r * (1 - r))⁻¹ • (Xᵀ * X) := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  have hc : (0 : ℝ) < (Fintype.card U : ℝ)⁻¹ ^ 2 := by
    have : (0 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
    positivity
  have key := quad_min (fun β => (bernUniform U r hr0.le hr1.le).Var
      (lrEst g (bernUniform U r hr0.le hr1.le) y X .dir β)) ((r * (1 - r))⁻¹ • (Xᵀ * X))
    (bDir g (bernUniform U r hr0.le hr1.le) y X)
    ((bernUniform U r hr0.le hr1.le).Var (htEst g (bernUniform U r hr0.le hr1.le) y .dir))
    _ hc (by rw [transpose_smul, transpose_mul, transpose_transpose])
    (by rw [det_smul]; exact isUnit_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hk.ne') hX))
    (fun v hv => gram_pos X hX hk hv)
    (fun β => by rw [var_lrEst_quad g r hr0 hr1 y X .dir _ _ hΓ hb β, hM])
  refine ⟨key.1, key.2.1, ?_⟩
  have := key.2.2
  simp only [var_lrEst_zero] at this
  exact this

/-- **Theorem 4, indirect effect.** Under [Assumption 1](hyp:hNIA), [Bernoulli(`r`)](hyp:r)
randomization and [`XᵀAAᵀX` nonsingular](hyp:hX), the coefficient
`β_ind^{ora-V} = (XᵀAAᵀX/(r₁r₀))⁻¹ ∑ᵢ {Xᵢ E(ω_{ind,i}² Yᵢ) + ∑ⱼ Ãᵢⱼ Xⱼ E(ω_{ind,i} ω_{ind,j} Yᵢ)}`
[minimizes `Var{τ̂_ind^LR(β)}` over `β ∈ ℝᵈ`, is the unique minimizer, and
`Var{τ̂_ind^LR(β_ind^{ora-V})} ≤ Var(τ̂_ind)`](goal). -/
theorem theorem_4_ind [Nonempty U] (y : U → (U → Bool) → ℝ) (hNIA : NIA g y)
    (X : Matrix U (Fin d) ℝ) (hX : (Xᵀ * adjMat g * (adjMat g)ᵀ * X).det ≠ 0) :
    (∀ β, (bernUniform U r hr0.le hr1.le).Var (lrEst g (bernUniform U r hr0.le hr1.le) y X .ind
          (((r * (1 - r))⁻¹ • (Xᵀ * adjMat g * (adjMat g)ᵀ * X))⁻¹
            *ᵥ bInd g (bernUniform U r hr0.le hr1.le) y X))
        ≤ (bernUniform U r hr0.le hr1.le).Var
          (lrEst g (bernUniform U r hr0.le hr1.le) y X .ind β))
    ∧ (∀ β, (bernUniform U r hr0.le hr1.le).Var
          (lrEst g (bernUniform U r hr0.le hr1.le) y X .ind β)
        = (bernUniform U r hr0.le hr1.le).Var (lrEst g (bernUniform U r hr0.le hr1.le) y X .ind
          (((r * (1 - r))⁻¹ • (Xᵀ * adjMat g * (adjMat g)ᵀ * X))⁻¹
            *ᵥ bInd g (bernUniform U r hr0.le hr1.le) y X))
        → β = ((r * (1 - r))⁻¹ • (Xᵀ * adjMat g * (adjMat g)ᵀ * X))⁻¹
            *ᵥ bInd g (bernUniform U r hr0.le hr1.le) y X)
    ∧ (bernUniform U r hr0.le hr1.le).Var (lrEst g (bernUniform U r hr0.le hr1.le) y X .ind
          (((r * (1 - r))⁻¹ • (Xᵀ * adjMat g * (adjMat g)ᵀ * X))⁻¹
            *ᵥ bInd g (bernUniform U r hr0.le hr1.le) y X))
        ≤ (bernUniform U r hr0.le hr1.le).Var (htEst g (bernUniform U r hr0.le hr1.le) y .ind) := by
  have hk : 0 < (r * (1 - r))⁻¹ := inv_pos.mpr (mul_pos hr0 (by linarith))
  have hgram : Xᵀ * adjMat g * (adjMat g)ᵀ * X = ((adjMat g)ᵀ * X)ᵀ * ((adjMat g)ᵀ * X) := by
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  have hb : ∑ i, ∑ j, (bernUniform U r hr0.le hr1.le).E
        (fun z => omega g (bernUniform U r hr0.le hr1.le) .ind i z
          * omega g (bernUniform U r hr0.le hr1.le) .ind j z * y i z) • X j
      = bInd g (bernUniform U r hr0.le hr1.le) y X := by
    refine sum_congr rfl fun i _ => ?_
    rw [sum_smul_reduce X _ (adj2 g i) i (by simp [adj2, secondNbhd])
      (fun j => by unfold adj2; split_ifs <;> simp)
      (fun j hji hj => E_omega_omega_y_eq_zero g r hr0 hr1 y hNIA .ind (by
        have hj' : j ∉ secondNbhd g i := fun h => by simp [adj2, h] at hj
        simp only [secondNbhd, mem_filter, mem_univ, true_and, not_and, not_not] at hj'
        exact (hj' hji).mono_right (subset_insert j (g.N j))))]
    congr 2
    exact FiniteDesign.E_congr _ fun z => by ring
  have hΓ := gamma_ind g r hr0 hr1
  have hM : Xᵀ * ((r * (1 - r))⁻¹ • (adjMat g * (adjMat g)ᵀ)) * X
      = (r * (1 - r))⁻¹ • (Xᵀ * adjMat g * (adjMat g)ᵀ * X) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc Xᵀ (adjMat g)]
  have hc : (0 : ℝ) < (Fintype.card U : ℝ)⁻¹ ^ 2 := by
    have : (0 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
    positivity
  have key := quad_min (fun β => (bernUniform U r hr0.le hr1.le).Var
      (lrEst g (bernUniform U r hr0.le hr1.le) y X .ind β))
    ((r * (1 - r))⁻¹ • (Xᵀ * adjMat g * (adjMat g)ᵀ * X))
    (bInd g (bernUniform U r hr0.le hr1.le) y X)
    ((bernUniform U r hr0.le hr1.le).Var (htEst g (bernUniform U r hr0.le hr1.le) y .ind))
    _ hc (by rw [transpose_smul, hgram, transpose_mul, transpose_transpose])
    (by rw [det_smul]; exact isUnit_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hk.ne') hX))
    (fun v hv => by rw [hgram]; exact gram_pos _ (hgram ▸ hX) hk hv)
    (fun β => by rw [var_lrEst_quad g r hr0 hr1 y X .ind _ _ hΓ hb β, hM])
  refine ⟨key.1, key.2.1, ?_⟩
  have := key.2.2
  simp only [var_lrEst_zero] at this
  exact this

end Bernoulli

end ExperimentLib.YuZhaoLiu
