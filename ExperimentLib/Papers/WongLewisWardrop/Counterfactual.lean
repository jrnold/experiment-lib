/-
Wong, Lewis & Wardrop, "Efficient Computation of Linear Model Treatment Effects in an
Experimentation Platform" (arXiv:1910.01305v2), Sections 3 and 5.4: counterfactual scoring.

The paper's "four fundamental equations" (Definitions 1) are

  (1) `ΔM = M(X = 1, W) − M(X = 0, W)`,   (2) `Δŷ = ΔM β̂`,
  (3) `ATÊ = n⁻¹ 1ᵀ Δŷ`,                 (4) `Var(ATÊ) = K Cov(β̂) Kᵀ` with `K = n⁻¹ 1ᵀ ΔM`,

and the conditional effect for a group `g` replaces `n⁻¹ 1` by `S = |g|⁻¹ 1(u ∈ g)`.

* `deltaM`, `deltaScore`, `sel`, `cateHat`, `ateHat`, `colMeans`, `teVar`: the definitions.
* `deltaScore_eq_sub`: `Δŷ` is the difference of the two counterfactual scores.
* `cateHat_eq_colMeans` (§5.4): `CATÊ(g) = (Sᵀ ΔM) β̂`, so the aggregate needs only the column
  means of `ΔM` over `g`, not the vector `Δŷ`; `ateHat_eq_cateHat_univ`: the ATE is the CATE of
  the group of all users.
* `Var_dot`, `Var_cateHat`, `Var_ateHat` (Eq. (4)): for a random coefficient vector with finite
  second moments on any probability space and a fixed `ΔM`, `Var(K β̂) = K Cov(β̂) Kᵀ` exactly;
  `E_cateHat` is the mean.
* Additive model `y = α + Xβ₁ + Wβ₂` (`addM`), with a block `W` of covariates: `ΔM = [0 1 0]`,
  `CATÊ(g) = β̂₁` for every nonempty group, and the variance is `Var(β̂₁)`.
* Interaction model `y = α + Xβ₁ + Wβ₂ + (X·W)β₃` (`intM`), with a block `W`: `ΔM = [0 1 0 W]`,
  the column means over `g` are `[0 1 0 W̄_g]`, `CATÊ(g) = β̂₁ + W̄_g β̂₃`, and
  `Var = Var(β̂₁) + W̄_g Cov(β̂₃) W̄_gᵀ + 2 W̄_g Cov(β̂₃, β̂₁)` (`Var_cateHat_int`). With one
  covariate, the case §3.1 displays, this is `Var(β̂₁) + w̄² Var(β̂₃) + 2 w̄ Cov(β̂₁, β̂₃)`
  (`teVar_int`, `Var_ateHat_int`).
* `printedVarInt`: §3.1 prints the cross term as `2 W̄² Cov(β̂₃, β̂₁)`. `printedVarInt_eq_iff`: it
  agrees with the variance iff `W̄ = 0`, `W̄ = 1` or the covariance is zero.
  `printed_var_counterexample`: with `β̂₃ = −β̂₁` and `W̄ = 2` the variance is `1` and the printed
  expression is `−3`.
-/
module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FinCases

@[expose] public section

open scoped BigOperators
open Finset Matrix
open MeasureTheory ProbabilityTheory

namespace ExperimentLib
namespace WongLewisWardrop

noncomputable section

set_option linter.unusedSectionVars false

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-! ### Definitions 1: the four fundamental equations -/

/-- Eq. (1): `ΔM = M^Treatment − M^Control`. -/
def deltaM (Mtr Mco : Matrix ι κ ℝ) : Matrix ι κ ℝ := Mtr - Mco

/-- Eq. (2): `Δŷ = ΔM β̂`. -/
def deltaScore (ΔM : Matrix ι κ ℝ) (β : κ → ℝ) : ι → ℝ := ΔM *ᵥ β

/-- Eq. (2) is the difference of the two counterfactual scores `M^Treatment β̂ − M^Control β̂`. -/
theorem deltaScore_eq_sub (Mtr Mco : Matrix ι κ ℝ) (β : κ → ℝ) :
    deltaScore (deltaM Mtr Mco) β = Mtr *ᵥ β - Mco *ᵥ β :=
  Matrix.sub_mulVec Mtr Mco β

/-- §3.1: the aggregation vector `S = |g|⁻¹ 1(u ∈ g)` of a group `g` of users. -/
def sel (g : Finset ι) : ι → ℝ := fun i => if i ∈ g then 1 / (g.card : ℝ) else 0

/-- §3.1: `CATÊ(g) = Sᵀ Δŷ`. -/
def cateHat (ΔM : Matrix ι κ ℝ) (β : κ → ℝ) (g : Finset ι) : ℝ := sel g ⬝ᵥ deltaScore ΔM β

/-- Eq. (3): `ATÊ = n⁻¹ 1ᵀ Δŷ`. -/
def ateHat (ΔM : Matrix ι κ ℝ) (β : κ → ℝ) : ℝ :=
  1 / (Fintype.card ι : ℝ) * ∑ i, deltaScore ΔM β i

/-- `Sᵀ ΔM`, the column means of `ΔM` over the group `g`; for `g = univ` it is the paper's
`K = n⁻¹ 1ᵀ ΔM`. -/
def colMeans (ΔM : Matrix ι κ ℝ) (g : Finset ι) : κ → ℝ := sel g ᵥ* ΔM

/-- The mean of `a` over the group `g`. -/
def gavg (g : Finset ι) (a : ι → ℝ) : ℝ := 1 / (g.card : ℝ) * ∑ i ∈ g, a i

/-- Eq. (4), right-hand side: `K Σ Kᵀ`. -/
def teVar (K : κ → ℝ) (Sig : Matrix κ κ ℝ) : ℝ := K ⬝ᵥ Sig *ᵥ K

/-- Pairing with `S` is the group mean. -/
theorem sel_dotProduct (g : Finset ι) (a : ι → ℝ) : sel g ⬝ᵥ a = gavg g a := by
  unfold sel gavg dotProduct
  rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ g)]
  have h0 : ∑ i ∈ Finset.univ.filter (fun i => ¬ i ∈ g),
      (if i ∈ g then 1 / (g.card : ℝ) else 0) * a i = 0 :=
    Finset.sum_eq_zero fun i hi => by simp [(Finset.mem_filter.1 hi).2]
  rw [h0, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
  exact Finset.sum_congr rfl fun i hi => by simp [hi]

/-- §3.1: "filter the `Δy` vector to the users in the group, and then recompute an average". -/
theorem cateHat_eq_gavg (ΔM : Matrix ι κ ℝ) (β : κ → ℝ) (g : Finset ι) :
    cateHat ΔM β g = gavg g (deltaScore ΔM β) :=
  sel_dotProduct g _

/-- The column means, entrywise. -/
theorem colMeans_apply (ΔM : Matrix ι κ ℝ) (g : Finset ι) (k : κ) :
    colMeans ΔM g k = gavg g fun i => ΔM i k :=
  sel_dotProduct g fun i => ΔM i k

/-- **§5.4.** `CATÊ(g) = (Sᵀ ΔM) β̂`: the effect is the column means of `ΔM` over `g` times `β̂`,
so `Δŷ` need not be materialized. -/
theorem cateHat_eq_colMeans (ΔM : Matrix ι κ ℝ) (β : κ → ℝ) (g : Finset ι) :
    cateHat ΔM β g = colMeans ΔM g ⬝ᵥ β :=
  Matrix.dotProduct_mulVec (sel g) ΔM β

/-- **§3.1.** The ATE is the CATE computed over all users, `g = U`. -/
theorem ateHat_eq_cateHat_univ (ΔM : Matrix ι κ ℝ) (β : κ → ℝ) :
    ateHat ΔM β = cateHat ΔM β Finset.univ := by
  rw [cateHat_eq_gavg]
  rfl

/-- **Eq. (3) with `K`.** `ATÊ = K β̂` with `K = n⁻¹ 1ᵀ ΔM`. -/
theorem ateHat_eq_colMeans (ΔM : Matrix ι κ ℝ) (β : κ → ℝ) :
    ateHat ΔM β = colMeans ΔM Finset.univ ⬝ᵥ β := by
  rw [ateHat_eq_cateHat_univ, cateHat_eq_colMeans]

/-! ### Eq. (4): the variance of a linear functional of `β̂` -/

section Variance

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

/-- The covariance matrix `Cov(β̂)` of a random coefficient vector. -/
def covMat (b : Ω → κ → ℝ) : Matrix κ κ ℝ :=
  Matrix.of fun j k => cov[fun ω => b ω j, fun ω => b ω k; μ]

/-- `Cov(β̂)` is symmetric. -/
theorem covMat_symm (b : Ω → κ → ℝ) (j k : κ) : covMat μ b j k = covMat μ b k j :=
  covariance_comm _ _

/-- The diagonal of `Cov(β̂)` holds the variances. -/
theorem covMat_self {b : Ω → κ → ℝ} (hb : ∀ k, MemLp (fun ω => b ω k) 2 μ) (k : κ) :
    covMat μ b k k = Var[fun ω => b ω k; μ] :=
  covariance_self (hb k).aestronglyMeasurable.aemeasurable

/-- `E[K β̂] = K E[β̂]` for a fixed `K`. -/
theorem E_dot (K : κ → ℝ) {b : Ω → κ → ℝ} (hb : ∀ k, Integrable (fun ω => b ω k) μ) :
    ∫ ω, K ⬝ᵥ b ω ∂μ = K ⬝ᵥ fun k => ∫ ω, b ω k ∂μ := by
  unfold dotProduct
  rw [integral_finsetSum _ fun k _ => (hb k).const_mul (K k)]
  exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _

/-- **Eq. (4).** `Var(K β̂) = K Cov(β̂) Kᵀ` for a fixed `K` and a coefficient vector with finite
second moments. -/
theorem Var_dot [IsProbabilityMeasure μ] (K : κ → ℝ) {b : Ω → κ → ℝ}
    (hb : ∀ k, MemLp (fun ω => b ω k) 2 μ) :
    Var[fun ω => K ⬝ᵥ b ω; μ] = teVar K (covMat μ b) := by
  have hm : ∀ k, MemLp (fun ω => K k * b ω k) 2 μ := fun k => (hb k).const_mul _
  have hs : AEMeasurable (fun ω => ∑ k, K k * b ω k) μ :=
    (memLp_finsetSum _ fun k _ => hm k).aestronglyMeasurable.aemeasurable
  change Var[fun ω => ∑ k, K k * b ω k; μ] = _
  rw [← covariance_self hs, covariance_fun_sum_fun_sum hm hm]
  unfold teVar dotProduct mulVec dotProduct
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [covariance_const_mul_left, covariance_const_mul_right]
  simp only [covMat, Matrix.of_apply]
  ring

/-- The mean of `CATÊ(g)` for a fixed `ΔM`. -/
theorem E_cateHat (ΔM : Matrix ι κ ℝ) {b : Ω → κ → ℝ}
    (hb : ∀ k, Integrable (fun ω => b ω k) μ) (g : Finset ι) :
    ∫ ω, cateHat ΔM (b ω) g ∂μ = colMeans ΔM g ⬝ᵥ fun k => ∫ ω, b ω k ∂μ := by
  simp only [cateHat_eq_colMeans]
  exact E_dot μ _ hb

/-- **§3.1.** `Var(CATÊ(g)) = (Sᵀ ΔM) Cov(β̂) (Sᵀ ΔM)ᵀ` for a fixed `ΔM`. -/
theorem Var_cateHat [IsProbabilityMeasure μ] (ΔM : Matrix ι κ ℝ) {b : Ω → κ → ℝ}
    (hb : ∀ k, MemLp (fun ω => b ω k) 2 μ) (g : Finset ι) :
    Var[fun ω => cateHat ΔM (b ω) g; μ] = teVar (colMeans ΔM g) (covMat μ b) := by
  simp only [cateHat_eq_colMeans]
  exact Var_dot μ _ hb

/-- **Eq. (4).** `Var(ATÊ) = K Cov(β̂) Kᵀ` with `K = n⁻¹ 1ᵀ ΔM`, for a fixed `ΔM`. -/
theorem Var_ateHat [IsProbabilityMeasure μ] (ΔM : Matrix ι κ ℝ) {b : Ω → κ → ℝ}
    (hb : ∀ k, MemLp (fun ω => b ω k) 2 μ) :
    Var[fun ω => ateHat ΔM (b ω); μ] = teVar (colMeans ΔM Finset.univ) (covMat μ b) := by
  simp only [ateHat_eq_cateHat_univ]
  exact Var_cateHat μ ΔM hb Finset.univ

end Variance

/-! ### §3 and §5.4: the additive model `y = α + Xβ₁ + Wβ₂` -/

variable {q : Type*} [Fintype q]

/-- The group mean of a constant. -/
theorem gavg_const {g : Finset ι} (hg : g.Nonempty) (c : ℝ) : gavg g (fun _ => c) = c := by
  have : (g.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 hg)
  unfold gavg
  rw [Finset.sum_const, nsmul_eq_mul]
  field_simp

/-- The model matrix `[1 X W]` with a block `W` of covariates. Column `inl 0` is the intercept,
`inl 1` the treatment and `inr j` the covariate `j`. -/
def addM (x : ι → ℝ) (W : Matrix ι q ℝ) : Matrix ι (Fin 2 ⊕ q) ℝ :=
  Matrix.of fun i => Sum.elim ![1, x i] (W i)

/-- **§5.4.** In the additive model `ΔM = [0 1 0]`. -/
theorem deltaM_add (W : Matrix ι q ℝ) :
    deltaM (addM (fun _ => 1) W) (addM (fun _ => 0) W)
      = Matrix.of fun _ => Sum.elim ![0, 1] fun _ => 0 := by
  ext i k
  rcases k with k | j
  · fin_cases k <;> simp [deltaM, addM]
  · simp [deltaM, addM]

/-- **§5.4.** The column means of `ΔM` in the additive model are `[0 1 0]`, for any nonempty
group. -/
theorem colMeans_add (W : Matrix ι q ℝ) {g : Finset ι} (hg : g.Nonempty) :
    colMeans (deltaM (addM (fun _ => 1) W) (addM (fun _ => 0) W)) g
      = Sum.elim ![0, 1] fun _ => 0 := by
  funext k
  rw [colMeans_apply, deltaM_add]
  exact gavg_const hg _

/-- **§3.** In the additive model the effect of every nonempty group is `β̂₁`. -/
theorem cateHat_add (W : Matrix ι q ℝ) (β : Fin 2 ⊕ q → ℝ) {g : Finset ι} (hg : g.Nonempty) :
    cateHat (deltaM (addM (fun _ => 1) W) (addM (fun _ => 0) W)) β g = β (.inl 1) := by
  rw [cateHat_eq_colMeans, colMeans_add W hg]
  simp [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]

/-- **§3.** In the additive model `ATÊ = β̂₁`. -/
theorem ateHat_add [Nonempty ι] (W : Matrix ι q ℝ) (β : Fin 2 ⊕ q → ℝ) :
    ateHat (deltaM (addM (fun _ => 1) W) (addM (fun _ => 0) W)) β = β (.inl 1) := by
  rw [ateHat_eq_cateHat_univ]
  exact cateHat_add W β Finset.univ_nonempty

/-- **§3.** In the additive model `Var(ATÊ) = Var(β̂₁)`. It needs no moment condition, because the
estimate is the coefficient itself. -/
theorem Var_ateHat_add [Nonempty ι] {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (W : Matrix ι q ℝ) (b : Ω → Fin 2 ⊕ q → ℝ) :
    Var[fun ω => ateHat (deltaM (addM (fun _ => 1) W) (addM (fun _ => 0) W)) (b ω); μ]
      = Var[fun ω => b ω (.inl 1); μ] := by
  simp only [ateHat_add]

/-! ### §3.1 and §5.4: the interaction model `y = α + Xβ₁ + Wβ₂ + (X·W)β₃` -/

/-- The model matrix `[1 X W (X·W)]` with a block `W` of covariates. Columns `inl` are those of
`addM`, and `inr j` is the interaction of the treatment with covariate `j`. -/
def intM (x : ι → ℝ) (W : Matrix ι q ℝ) : Matrix ι ((Fin 2 ⊕ q) ⊕ q) ℝ :=
  Matrix.of fun i => Sum.elim (Sum.elim ![1, x i] (W i)) fun j => x i * W i j

/-- **§3.1.** `M^Treatment = [1 1 W W]`, `M^Control = [1 0 W 0]` and `ΔM = [0 1 0 W]`. -/
theorem deltaM_int (W : Matrix ι q ℝ) :
    deltaM (intM (fun _ => 1) W) (intM (fun _ => 0) W)
      = Matrix.of fun i => Sum.elim (Sum.elim ![0, 1] fun _ => 0) (W i) := by
  ext i k
  rcases k with (k | j) | j
  · fin_cases k <;> simp [deltaM, intM]
  · simp [deltaM, intM]
  · simp [deltaM, intM]

/-- **§5.4.** The column means of `ΔM_g` in the interaction model are `[0 1 0 W̄_g]`. -/
theorem colMeans_int (W : Matrix ι q ℝ) {g : Finset ι} (hg : g.Nonempty) :
    colMeans (deltaM (intM (fun _ => 1) W) (intM (fun _ => 0) W)) g
      = Sum.elim (Sum.elim ![0, 1] fun _ => 0) fun j => gavg g fun i => W i j := by
  funext k
  rw [colMeans_apply, deltaM_int]
  rcases k with k | j
  · exact gavg_const hg _
  · rfl

/-- **§3.1.** `CATÊ(g) = β̂₁ + W̄_g β̂₃`. -/
theorem cateHat_int (W : Matrix ι q ℝ) (β : (Fin 2 ⊕ q) ⊕ q → ℝ) {g : Finset ι}
    (hg : g.Nonempty) :
    cateHat (deltaM (intM (fun _ => 1) W) (intM (fun _ => 0) W)) β g
      = β (.inl (.inl 1)) + ∑ j, (gavg g fun i => W i j) * β (.inr j) := by
  rw [cateHat_eq_colMeans, colMeans_int W hg]
  simp [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]

/-- **§3.1.** `ATÊ = β̂₁ + (n⁻¹ ∑ wᵢ) β̂₃`. -/
theorem ateHat_int [Nonempty ι] (W : Matrix ι q ℝ) (β : (Fin 2 ⊕ q) ⊕ q → ℝ) :
    ateHat (deltaM (intM (fun _ => 1) W) (intM (fun _ => 0) W)) β
      = β (.inl (.inl 1)) + ∑ j, (gavg Finset.univ fun i => W i j) * β (.inr j) := by
  rw [ateHat_eq_cateHat_univ]
  exact cateHat_int W β Finset.univ_nonempty

/-- **§3.1, corrected.** `[0 1 0 m] Σ [0 1 0 m]ᵀ = Σ₁₁ + m² Σ₃₃ + 2 m Σ₁₃` for symmetric `Σ`. -/
theorem teVar_int (m : ℝ) (Sig : Matrix (Fin 4) (Fin 4) ℝ) (hS : Sig 3 1 = Sig 1 3) :
    teVar ![0, 1, 0, m] Sig = Sig 1 1 + m ^ 2 * Sig 3 3 + 2 * m * Sig 1 3 := by
  simp [teVar, dotProduct, mulVec, Fin.sum_univ_four, hS]
  ring

/-- **§3.1, corrected, for a block of covariates.**
`Var(CATÊ(g)) = Var(β̂₁) + W̄_g Cov(β̂₃) W̄_gᵀ + 2 W̄_g Cov(β̂₃, β̂₁)`. -/
theorem Var_cateHat_int {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : Matrix ι q ℝ) {b : Ω → (Fin 2 ⊕ q) ⊕ q → ℝ} (hb : ∀ k, MemLp (fun ω => b ω k) 2 μ)
    {g : Finset ι} (hg : g.Nonempty) :
    Var[fun ω => cateHat (deltaM (intM (fun _ => 1) W) (intM (fun _ => 0) W)) (b ω) g; μ]
      = Var[fun ω => b ω (.inl (.inl 1)); μ]
        + ∑ j, ∑ k, (gavg g fun i => W i j) * (gavg g fun i => W i k)
            * cov[fun ω => b ω (.inr j), fun ω => b ω (.inr k); μ]
        + 2 * ∑ j, (gavg g fun i => W i j)
            * cov[fun ω => b ω (.inl (.inl 1)), fun ω => b ω (.inr j); μ] := by
  rw [Var_cateHat μ _ hb, colMeans_int W hg, ← covMat_self μ hb]
  have hc : ∀ j, covMat μ b (.inr j) (.inl (.inl 1)) = covMat μ b (.inl (.inl 1)) (.inr j) :=
    fun j => covMat_symm μ b _ _
  have h2 : ∀ j k, cov[fun ω => b ω (.inr j), fun ω => b ω (.inr k); μ]
      = covMat μ b (.inr j) (.inr k) := fun _ _ => rfl
  have h1 : ∀ j, cov[fun ω => b ω (.inl (.inl 1)), fun ω => b ω (.inr j); μ]
      = covMat μ b (.inl (.inl 1)) (.inr j) := fun _ => rfl
  simp only [h1, h2]
  simp only [teVar, dotProduct, mulVec, Fintype.sum_sum_type, Fin.sum_univ_two, Sum.elim_inl,
    Sum.elim_inr, hc, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, mul_zero, one_mul,
    mul_one, zero_add, add_zero, Finset.sum_const_zero, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  have e1 : ∀ j k, (gavg g fun i => W i j) * (covMat μ b (.inr j) (.inr k)
      * gavg g fun i => W i k) = (gavg g fun i => W i j) * (gavg g fun i => W i k)
        * covMat μ b (.inr j) (.inr k) := fun _ _ => by ring
  have e2 : ∀ j, covMat μ b (.inl (.inl 1)) (.inr j) * (gavg g fun i => W i j)
      = (gavg g fun i => W i j) * covMat μ b (.inl (.inl 1)) (.inr j) := fun _ => mul_comm _ _
  simp only [e1, e2, ← Finset.mul_sum]
  ring

/-- **§3.1, corrected.** With one covariate `w`, the case the paper displays,
`Var(ATÊ) = Var(β̂₁) + w̄² Var(β̂₃) + 2 w̄ Cov(β̂₁, β̂₃)`. -/
theorem Var_ateHat_int [Nonempty ι] {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (w : ι → ℝ) {b : Ω → (Fin 2 ⊕ Unit) ⊕ Unit → ℝ}
    (hb : ∀ k, MemLp (fun ω => b ω k) 2 μ) :
    Var[fun ω => ateHat (deltaM (intM (fun _ => 1) (Matrix.of fun i _ => w i))
        (intM (fun _ => 0) (Matrix.of fun i _ => w i))) (b ω); μ]
      = Var[fun ω => b ω (.inl (.inl 1)); μ]
        + gavg Finset.univ w ^ 2 * Var[fun ω => b ω (.inr ()); μ]
        + 2 * gavg Finset.univ w
          * cov[fun ω => b ω (.inl (.inl 1)), fun ω => b ω (.inr ()); μ] := by
  simp only [ateHat_eq_cateHat_univ]
  rw [Var_cateHat_int μ _ hb Finset.univ_nonempty]
  simp only [Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit, Matrix.of_apply]
  rw [covariance_self (hb _).aestronglyMeasurable.aemeasurable]
  ring

/-- The variance §3.1 prints: `Var(β̂₁) + m² Var(β̂₃) + 2 m² Cov(β̂₃, β̂₁)` with `m = n⁻¹ ∑ wᵢ`. -/
def printedVarInt (m : ℝ) (Sig : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  Sig 1 1 + m ^ 2 * Sig 3 3 + 2 * m ^ 2 * Sig 3 1

/-- The printed variance agrees with `K Σ Kᵀ` iff `m = 0`, `m = 1` or `Σ₁₃ = 0`. -/
theorem printedVarInt_eq_iff (m : ℝ) (Sig : Matrix (Fin 4) (Fin 4) ℝ) (hS : Sig 3 1 = Sig 1 3) :
    printedVarInt m Sig = teVar ![0, 1, 0, m] Sig ↔ m = 0 ∨ m = 1 ∨ Sig 1 3 = 0 := by
  rw [teVar_int m Sig hS, printedVarInt, hS]
  constructor
  · intro h
    have h' : m * ((m - 1) * Sig 1 3) = 0 := by linarith
    rcases mul_eq_zero.1 h' with h0 | h1
    · exact Or.inl h0
    · rcases mul_eq_zero.1 h1 with h2 | h3
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inr (Or.inr h3)
  · rintro (h | h | h) <;> rw [h] <;> ring

/-- The fair coin on `Bool`. -/
def coin : Measure Bool :=
  (2 : ENNReal)⁻¹ • Measure.dirac true + (2 : ENNReal)⁻¹ • Measure.dirac false

/-- The fair coin is a probability measure. -/
instance isProbabilityMeasure_coin : IsProbabilityMeasure coin :=
  ⟨by simp [coin, ENNReal.inv_two_add_inv_two]⟩

/-- An expectation under the fair coin is the average of the two values. -/
theorem integral_coin (f : Bool → ℝ) : ∫ ω, f ω ∂coin = 1 / 2 * f true + 1 / 2 * f false := by
  have hd : ∀ b, Integrable f ((2 : ENNReal)⁻¹ • Measure.dirac b) := fun b =>
    (integrable_dirac (by simp)).smul_measure (by simp)
  unfold coin
  rw [integral_add_measure (hd _) (hd _), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp

/-- The coefficient vector of the counterexample: `β̂₁ = ±1`, `β̂₃ = −β̂₁`. -/
def coinCoef (ω : Bool) : Fin 4 → ℝ := if ω then ![0, 1, 0, -1] else ![0, -1, 0, 1]

/-- **§3.1 counterexample.** On a fair coin let `β̂₁ = ±1` and `β̂₃ = −β̂₁`, and let `W̄ = 2`.
Then `K β̂ = −β̂₁` has variance `1`, and the printed expression is `1 + 4 − 8 = −3`. -/
theorem printed_var_counterexample :
    Var[fun ω => ![0, 1, 0, 2] ⬝ᵥ coinCoef ω; coin] = 1 ∧
      teVar ![0, 1, 0, 2] (covMat coin coinCoef) = 1 ∧
      printedVarInt 2 (covMat coin coinCoef) = -3 := by
  have hL : ∀ k, MemLp (fun ω => coinCoef ω k) 2 coin := fun k => MemLp.of_discrete
  have hC : ∀ j k, covMat coin coinCoef j k
      = 1 / 2 * (coinCoef true j * coinCoef true k) + 1 / 2 * (coinCoef false j * coinCoef false k)
        - (1 / 2 * coinCoef true j + 1 / 2 * coinCoef false j)
          * (1 / 2 * coinCoef true k + 1 / 2 * coinCoef false k) := fun j k => by
    simp only [covMat, Matrix.of_apply, covariance_eq_sub (hL j) (hL k), integral_coin,
      Pi.mul_apply]
  have hV : teVar ![0, 1, 0, 2] (covMat coin coinCoef) = 1 := by
    rw [teVar_int _ _ (covMat_symm coin coinCoef 3 1), hC, hC, hC]
    simp [coinCoef]
    norm_num
  refine ⟨?_, hV, ?_⟩
  · rw [Var_dot coin _ hL, hV]
  · rw [printedVarInt, hC, hC, hC]
    simp [coinCoef]
    norm_num

end

end WongLewisWardrop
end ExperimentLib
