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
* `Var_dot`, `Var_cateHat`, `Var_ateHat` (Eq. (4)): for a random coefficient vector on a finite
  probability space and a fixed `ΔM`, `Var(K β̂) = K Cov(β̂) Kᵀ` exactly; `E_cateHat` is the mean.
* Additive model `y = α + Xβ₁ + Wβ₂` (`addM`): `ΔM = [0 1 0]`, `CATÊ(g) = β̂₁` for every nonempty
  group, and the variance is `Var(β̂₁)`.
* Interaction model `y = α + Xβ₁ + Wβ₂ + (X·W)β₃` (`intM`): `ΔM = [0 1 0 W]`, the column means
  over `g` are `[0 1 0 W̄_g]`, `CATÊ(g) = β̂₁ + W̄_g β̂₃`, and
  `Var = Var(β̂₁) + W̄_g² Var(β̂₃) + 2 W̄_g Cov(β̂₁, β̂₃)` (`teVar_int`, `Var_cateHat_int`).
* `printedVarInt`: §3.1 prints the cross term as `2 W̄² Cov(β̂₃, β̂₁)`. `printedVarInt_eq_iff`: it
  agrees with the variance iff `W̄ = 0`, `W̄ = 1` or the covariance is zero.
  `printed_var_counterexample`: with `β̂₃ = −β̂₁` and `W̄ = 2` the variance is `1` and the printed
  expression is `−3`.
-/
module

public import Causalean.Stat.FiniteDesign.DesignCore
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
open Causalean.Experimentation.DesignBased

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

variable {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω)

/-- The covariance matrix `Cov(β̂)` of a random coefficient vector on a finite probability
space. -/
def covMat (b : Ω → κ → ℝ) : Matrix κ κ ℝ :=
  Matrix.of fun j k => D.Cov (fun ω => b ω j) (fun ω => b ω k)

/-- `Cov(β̂)` is symmetric. -/
theorem covMat_symm (b : Ω → κ → ℝ) (j k : κ) : covMat D b j k = covMat D b k j :=
  D.Cov_comm _ _

/-- `E[K β̂] = K E[β̂]` for a fixed `K`. -/
theorem E_dot (K : κ → ℝ) (b : Ω → κ → ℝ) :
    D.E (fun ω => K ⬝ᵥ b ω) = K ⬝ᵥ fun k => D.E fun ω => b ω k := by
  unfold dotProduct
  rw [D.E_sum]
  exact Finset.sum_congr rfl fun k _ => D.E_const_mul _ _

/-- **Eq. (4).** `Var(K β̂) = K Cov(β̂) Kᵀ` for a fixed `K`. -/
theorem Var_dot (K : κ → ℝ) (b : Ω → κ → ℝ) :
    D.Var (fun ω => K ⬝ᵥ b ω) = teVar K (covMat D b) := by
  have h := D.Var_linear_comb Finset.univ K (fun k ω => b ω k)
  unfold teVar dotProduct mulVec dotProduct
  rw [show (fun ω => ∑ k, K k * b ω k) = fun z => ∑ i, K i * (fun k ω => b ω k) i z from rfl, h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by simp only [covMat, Matrix.of_apply]; ring

/-- The mean of `CATÊ(g)` for a fixed `ΔM`. -/
theorem E_cateHat (ΔM : Matrix ι κ ℝ) (b : Ω → κ → ℝ) (g : Finset ι) :
    D.E (fun ω => cateHat ΔM (b ω) g) = colMeans ΔM g ⬝ᵥ fun k => D.E fun ω => b ω k := by
  simp only [cateHat_eq_colMeans]
  exact E_dot D _ b

/-- **§3.1.** `Var(CATÊ(g)) = (Sᵀ ΔM) Cov(β̂) (Sᵀ ΔM)ᵀ` for a fixed `ΔM`. -/
theorem Var_cateHat (ΔM : Matrix ι κ ℝ) (b : Ω → κ → ℝ) (g : Finset ι) :
    D.Var (fun ω => cateHat ΔM (b ω) g) = teVar (colMeans ΔM g) (covMat D b) := by
  simp only [cateHat_eq_colMeans]
  exact Var_dot D _ b

/-- **Eq. (4).** `Var(ATÊ) = K Cov(β̂) Kᵀ` with `K = n⁻¹ 1ᵀ ΔM`, for a fixed `ΔM`. -/
theorem Var_ateHat (ΔM : Matrix ι κ ℝ) (b : Ω → κ → ℝ) :
    D.Var (fun ω => ateHat ΔM (b ω)) = teVar (colMeans ΔM Finset.univ) (covMat D b) := by
  simp only [ateHat_eq_cateHat_univ]
  exact Var_cateHat D ΔM b Finset.univ

end Variance

/-! ### §3 and §5.4: the additive model `y = α + Xβ₁ + Wβ₂` -/

/-- The model matrix `[1 X W]` with one covariate. -/
def addM (x w : ι → ℝ) : Matrix ι (Fin 3) ℝ := Matrix.of fun i => ![1, x i, w i]

/-- **§5.4.** In the additive model `ΔM = [0 1 0]`. -/
theorem deltaM_add (w : ι → ℝ) :
    deltaM (addM (fun _ => 1) w) (addM (fun _ => 0) w) = Matrix.of fun _ => ![0, 1, 0] := by
  ext i k
  fin_cases k <;> simp [deltaM, addM]

/-- The group mean of a constant. -/
theorem gavg_const {g : Finset ι} (hg : g.Nonempty) (c : ℝ) : gavg g (fun _ => c) = c := by
  have : (g.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 hg)
  unfold gavg
  rw [Finset.sum_const, nsmul_eq_mul]
  field_simp

/-- **§5.4.** The column means of `ΔM` in the additive model are `[0 1 0]`, for any nonempty
group. -/
theorem colMeans_add {g : Finset ι} (hg : g.Nonempty) :
    colMeans (Matrix.of fun _ : ι => ![(0 : ℝ), 1, 0]) g = ![0, 1, 0] := by
  funext k
  rw [colMeans_apply]
  fin_cases k <;> simpa using gavg_const hg _

/-- **§3.** In the additive model the effect of every nonempty group is `β̂₁`. -/
theorem cateHat_add (w : ι → ℝ) (β : Fin 3 → ℝ) {g : Finset ι} (hg : g.Nonempty) :
    cateHat (deltaM (addM (fun _ => 1) w) (addM (fun _ => 0) w)) β g = β 1 := by
  rw [cateHat_eq_colMeans, deltaM_add, colMeans_add hg]
  simp [dotProduct, Fin.sum_univ_three]

/-- **§3.** In the additive model `ATÊ = β̂₁`. -/
theorem ateHat_add [Nonempty ι] (w : ι → ℝ) (β : Fin 3 → ℝ) :
    ateHat (deltaM (addM (fun _ => 1) w) (addM (fun _ => 0) w)) β = β 1 := by
  rw [ateHat_eq_cateHat_univ]
  exact cateHat_add w β Finset.univ_nonempty

/-- `[0 1 0] Σ [0 1 0]ᵀ = Σ₁₁`. -/
theorem teVar_add (Sig : Matrix (Fin 3) (Fin 3) ℝ) : teVar ![0, 1, 0] Sig = Sig 1 1 := by
  simp [teVar, dotProduct, mulVec, Fin.sum_univ_three]

/-- **§3.** In the additive model `Var(ATÊ) = Var(β̂₁)`. -/
theorem Var_ateHat_add [Nonempty ι] {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω) (w : ι → ℝ)
    (b : Ω → Fin 3 → ℝ) :
    D.Var (fun ω => ateHat (deltaM (addM (fun _ => 1) w) (addM (fun _ => 0) w)) (b ω))
      = D.Var fun ω => b ω 1 := by
  rw [Var_ateHat, deltaM_add, colMeans_add Finset.univ_nonempty, teVar_add]
  exact D.Cov_self _

/-! ### §3.1 and §5.4: the interaction model `y = α + Xβ₁ + Wβ₂ + (X·W)β₃` -/

/-- The model matrix `[1 X W (X·W)]` with one covariate. -/
def intM (x w : ι → ℝ) : Matrix ι (Fin 4) ℝ := Matrix.of fun i => ![1, x i, w i, x i * w i]

/-- **§3.1.** `M^Treatment = [1 1 W W]`, `M^Control = [1 0 W 0]` and `ΔM = [0 1 0 W]`. -/
theorem deltaM_int (w : ι → ℝ) :
    deltaM (intM (fun _ => 1) w) (intM (fun _ => 0) w) = Matrix.of fun i => ![0, 1, 0, w i] := by
  ext i k
  fin_cases k <;> simp [deltaM, intM]

/-- **§5.4.** The column means of `ΔM_g` in the interaction model are `[0 1 0 W̄_g]`. -/
theorem colMeans_int (w : ι → ℝ) {g : Finset ι} (hg : g.Nonempty) :
    colMeans (Matrix.of fun i => ![0, 1, 0, w i]) g = ![0, 1, 0, gavg g w] := by
  funext k
  rw [colMeans_apply]
  fin_cases k
  · simpa using gavg_const hg 0
  · simpa using gavg_const hg 1
  · simpa using gavg_const hg 0
  · simp

/-- **§3.1.** `CATÊ(g) = β̂₁ + W̄_g β̂₃`. -/
theorem cateHat_int (w : ι → ℝ) (β : Fin 4 → ℝ) {g : Finset ι} (hg : g.Nonempty) :
    cateHat (deltaM (intM (fun _ => 1) w) (intM (fun _ => 0) w)) β g = β 1 + gavg g w * β 3 := by
  rw [cateHat_eq_colMeans, deltaM_int, colMeans_int w hg]
  simp [dotProduct, Fin.sum_univ_four]

/-- **§3.1.** `ATÊ = β̂₁ + (n⁻¹ ∑ wᵢ) β̂₃`. -/
theorem ateHat_int [Nonempty ι] (w : ι → ℝ) (β : Fin 4 → ℝ) :
    ateHat (deltaM (intM (fun _ => 1) w) (intM (fun _ => 0) w)) β
      = β 1 + gavg Finset.univ w * β 3 := by
  rw [ateHat_eq_cateHat_univ]
  exact cateHat_int w β Finset.univ_nonempty

/-- **§3.1, corrected.** `[0 1 0 m] Σ [0 1 0 m]ᵀ = Σ₁₁ + m² Σ₃₃ + 2 m Σ₁₃` for symmetric `Σ`. -/
theorem teVar_int (m : ℝ) (Sig : Matrix (Fin 4) (Fin 4) ℝ) (hS : Sig 3 1 = Sig 1 3) :
    teVar ![0, 1, 0, m] Sig = Sig 1 1 + m ^ 2 * Sig 3 3 + 2 * m * Sig 1 3 := by
  simp [teVar, dotProduct, mulVec, Fin.sum_univ_four, hS]
  ring

/-- **§3.1, corrected.** `Var(CATÊ(g)) = Var(β̂₁) + W̄_g² Var(β̂₃) + 2 W̄_g Cov(β̂₁, β̂₃)`. -/
theorem Var_cateHat_int {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω) (w : ι → ℝ)
    (b : Ω → Fin 4 → ℝ) {g : Finset ι} (hg : g.Nonempty) :
    D.Var (fun ω => cateHat (deltaM (intM (fun _ => 1) w) (intM (fun _ => 0) w)) (b ω) g)
      = D.Var (fun ω => b ω 1) + gavg g w ^ 2 * D.Var (fun ω => b ω 3)
        + 2 * gavg g w * D.Cov (fun ω => b ω 1) (fun ω => b ω 3) := by
  rw [Var_cateHat, deltaM_int, colMeans_int w hg, teVar_int _ _ (covMat_symm D b 3 1)]
  simp only [covMat, Matrix.of_apply, D.Cov_self]

/-- **§3.1, corrected.** `Var(ATÊ) = Var(β̂₁) + w̄² Var(β̂₃) + 2 w̄ Cov(β̂₁, β̂₃)`. -/
theorem Var_ateHat_int [Nonempty ι] {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω) (w : ι → ℝ)
    (b : Ω → Fin 4 → ℝ) :
    D.Var (fun ω => ateHat (deltaM (intM (fun _ => 1) w) (intM (fun _ => 0) w)) (b ω))
      = D.Var (fun ω => b ω 1) + gavg Finset.univ w ^ 2 * D.Var (fun ω => b ω 3)
        + 2 * gavg Finset.univ w * D.Cov (fun ω => b ω 1) (fun ω => b ω 3) := by
  simp only [ateHat_eq_cateHat_univ]
  exact Var_cateHat_int D w b Finset.univ_nonempty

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
def coin : FiniteDesign Bool where
  p := fun _ => 1 / 2
  p_nonneg := fun _ => by norm_num
  p_sum := by rw [Fintype.sum_bool]; norm_num

/-- The coefficient vector of the counterexample: `β̂₁ = ±1`, `β̂₃ = −β̂₁`. -/
def coinCoef (ω : Bool) : Fin 4 → ℝ := if ω then ![0, 1, 0, -1] else ![0, -1, 0, 1]

/-- **§3.1 counterexample.** On a fair coin let `β̂₁ = ±1` and `β̂₃ = −β̂₁`, and let `W̄ = 2`.
Then `K β̂ = −β̂₁` has variance `1`, and the printed expression is `1 + 4 − 8 = −3`. -/
theorem printed_var_counterexample :
    coin.Var (fun ω => ![0, 1, 0, 2] ⬝ᵥ coinCoef ω) = 1 ∧
      teVar ![0, 1, 0, 2] (covMat coin coinCoef) = 1 ∧
      printedVarInt 2 (covMat coin coinCoef) = -3 := by
  have hE : ∀ f : Bool → ℝ, coin.E f = 1 / 2 * f true + 1 / 2 * f false := fun f => by
    simp [FiniteDesign.E, coin]
  have hC : ∀ j k, covMat coin coinCoef j k
      = 1 / 2 * coinCoef true j * coinCoef true k + 1 / 2 * coinCoef false j * coinCoef false k
        - (1 / 2 * coinCoef true j + 1 / 2 * coinCoef false j)
          * (1 / 2 * coinCoef true k + 1 / 2 * coinCoef false k) := fun j k => by
    simp only [covMat, Matrix.of_apply, FiniteDesign.Cov_eq, hE]
    ring
  have hV : teVar ![0, 1, 0, 2] (covMat coin coinCoef) = 1 := by
    rw [teVar_int _ _ (covMat_symm coin coinCoef 3 1), hC, hC, hC]
    simp [coinCoef]
    norm_num
  refine ⟨?_, hV, ?_⟩
  · rw [Var_dot, hV]
  · rw [printedVarInt, hC, hC, hC]
    simp [coinCoef]
    norm_num

end

end WongLewisWardrop
end ExperimentLib
