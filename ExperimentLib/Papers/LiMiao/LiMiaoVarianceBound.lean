module

public import ExperimentLib.Core.Probability.Hoeffding
public import ExperimentLib.Papers.LiMiao.LiMiaoRate
public import ExperimentLib.Papers.LiMiao.LiMiaoVarianceLimits

/-!
# Li, Deng, Wang & Miao: the variance of the variance estimators

The degree bounds behind Theorems 5 and 6 of arXiv:2505.20780v2, and the two limits at the scale
`n / max_b d₂(b)` under the paper's own assumptions. See `docs/notes/dyadic-proof-check.md`
(sections 8.4 and 8.5).

The paper bounds `Var(n σ̂²)` covariance by covariance (v1, proof of Theorem 5). Here each arm of
the estimator is a sum over centres `i` of
`x_i (a_i (∑_{j≠i} x_j M_ij)² + ∑_{j≠i} x_j B_ij)` (`starForm`), where `x` marks the units in that
arm. Changing one unit's assignment changes it by at most a constant times `L_b |N_u(b)|`
(`abs_starForm_sub_le`), with `L_b` a bound on the degrees in arm `b`, and the Efron–Stein
inequality sums the squares.

## Main definitions

* `maxDeg`: the maximum counterfactual degree `d_∞(b)` (Definition 1).
* `varBalance`: the left side of Assumption 5, `max_b {d_∞(b) d₂(b)^{-1/2}} n^{-1/2}`.
* `corrDegScale`: the corrected scale `n / max_b d₂(b)`.

## Main results

* `Var_le_sum_sq_of_coord`: `Var f ≤ ∑_u c_u²` when changing coordinate `u` changes `f` by at most
  `c_u`.
* `var_varHat_le`, `var_varHatAdj_le`: with probabilities in `[c, 1 − c]`, outcomes bounded by `K`,
  and degrees in arm `b` at most `L_b`,
  `Var(σ̂²(Δ)) ≤ (128 K⁴/(c⁸ n³)) ∑_b (2 L_b + Δ)² d₂(b)`, and the same for `σ̂²` with `Δ = 0`.
* `tendsto_Pr_varHat_dev_ge_of_balance`: Theorem 5 at the scale `n / max_b d₂(b)`.
* `varHatAdj_mono`, `tendsto_Pr_varHatAdj_le_var_sub_of_balance`: Theorem 6 up to
  `o_p(max_b d₂(b)/n)`, for every `Δ ≥ max_b d_∞(b)`. Since `σ̂²(Δ)` is nondecreasing in `Δ` on
  every assignment, no upper bound on `Δ` is needed; v1's proof assumes one.
* `tendsto_Pr_varHat_le_var_sub_of_nonneg`: the same for the unadjusted estimator when all pair
  effects are nonnegative (Section 4).
-/

@[expose] public section

open scoped BigOperators
open Finset Filter Topology
open Causalean.Experimentation.DesignBased

namespace ExperimentLib
namespace Dyadic

/-! ### Efron–Stein with bounded coordinate changes -/

/-- **Variance from bounded coordinate changes.** Under a [product design](hyp:D), if [changing
coordinate `u` alone changes `f` by at most `c u`](hyp:h), then [`Var f ≤ ∑_u c_u²`](goal). -/
theorem Var_le_sum_sq_of_coord {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (D : ∀ i, FiniteDesign (α i)) (f : (∀ i, α i) → ℝ) (c : ι → ℝ)
    (h : ∀ u (w w' : ∀ i, α i), (∀ i, i ≠ u → w i = w' i) → |f w - f w'| ≤ c u) :
    (prodDesign D).Var f ≤ ∑ u, c u ^ 2 := by
  refine (efronStein D f).trans (Finset.sum_le_sum fun u _ => ?_)
  have h1 : ∀ w, (f w - intOut D {u} f w) ^ 2 ≤ c u ^ 2 := fun w => by
    have hv : ∀ v, |f w - f (mergeOn {u} v w)| ≤ c u := fun v => h u _ _ fun i hi => by
      simp [mergeOn, hi]
    have e1 : (prodDesign D).E (fun v => c u - (f w - f (mergeOn {u} v w)))
        = c u - (f w - intOut D {u} f w) := by
      unfold intOut
      rw [FiniteDesign.E_sub, FiniteDesign.E_sub, FiniteDesign.E_const, FiniteDesign.E_const]
    have e2 : (prodDesign D).E (fun v => c u + (f w - f (mergeOn {u} v w)))
        = c u + (f w - intOut D {u} f w) := by
      unfold intOut
      rw [FiniteDesign.E_add, FiniteDesign.E_sub, FiniteDesign.E_const, FiniteDesign.E_const]
    have p1 := (prodDesign D).E_nonneg (X := fun v => c u - (f w - f (mergeOn {u} v w)))
      fun v => by linarith [(abs_le.mp (hv v)).2]
    have p2 := (prodDesign D).E_nonneg (X := fun v => c u + (f w - f (mergeOn {u} v w)))
      fun v => by linarith [(abs_le.mp (hv v)).1]
    rw [e1] at p1
    rw [e2] at p2
    exact sq_le_sq' (by linarith) (by linarith)
  have h2 := (prodDesign D).E_nonneg
    (X := fun w => c u ^ 2 - (f w - intOut D {u} f w) ^ 2) fun w => by linarith [h1 w]
  rw [FiniteDesign.E_sub, FiniteDesign.E_const] at h2
  linarith

variable {U : Type*} [Fintype U] [DecidableEq U]

/-! ### Star forms -/

/-- The [contribution of centre `i`](goal): `a_i (∑_{j≠i} x_j M_ij)² + ∑_{j≠i} x_j B_ij`. -/
def starTerm (a : U → ℝ) (M B : U → U → ℝ) (x : U → ℝ) (i : U) : ℝ :=
  a i * (∑ j ∈ univ.erase i, x j * M i j) ^ 2 + ∑ j ∈ univ.erase i, x j * B i j

/-- The [star form](goal) `∑_i x_i (a_i (∑_{j≠i} x_j M_ij)² + ∑_{j≠i} x_j B_ij)`. -/
def starForm (a : U → ℝ) (M B : U → U → ℝ) (x : U → ℝ) : ℝ := ∑ i, x i * starTerm a M B x i

section Star

variable (a : U → ℝ) (M B : U → U → ℝ) (I : U → U → ℝ) (A m β L : ℝ)
  (hI0 : ∀ i j, 0 ≤ I i j) (hIs : ∀ i j, I i j = I j i)
  (hA : ∀ i, |a i| ≤ A) (hM : ∀ i j, |M i j| ≤ m * I i j) (hB : ∀ i j, |B i j| ≤ β * I i j)
  (hm : 0 ≤ m) (hL : ∀ i, ∑ j ∈ univ.erase i, I i j ≤ L)

lemma abs_sum_mul_le (N : U → U → ℝ) (r : ℝ) (hN : ∀ i j, |N i j| ≤ r * I i j) (x : U → ℝ)
    (hx : ∀ i, |x i| ≤ 1) (i : U) :
    |∑ j ∈ univ.erase i, x j * N i j| ≤ r * ∑ j ∈ univ.erase i, I i j := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [abs_mul]
  calc |x j| * |N i j| ≤ 1 * |N i j| := mul_le_mul_of_nonneg_right (hx j) (abs_nonneg _)
    _ ≤ r * I i j := by rw [one_mul]; exact hN i j

include hI0 hIs hA hM hB hm hL in
/-- **One unit changes a star form by at most its degree times the largest degree.** For
[assignments that agree off `u`](hyp:h) with entries in `[0, 1]`,
[the change is at most `(3 A m² L + 2 β) ∑_{j≠u} I_uj`](goal). -/
lemma abs_starForm_sub_le (x y : U → ℝ) (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1)
    (hy0 : ∀ i, 0 ≤ y i) (hy1 : ∀ i, y i ≤ 1) (u : U) (h : ∀ i, i ≠ u → x i = y i) :
    |starForm a M B x - starForm a M B y|
      ≤ (3 * A * m ^ 2 * L + 2 * β) * ∑ j ∈ univ.erase u, I u j := by
  set d : U → ℝ := fun i => ∑ j ∈ univ.erase i, I i j with hd
  have hd0 : ∀ i, 0 ≤ d i := fun i => Finset.sum_nonneg fun j _ => hI0 i j
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA u)
  have hL0 : 0 ≤ L := (hd0 u).trans (hL u)
  have hxa : ∀ i, |x i| ≤ 1 := fun i => abs_le.mpr ⟨by linarith [hx0 i], hx1 i⟩
  have hya : ∀ i, |y i| ≤ 1 := fun i => abs_le.mpr ⟨by linarith [hy0 i], hy1 i⟩
  have hxy : |x u - y u| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hx0 u, hy1 u], by linarith [hx1 u, hy0 u]⟩
  -- the centre `u`
  have hcu : |x u * starTerm a M B x u - y u * starTerm a M B y u|
      ≤ A * m ^ 2 * L * d u + β * d u := by
    have hs : ∀ N : U → U → ℝ, ∑ j ∈ univ.erase u, x j * N u j = ∑ j ∈ univ.erase u, y j * N u j :=
      fun N => Finset.sum_congr rfl fun j hj => by rw [h j (Finset.ne_of_mem_erase hj)]
    have hT : starTerm a M B x u = starTerm a M B y u := by unfold starTerm; rw [hs, hs]
    have h1 := abs_sum_mul_le I M m hM y hya u
    have h2 := abs_sum_mul_le I B β hB y hya u
    have h3 : |starTerm a M B y u| ≤ A * (m * d u) ^ 2 + β * d u := by
      unfold starTerm
      refine (abs_add_le _ _).trans (add_le_add ?_ h2)
      rw [abs_mul, abs_pow]
      exact mul_le_mul (hA u) (pow_le_pow_left₀ (abs_nonneg _) h1 2) (by positivity) hA0
    rw [hT, ← sub_mul, abs_mul]
    calc |x u - y u| * |starTerm a M B y u| ≤ 1 * |starTerm a M B y u| :=
          mul_le_mul_of_nonneg_right hxy (abs_nonneg _)
      _ ≤ A * (m * d u) ^ 2 + β * d u := by rw [one_mul]; exact h3
      _ = A * m ^ 2 * (d u * d u) + β * d u := by ring
      _ ≤ A * m ^ 2 * (L * d u) + β * d u := by
          have := mul_le_mul_of_nonneg_right (hL u) (hd0 u)
          have h0 : 0 ≤ A * m ^ 2 := by positivity
          linarith [mul_le_mul_of_nonneg_left this h0]
      _ = A * m ^ 2 * L * d u + β * d u := by ring
  -- the other centres
  have hci : ∀ i ∈ univ.erase u, |x i * starTerm a M B x i - y i * starTerm a M B y i|
      ≤ (2 * A * m ^ 2 * L + β) * I u i := fun i hi => by
    have hiu : i ≠ u := Finset.ne_of_mem_erase hi
    have hdiff : ∀ N : U → U → ℝ, ∑ j ∈ univ.erase i, x j * N i j - ∑ j ∈ univ.erase i, y j * N i j
        = (x u - y u) * N i u := fun N => by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem u
        (Finset.mem_erase.mpr ⟨hiu.symm, Finset.mem_univ _⟩)]
      · ring
      · intro j _ hj; rw [h j hj]; ring
    have hN : ∀ (N : U → U → ℝ) (r : ℝ), (∀ i j, |N i j| ≤ r * I i j) →
        |(x u - y u) * N i u| ≤ r * I u i := fun N r hN => by
      rw [abs_mul, hIs u i]
      calc |x u - y u| * |N i u| ≤ 1 * |N i u| := mul_le_mul_of_nonneg_right hxy (abs_nonneg _)
        _ ≤ r * I i u := by rw [one_mul]; exact hN i u
    set X := ∑ j ∈ univ.erase i, x j * M i j with hX
    set Z := ∑ j ∈ univ.erase i, y j * M i j with hZ
    have hXZ : |X - Z| ≤ m * I u i := by rw [hX, hZ, hdiff M]; exact hN M m hM
    have hsum : |X + Z| ≤ 2 * (m * L) := by
      have h1 := abs_sum_mul_le I M m hM x hxa i
      have h2 := abs_sum_mul_le I M m hM y hya i
      have h3 := mul_le_mul_of_nonneg_left (hL i) hm
      refine (abs_add_le _ _).trans ?_
      linarith
    have hsq : |a i * X ^ 2 - a i * Z ^ 2| ≤ 2 * A * m ^ 2 * L * I u i := by
      have e : a i * X ^ 2 - a i * Z ^ 2 = a i * ((X - Z) * (X + Z)) := by ring
      rw [e, abs_mul, abs_mul]
      calc |a i| * (|X - Z| * |X + Z|) ≤ A * (m * I u i * (2 * (m * L))) :=
            mul_le_mul (hA i) (mul_le_mul hXZ hsum (abs_nonneg _) (mul_nonneg hm (hI0 u i)))
              (by positivity) hA0
        _ = 2 * A * m ^ 2 * L * I u i := by ring
    have hT : |starTerm a M B x i - starTerm a M B y i| ≤ (2 * A * m ^ 2 * L + β) * I u i := by
      have e : starTerm a M B x i - starTerm a M B y i
          = (a i * X ^ 2 - a i * Z ^ 2) + (x u - y u) * B i u := by
        rw [← hdiff B]; unfold starTerm; ring
      rw [e, add_mul]
      exact (abs_add_le _ _).trans (add_le_add hsq (hN B β hB))
    rw [h i hiu, ← mul_sub, abs_mul]
    calc |y i| * |starTerm a M B x i - starTerm a M B y i|
        ≤ 1 * |starTerm a M B x i - starTerm a M B y i| :=
          mul_le_mul_of_nonneg_right (hya i) (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact hT
  unfold starForm
  rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
  refine (abs_add_le _ _).trans ?_
  have hrest := (Finset.abs_sum_le_sum_abs (fun i => x i * starTerm a M B x i
    - y i * starTerm a M B y i) (univ.erase u)).trans (Finset.sum_le_sum hci)
  rw [← Finset.mul_sum] at hrest
  calc _ ≤ (A * m ^ 2 * L * d u + β * d u) + (2 * A * m ^ 2 * L + β) * d u := add_le_add hcu hrest
    _ = _ := by ring

end Star

/-! ### Both estimators as star forms -/

omit [Fintype U] in
/-- One arm's terms at centre `i`, for [assignment indicators](hyp:hx) `x`, arm probabilities `P`,
outcomes `S`, a weight `w` on the triple terms, and an adjustment `Δ`. -/
lemma arm_eq_starTerm [Fintype U] (x P : U → ℝ) (S : U → U → ℝ) (w : U → ℝ) (Δ : ℝ)
    (hx : ∀ j, x j ^ 2 = x j) (i : U) :
    ∑ j ∈ univ.erase i, (1 / 2 * (S i j ^ 2 * (x i * x j)) / (P i * P j) ^ 2
        + Δ * (S i j ^ 2 * (x i * x j)) / (P i * P j)
        + ∑ k ∈ (univ.erase i).erase j,
            w i * (S i j * S i k * (x i * x j * x k)) / (P i * P j * (P i * P k)))
      = x i * starTerm (fun i => w i / P i ^ 2) (fun i j => S i j / P j)
          (fun i j => (1 / 2 - w i) * S i j ^ 2 / (P i * P j) ^ 2 + Δ * S i j ^ 2 / (P i * P j))
          x i := by
  unfold starTerm
  rw [sq_sum_split, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hk : ∑ k ∈ (univ.erase i).erase j,
        w i * (S i j * S i k * (x i * x j * x k)) / (P i * P j * (P i * P k))
      = x i * (w i / P i ^ 2)
          * ∑ k ∈ (univ.erase i).erase j, x j * (S i j / P j) * (x k * (S i k / P k)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hk]
  linear_combination (-(x i * (w i / P i ^ 2) * (S i j / P j) ^ 2)) * hx j

/-- The [common form of the two variance estimators](goal), with triple weights `w₁, w₀`:
`w = 1`, `Δ = 0` is `σ̂²`, and `w₁ = q`, `w₀ = p` is `σ̂²(Δ)`. -/
noncomputable def varHatGen (p w₁ w₀ : U → ℝ) (Δ : ℝ) (Y : PairOut U) (z : U → Bool) : ℝ :=
  (1 / (Fintype.card U : ℝ) ^ 2)
    * (starForm (fun i => w₁ i / p i ^ 2) (fun i j => pairS Y i j true / p j)
          (fun i j => (1 / 2 - w₁ i) * pairS Y i j true ^ 2 / (p i * p j) ^ 2
            + Δ * pairS Y i j true ^ 2 / (p i * p j)) (fun i => treatInd i z)
      + starForm (fun i => w₀ i / (1 - p i) ^ 2) (fun i j => pairS Y i j false / (1 - p j))
          (fun i j => (1 / 2 - w₀ i) * pairS Y i j false ^ 2 / ((1 - p i) * (1 - p j)) ^ 2
            + Δ * pairS Y i j false ^ 2 / ((1 - p i) * (1 - p j))) (fun i => 1 - treatInd i z))

omit [Fintype U] [DecidableEq U] in
lemma treatInd_sq (i : U) (z : U → Bool) : treatInd i z ^ 2 = treatInd i z := by
  unfold treatInd; split_ifs <;> norm_num

omit [Fintype U] [DecidableEq U] in
lemma ctrlInd_sq (i : U) (z : U → Bool) : (1 - treatInd i z) ^ 2 = 1 - treatInd i z := by
  unfold treatInd; split_ifs <;> norm_num

/-- [The display of `σ̂²(Δ)` with general triple weights is `varHatGen`](goal). -/
lemma varHatGen_eq (p w₁ w₀ : U → ℝ) (Δ : ℝ) (Y : PairOut U) (z : U → Bool) :
    varHatGen p w₁ w₀ Δ Y z
      = (1 / (Fintype.card U : ℝ) ^ 2) * ∑ i, ∑ j ∈ univ.erase i,
        (1 / 2 * (bothT i j z / (p i * p j) ^ 2 + bothC i j z / ((1 - p i) * (1 - p j)) ^ 2)
            * obsS Y i j z ^ 2
          + Δ * (bothT i j z / (p i * p j) + bothC i j z / ((1 - p i) * (1 - p j)))
            * obsS Y i j z ^ 2
          + ∑ k ∈ (univ.erase i).erase j,
              (w₁ i * triT i j k z / (p i * p j * (p i * p k))
                + w₀ i * triC i j k z / ((1 - p i) * (1 - p j) * ((1 - p i) * (1 - p k))))
              * (obsS Y i j z * obsS Y i k z)) := by
  unfold varHatGen starForm
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← arm_eq_starTerm (fun i => treatInd i z) p (fun i j => pairS Y i j true) w₁ Δ
      (fun j => treatInd_sq j z) i,
    ← arm_eq_starTerm (fun i => 1 - treatInd i z) (fun i => 1 - p i)
      (fun i j => pairS Y i j false) w₀ Δ (fun j => ctrlInd_sq j z) i, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hT := bothT_obsS Y i j z
  have hC := bothC_obsS Y i j z
  have hk : ∑ k ∈ (univ.erase i).erase j,
        (w₁ i * triT i j k z / (p i * p j * (p i * p k))
          + w₀ i * triC i j k z / ((1 - p i) * (1 - p j) * ((1 - p i) * (1 - p k))))
        * (obsS Y i j z * obsS Y i k z)
      = ∑ k ∈ (univ.erase i).erase j, w₁ i * (pairS Y i j true * pairS Y i k true
            * (treatInd i z * treatInd j z * treatInd k z)) / (p i * p j * (p i * p k))
        + ∑ k ∈ (univ.erase i).erase j, w₀ i * (pairS Y i j false * pairS Y i k false
            * ((1 - treatInd i z) * (1 - treatInd j z) * (1 - treatInd k z)))
            / ((1 - p i) * (1 - p j) * ((1 - p i) * (1 - p k))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 := triT_obsS Y i j k z
    have h0 := triC_obsS Y i j k z
    unfold triT at h1 ⊢
    unfold triC at h0 ⊢
    linear_combination (w₁ i / (p i * p j * (p i * p k))) * h1
      + (w₀ i / ((1 - p i) * (1 - p j) * ((1 - p i) * (1 - p k)))) * h0
  rw [hk]
  unfold bothT at hT ⊢
  unfold bothC at hC ⊢
  linear_combination (-(1 / 2 / (p i * p j) ^ 2 + Δ / (p i * p j))) * hT
    + (-(1 / 2 / ((1 - p i) * (1 - p j)) ^ 2 + Δ / ((1 - p i) * (1 - p j)))) * hC

lemma varHat_eq_gen (p : U → ℝ) (Y : PairOut U) :
    varHat p Y = varHatGen p (fun _ => 1) (fun _ => 1) 0 Y := by
  funext z
  rw [varHatGen_eq]
  simp only [varHat, zero_mul, add_zero, one_mul]

lemma varHatAdj_eq_gen (p : U → ℝ) (Δ : ℝ) (Y : PairOut U) :
    varHatAdj p Δ Y = varHatGen p (fun i => 1 - p i) p Δ Y := by
  funext z
  rw [varHatGen_eq]
  rfl

/-! ### The variance bound -/

open scoped Classical in
/-- The [adjacency indicator behind `|N_i(b)|`](goal). -/
noncomputable def adjI (Y : PairOut U) (b : Bool) (i j : U) : ℝ :=
  if Y i j b b ≠ 0 ∨ Y j i b b ≠ 0 then 1 else 0

omit [Fintype U] [DecidableEq U] in
lemma adjI_nonneg (Y : PairOut U) (b : Bool) (i j : U) : 0 ≤ adjI Y b i j := by
  unfold adjI; split_ifs <;> norm_num

omit [Fintype U] [DecidableEq U] in
lemma adjI_symm (Y : PairOut U) (b : Bool) (i j : U) : adjI Y b i j = adjI Y b j i := by
  unfold adjI; simp only [or_comm]

lemma sum_adjI (Y : PairOut U) (b : Bool) (i : U) :
    ∑ j ∈ univ.erase i, adjI Y b i j = (nbrD Y i b : ℝ) := by
  classical
  unfold nbrD adjI
  rw [Finset.card_filter]
  push_cast
  rfl

omit [Fintype U] [DecidableEq U] in
lemma abs_pairS_le (Y : PairOut U) (K : ℝ) (hK : ∀ i j b, |Y i j b b| ≤ K) (i j : U) (b : Bool) :
    |pairS Y i j b| ≤ 2 * K * adjI Y b i j := by
  unfold adjI pairS
  split_ifs with h
  · linarith [abs_add_le (Y i j b b) (Y j i b b), hK i j b, hK j i b]
  · push Not at h; simp [h.1, h.2]

omit [Fintype U] [DecidableEq U] in
lemma pairS_sq_le_adj (Y : PairOut U) (K : ℝ) (hK : ∀ i j b, |Y i j b b| ≤ K) (i j : U)
    (b : Bool) : pairS Y i j b ^ 2 ≤ 4 * K ^ 2 * adjI Y b i j := by
  have h := abs_pairS_le Y K hK i j b
  have h2 : adjI Y b i j ^ 2 = adjI Y b i j := by unfold adjI; split_ifs <;> norm_num
  calc pairS Y i j b ^ 2 = |pairS Y i j b| ^ 2 := (sq_abs _).symm
    _ ≤ (2 * K * adjI Y b i j) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = 4 * K ^ 2 * adjI Y b i j := by rw [mul_pow, h2]; ring

/-- **One arm.** For [arm probabilities `P ∈ [c, 1]`](hyp:hP), [triple weights in
`[0, 1]`](hyp:hw0,hw1), [`Δ ≥ 0`](hyp:hΔ), and [degrees at most `L`](hyp:hL), [changing unit `u`
changes the arm's star form by at most `(8K²/c⁴)(2L + Δ) |N_u(b)|`](goal). -/
lemma arm_change_le (P w : U → ℝ) (Y : PairOut U) (b : Bool) (K c Δ L : ℝ) (hc : 0 < c)
    (hc1 : c ≤ 1) (hP : ∀ i, c ≤ P i) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1)
    (hK : ∀ i j b, |Y i j b b| ≤ K) (hΔ : 0 ≤ Δ) (hL : ∀ i, (nbrD Y i b : ℝ) ≤ L)
    (x y : U → ℝ) (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) (hy0 : ∀ i, 0 ≤ y i)
    (hy1 : ∀ i, y i ≤ 1) (u : U) (h : ∀ i, i ≠ u → x i = y i) :
    |starForm (fun i => w i / P i ^ 2) (fun i j => pairS Y i j b / P j)
          (fun i j => (1 / 2 - w i) * pairS Y i j b ^ 2 / (P i * P j) ^ 2
            + Δ * pairS Y i j b ^ 2 / (P i * P j)) x
        - starForm (fun i => w i / P i ^ 2) (fun i j => pairS Y i j b / P j)
          (fun i j => (1 / 2 - w i) * pairS Y i j b ^ 2 / (P i * P j) ^ 2
            + Δ * pairS Y i j b ^ 2 / (P i * P j)) y|
      ≤ 8 * K ^ 2 / c ^ 4 * (2 * L + Δ) * (nbrD Y u b : ℝ) := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK u u true)
  have hPp : ∀ i, 0 < P i := fun i => hc.trans_le (hP i)
  have hPP : ∀ i j, c ^ 2 ≤ P i * P j := fun i j => by
    rw [sq]; exact mul_le_mul (hP i) (hP j) hc.le (hPp i).le
  have hA : ∀ i, |w i / P i ^ 2| ≤ 1 / c ^ 2 := fun i => by
    rw [abs_of_nonneg (div_nonneg (hw0 i) (sq_nonneg _))]
    exact div_le_div₀ zero_le_one (hw1 i) (by positivity) (pow_le_pow_left₀ hc.le (hP i) 2)
  have hM : ∀ i j, |pairS Y i j b / P j| ≤ 2 * K / c * adjI Y b i j := fun i j => by
    rw [abs_div, abs_of_pos (hPp j)]
    calc |pairS Y i j b| / P j ≤ (2 * K * adjI Y b i j) / c :=
          div_le_div₀ (mul_nonneg (by positivity) (adjI_nonneg _ _ _ _))
            (abs_pairS_le Y K hK i j b) hc (hP j)
      _ = _ := by ring
  have hB : ∀ i j, |(1 / 2 - w i) * pairS Y i j b ^ 2 / (P i * P j) ^ 2
      + Δ * pairS Y i j b ^ 2 / (P i * P j)|
      ≤ (2 * K ^ 2 / c ^ 4 + 4 * K ^ 2 * Δ / c ^ 2) * adjI Y b i j := fun i j => by
    have hs := pairS_sq_le_adj Y K hK i j b
    have hpp : 0 < P i * P j := mul_pos (hPp i) (hPp j)
    have hI := adjI_nonneg Y b i j
    refine (abs_add_le _ _).trans ?_
    rw [add_mul]
    refine add_le_add ?_ ?_
    · rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg (pairS Y i j b)),
        abs_of_pos (pow_pos hpp 2)]
      have h1 : |1 / 2 - w i| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hw1 i], by linarith [hw0 i]⟩
      have h2 : c ^ 4 ≤ (P i * P j) ^ 2 := by
        calc c ^ 4 = (c ^ 2) ^ 2 := by ring
          _ ≤ _ := pow_le_pow_left₀ (by positivity) (hPP i j) 2
      calc |1 / 2 - w i| * pairS Y i j b ^ 2 / (P i * P j) ^ 2
          ≤ 1 / 2 * (4 * K ^ 2 * adjI Y b i j) / c ^ 4 :=
            div_le_div₀ (by positivity) (mul_le_mul h1 hs (sq_nonneg _) (by norm_num))
              (by positivity) h2
        _ = _ := by ring
    · rw [abs_of_nonneg (div_nonneg (mul_nonneg hΔ (sq_nonneg _)) hpp.le)]
      calc Δ * pairS Y i j b ^ 2 / (P i * P j) ≤ Δ * (4 * K ^ 2 * adjI Y b i j) / c ^ 2 :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hs hΔ) (by positivity) (hPP i j)
        _ = _ := by ring
  have hmain := abs_starForm_sub_le _ _ _ (adjI Y b) (1 / c ^ 2) (2 * K / c)
    (2 * K ^ 2 / c ^ 4 + 4 * K ^ 2 * Δ / c ^ 2) L (adjI_nonneg Y b) (adjI_symm Y b) hA hM hB
    (by positivity) (fun i => by rw [sum_adjI]; exact hL i) x y hx0 hx1 hy0 hy1 u h
  rw [sum_adjI] at hmain
  refine hmain.trans ?_
  -- a unit with a partner forces `L ≥ 1`
  have hLd : (nbrD Y u b : ℝ) ≤ L * (nbrD Y u b : ℝ) := by
    rcases Nat.eq_zero_or_pos (nbrD Y u b) with h0 | h0
    · simp [h0]
    · have h1 : (1 : ℝ) ≤ nbrD Y u b := by exact_mod_cast h0
      nlinarith [hL u]
  have hc4 : 1 / c ^ 2 ≤ 1 / c ^ 4 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_of_le_one hc.le hc1 (by norm_num))
  set d := (nbrD Y u b : ℝ)
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  have e1 : (3 * (1 / c ^ 2) * (2 * K / c) ^ 2 * L
      + 2 * (2 * K ^ 2 / c ^ 4 + 4 * K ^ 2 * Δ / c ^ 2)) * d
      = 12 * K ^ 2 * (1 / c ^ 4) * (L * d) + 4 * K ^ 2 * (1 / c ^ 4) * d
        + 8 * K ^ 2 * Δ * d * (1 / c ^ 2) := by ring
  have e2 : 8 * K ^ 2 / c ^ 4 * (2 * L + Δ) * d
      = 12 * K ^ 2 * (1 / c ^ 4) * (L * d) + 4 * K ^ 2 * (1 / c ^ 4) * (L * d)
        + 8 * K ^ 2 * Δ * d * (1 / c ^ 4) := by ring
  rw [e1, e2]
  have t1 := mul_le_mul_of_nonneg_left hLd (by positivity : 0 ≤ 4 * K ^ 2 * (1 / c ^ 4))
  have t2 := mul_le_mul_of_nonneg_left hc4 (by positivity : 0 ≤ 8 * K ^ 2 * Δ * d)
  linarith

section Bound

variable (p : U → ℝ) (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i < 1) (Y : PairOut U)
  (K : ℝ) (hK : ∀ i j b, |Y i j b b| ≤ K)
  (c : ℝ) (hc : 0 < c) (hcp : ∀ i, c ≤ p i) (hcq : ∀ i, c ≤ 1 - p i)

include hK hc hcp hcq in
lemma var_varHatGen_le [Nonempty U] (w₁ w₀ : U → ℝ) (h10 : ∀ i, 0 ≤ w₁ i) (h11 : ∀ i, w₁ i ≤ 1)
    (h00 : ∀ i, 0 ≤ w₀ i) (h01 : ∀ i, w₀ i ≤ 1) (Δ : ℝ) (hΔ : 0 ≤ Δ) (L : Bool → ℝ)
    (hL : ∀ i b, (nbrD Y i b : ℝ) ≤ L b) :
    (bd p hp0 hp1).Var (varHatGen p w₁ w₀ Δ Y)
      ≤ 128 * K ^ 4 / (c ^ 8 * (Fintype.card U : ℝ) ^ 3)
        * ((2 * L true + Δ) ^ 2 * sqDeg Y true + (2 * L false + Δ) ^ 2 * sqDeg Y false) := by
  have hn : (0 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
  set n := (Fintype.card U : ℝ) with hndef
  have hc1 : c ≤ 1 := by
    obtain ⟨i⟩ := ‹Nonempty U›
    linarith [hcp i, hcq i]
  set C : Bool → ℝ := fun b => 8 * K ^ 2 / c ^ 4 * (2 * L b + Δ)
  have hbd := Var_le_sum_sq_of_coord (fun i => coinDesign (p i) (hp0 i).le (hp1 i).le)
    (varHatGen p w₁ w₀ Δ Y)
    (fun u => 1 / n ^ 2 * (C true * (nbrD Y u true : ℝ) + C false * (nbrD Y u false : ℝ)))
    (fun u z z' hz => by
      have ht : ∀ i, i ≠ u → treatInd i z = treatInd i z' := fun i hi => by
        unfold treatInd; rw [hz i hi]
      have t0 : ∀ i (z : U → Bool), 0 ≤ treatInd i z := fun i z => by
        unfold treatInd; split_ifs <;> norm_num
      have t1 : ∀ i (z : U → Bool), treatInd i z ≤ 1 := fun i z => by
        unfold treatInd; split_ifs <;> norm_num
      have h1 := arm_change_le p w₁ Y true K c Δ (L true) hc hc1 hcp h10 h11 hK hΔ
        (fun i => hL i true) (fun i => treatInd i z) (fun i => treatInd i z') (fun i => t0 i z)
        (fun i => t1 i z) (fun i => t0 i z') (fun i => t1 i z') u ht
      have h0 := arm_change_le (fun i => 1 - p i) w₀ Y false K c Δ (L false) hc hc1 hcq h00 h01 hK
        hΔ (fun i => hL i false) (fun i => 1 - treatInd i z) (fun i => 1 - treatInd i z')
        (fun i => by linarith [t1 i z]) (fun i => by linarith [t0 i z])
        (fun i => by linarith [t1 i z']) (fun i => by linarith [t0 i z']) u
        (fun i hi => by rw [ht i hi])
      unfold varHatGen
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / n ^ 2)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [add_sub_add_comm]
      exact (abs_add_le _ _).trans (add_le_add h1 h0))
  refine le_trans hbd ?_
  have hS : ∀ b, ∑ u, (nbrD Y u b : ℝ) ^ 2 = n * sqDeg Y b := fun b => by
    unfold sqDeg; rw [← hndef]; field_simp
  calc ∑ u, (1 / n ^ 2 * (C true * (nbrD Y u true : ℝ) + C false * (nbrD Y u false : ℝ))) ^ 2
      ≤ ∑ u, (2 / n ^ 4 * C true ^ 2 * (nbrD Y u true : ℝ) ^ 2
          + 2 / n ^ 4 * C false ^ 2 * (nbrD Y u false : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun u _ => ?_
        set s := C true * (nbrD Y u true : ℝ)
        set t := C false * (nbrD Y u false : ℝ)
        have e : 2 / n ^ 4 * C true ^ 2 * (nbrD Y u true : ℝ) ^ 2
            + 2 / n ^ 4 * C false ^ 2 * (nbrD Y u false : ℝ) ^ 2
            = 1 / n ^ 4 * (2 * s ^ 2 + 2 * t ^ 2) := by simp only [s, t]; ring
        rw [e, mul_pow, show (1 / n ^ 2) ^ 2 = 1 / n ^ 4 by ring]
        exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (s - t)]) (by positivity)
    _ = 2 / n ^ 4 * C true ^ 2 * (n * sqDeg Y true)
          + 2 / n ^ 4 * C false ^ 2 * (n * sqDeg Y false) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hS, hS]
    _ = _ := by
        simp only [C]
        field_simp
        ring

include hp0 hp1 hK hc hcp hcq in
/-- **The variance of `σ̂²`** (behind Theorem 5). With [probabilities in `[c, 1 − c]`](hyp:hcp,hcq),
[outcomes bounded by `K`](hyp:hK), and [arm-`b` degrees at most `L_b`](hyp:hL),
[`Var(σ̂²) ≤ (128 K⁴/(c⁸ n³)) ∑_b (2 L_b)² d₂(b)`](goal). -/
theorem var_varHat_le [Nonempty U] (L : Bool → ℝ) (hL : ∀ i b, (nbrD Y i b : ℝ) ≤ L b) :
    (bd p hp0 hp1).Var (varHat p Y)
      ≤ 128 * K ^ 4 / (c ^ 8 * (Fintype.card U : ℝ) ^ 3)
        * ((2 * L true) ^ 2 * sqDeg Y true + (2 * L false) ^ 2 * sqDeg Y false) := by
  rw [varHat_eq_gen]
  simpa using var_varHatGen_le p hp0 hp1 Y K hK c hc hcp hcq (fun _ => 1) (fun _ => 1)
    (fun _ => zero_le_one) (fun _ => le_rfl) (fun _ => zero_le_one) (fun _ => le_rfl) 0 le_rfl L hL

include hp0 hp1 hK hc hcp hcq in
/-- **The variance of `σ̂²(Δ)`** (behind Theorem 6). Under the same conditions and
[`Δ ≥ 0`](hyp:hΔ), [`Var(σ̂²(Δ)) ≤ (128 K⁴/(c⁸ n³)) ∑_b (2 L_b + Δ)² d₂(b)`](goal). -/
theorem var_varHatAdj_le [Nonempty U] (Δ : ℝ) (hΔ : 0 ≤ Δ) (L : Bool → ℝ)
    (hL : ∀ i b, (nbrD Y i b : ℝ) ≤ L b) :
    (bd p hp0 hp1).Var (varHatAdj p Δ Y)
      ≤ 128 * K ^ 4 / (c ^ 8 * (Fintype.card U : ℝ) ^ 3)
        * ((2 * L true + Δ) ^ 2 * sqDeg Y true + (2 * L false + Δ) ^ 2 * sqDeg Y false) := by
  rw [varHatAdj_eq_gen]
  exact var_varHatGen_le p hp0 hp1 Y K hK c hc hcp hcq (fun i => 1 - p i) p
    (fun i => by linarith [hp1 i]) (fun i => by linarith [hp0 i]) (fun i => (hp0 i).le)
    (fun i => (hp1 i).le) Δ hΔ L hL

end Bound

/-! ### Assumption 5 and the corrected scale -/

/-- The [maximum counterfactual degree](goal) `d_∞(b) = max_i |N_i(b)|` (Definition 1). -/
noncomputable def maxDeg (Y : PairOut U) (b : Bool) : ℕ := univ.sup fun i => nbrD Y i b

lemma nbrD_le_maxDeg (Y : PairOut U) (i : U) (b : Bool) : nbrD Y i b ≤ maxDeg Y b :=
  Finset.le_sup (f := fun i => nbrD Y i b) (Finset.mem_univ i)

/-- The [left side of Assumption 5](goal): `max_b {d_∞(b) d₂(b)^{-1/2}} n^{-1/2}`. An arm with no
outcomes counts as `0`. -/
noncomputable def varBalance (Y : PairOut U) : ℝ :=
  max ((maxDeg Y true : ℝ) / Real.sqrt (sqDeg Y true))
    ((maxDeg Y false : ℝ) / Real.sqrt (sqDeg Y false)) / Real.sqrt (Fintype.card U)

/-- The [corrected scale](goal) `n / max_b d₂(b)` of Theorems 5 and 6. -/
noncomputable def corrDegScale (Y : PairOut U) : ℝ :=
  (Fintype.card U : ℝ) / max (sqDeg Y true) (sqDeg Y false)

lemma sqDeg_nonneg (Y : PairOut U) (b : Bool) : 0 ≤ sqDeg Y b := by unfold sqDeg; positivity

lemma corrDegScale_nonneg (Y : PairOut U) : 0 ≤ corrDegScale Y :=
  div_nonneg (Nat.cast_nonneg _) ((sqDeg_nonneg Y true).trans (le_max_left _ _))

lemma maxDeg_sq_le [Nonempty U] (Y : PairOut U) (b : Bool) :
    (maxDeg Y b : ℝ) ^ 2 ≤ varBalance Y ^ 2 * (Fintype.card U : ℝ) * sqDeg Y b := by
  have hn : (0 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
  rcases (sqDeg_nonneg Y b).eq_or_lt with h0 | hpos
  · -- no outcomes in arm `b`
    have hz : maxDeg Y b = 0 := by
      have hs : ∑ i, (nbrD Y i b : ℝ) ^ 2 = 0 := by
        have := h0.symm
        unfold sqDeg at this
        exact (mul_eq_zero.mp this).resolve_left (by positivity)
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).mp hs
      refine Nat.le_zero.mp (Finset.sup_le fun i hi' => ?_)
      have := pow_eq_zero_iff (two_ne_zero) |>.mp (hi i hi')
      exact (Nat.cast_eq_zero.mp this).le
    rw [hz, ← h0]; simp
  · have hle : (maxDeg Y b : ℝ) / Real.sqrt (sqDeg Y b) / Real.sqrt (Fintype.card U)
        ≤ varBalance Y := by
      unfold varBalance
      refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      cases b
      · exact le_max_right _ _
      · exact le_max_left _ _
    have h2 := pow_le_pow_left₀ (by positivity) hle 2
    rw [div_pow, div_pow, Real.sq_sqrt hpos.le, Real.sq_sqrt hn.le, div_div,
      div_le_iff₀ (by positivity)] at h2
    linarith

/-- The arithmetic from the variance bound to Assumption 5. -/
lemma scaled_bound_le [Nonempty U] (Y : PairOut U) (C Δ : ℝ) (hC : 0 ≤ C) (hΔ : 0 ≤ Δ)
    (hΔ' : Δ ≤ max (maxDeg Y true : ℝ) (maxDeg Y false)) :
    corrDegScale Y ^ 2 * (C / (Fintype.card U : ℝ) ^ 3
        * ((2 * (maxDeg Y true : ℝ) + Δ) ^ 2 * sqDeg Y true
          + (2 * (maxDeg Y false : ℝ) + Δ) ^ 2 * sqDeg Y false))
      ≤ 18 * C * varBalance Y ^ 2 := by
  have hn : (0 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
  set n := (Fintype.card U : ℝ) with hndef
  set M := max (maxDeg Y true : ℝ) (maxDeg Y false)
  set D := max (sqDeg Y true) (sqDeg Y false) with hD
  have hD0 : 0 ≤ D := (sqDeg_nonneg Y true).trans (le_max_left _ _)
  have hd : ∀ b, sqDeg Y b ≤ D := fun b => by cases b <;> simp [D]
  have hM : ∀ b, (maxDeg Y b : ℝ) ≤ M := fun b => by cases b <;> simp [M]
  have hM2 : M ^ 2 ≤ varBalance Y ^ 2 * n * D := by
    have key : ∀ b, (maxDeg Y b : ℝ) ^ 2 ≤ varBalance Y ^ 2 * n * D := fun b =>
      (maxDeg_sq_le Y b).trans (mul_le_mul_of_nonneg_left (hd b) (by positivity))
    rcases max_choice (maxDeg Y true : ℝ) (maxDeg Y false) with h | h
    · simp only [M, h]; exact key true
    · simp only [M, h]; exact key false
  have hterm : ∀ b, (2 * (maxDeg Y b : ℝ) + Δ) ^ 2 * sqDeg Y b ≤ 9 * M ^ 2 * D := fun b => by
    have h1 : 2 * (maxDeg Y b : ℝ) + Δ ≤ 3 * M := by linarith [hM b]
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    calc _ ≤ (3 * M) ^ 2 * D := mul_le_mul h2 (hd b) (sqDeg_nonneg Y b) (sq_nonneg _)
      _ = _ := by ring
  rcases hD0.eq_or_lt with h0 | hpos
  · have : corrDegScale Y = 0 := by unfold corrDegScale; rw [← hD, ← h0, div_zero]
    rw [this]
    have : 0 ≤ 18 * C * varBalance Y ^ 2 := by positivity
    simpa using this
  · unfold corrDegScale
    rw [← hD, ← hndef]
    calc (n / D) ^ 2 * (C / n ^ 3 * ((2 * (maxDeg Y true : ℝ) + Δ) ^ 2 * sqDeg Y true
          + (2 * (maxDeg Y false : ℝ) + Δ) ^ 2 * sqDeg Y false))
        ≤ (n / D) ^ 2 * (C / n ^ 3 * (18 * (varBalance Y ^ 2 * n * D) * D)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
            (by positivity)
          have := mul_le_mul_of_nonneg_right hM2 hD0
          linarith [hterm true, hterm false]
      _ = 18 * C * varBalance Y ^ 2 := by field_simp

section Scaled

variable (p : U → ℝ) (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i < 1) (Y : PairOut U)
  (K : ℝ) (hK : ∀ i j b, |Y i j b b| ≤ K)
  (c : ℝ) (hc : 0 < c) (hcp : ∀ i, c ≤ p i) (hcq : ∀ i, c ≤ 1 - p i)

include hp0 hp1 hK hc hcp hcq in
/-- [`(n/max_b d₂(b))² Var(σ̂²) ≤ (2304 K⁴/c⁸) · (Assumption 5)²`](goal). -/
theorem scaled_var_varHat_le [Nonempty U] :
    corrDegScale Y ^ 2 * (bd p hp0 hp1).Var (varHat p Y)
      ≤ 2304 * K ^ 4 / c ^ 8 * varBalance Y ^ 2 := by
  have h := var_varHat_le p hp0 hp1 Y K hK c hc hcp hcq (fun b => (maxDeg Y b : ℝ))
    fun i b => by exact_mod_cast nbrD_le_maxDeg Y i b
  have h2 := scaled_bound_le Y (128 * K ^ 4 / c ^ 8) 0 (by positivity) le_rfl
    ((Nat.cast_nonneg _).trans (le_max_left _ _))
  simp only [add_zero, div_div] at h2
  calc _ ≤ _ := mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ ≤ _ := h2
    _ = _ := by ring

include hp0 hp1 hK hc hcp hcq in
/-- [`(n/max_b d₂(b))² Var(σ̂²(Δ)) ≤ (2304 K⁴/c⁸) · (Assumption 5)²`](goal) at
`Δ = max_b d_∞(b)`. -/
theorem scaled_var_varHatAdj_le [Nonempty U] :
    corrDegScale Y ^ 2 * (bd p hp0 hp1).Var
        (varHatAdj p (max (maxDeg Y true : ℝ) (maxDeg Y false)) Y)
      ≤ 2304 * K ^ 4 / c ^ 8 * varBalance Y ^ 2 := by
  have hΔ : (0 : ℝ) ≤ max (maxDeg Y true : ℝ) (maxDeg Y false) :=
    (Nat.cast_nonneg _).trans (le_max_left _ _)
  have h := var_varHatAdj_le p hp0 hp1 Y K hK c hc hcp hcq _ hΔ (fun b => (maxDeg Y b : ℝ))
    fun i b => by exact_mod_cast nbrD_le_maxDeg Y i b
  have h2 := scaled_bound_le Y (128 * K ^ 4 / c ^ 8) _ (by positivity) hΔ le_rfl
  simp only [div_div] at h2
  calc _ ≤ _ := mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ ≤ _ := h2
    _ = _ := by ring

include hp0 hp1 in
/-- **`σ̂²(Δ)` is nondecreasing in `Δ` on every assignment**: the `Δ` term is a sum of
nonnegative weights times squares. -/
theorem varHatAdj_mono {Δ Δ' : ℝ} (h : Δ ≤ Δ') (z : U → Bool) :
    varHatAdj p Δ Y z ≤ varHatAdj p Δ' Y z := by
  unfold varHatAdj
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_)
    (by positivity)
  have h0 : 0 ≤ (bothT i j z / (p i * p j) + bothC i j z / ((1 - p i) * (1 - p j)))
      * obsS Y i j z ^ 2 := by
    have b1 : 0 ≤ bothT i j z := by unfold bothT treatInd; split_ifs <;> norm_num
    have b0 : 0 ≤ bothC i j z := by unfold bothC treatInd; split_ifs <;> norm_num
    have q1 : 0 < 1 - p i := by linarith [hp1 i]
    have q2 : 0 < 1 - p j := by linarith [hp1 j]
    have := hp0 i
    have := hp0 j
    positivity
  have := mul_le_mul_of_nonneg_right h h0
  simp only [← mul_assoc] at this ⊢
  linarith

end Scaled

/-! ### Theorems 5 and 6 at the corrected scale -/

section Sequences

variable {U : ℕ → Type*} [∀ n, Fintype (U n)] [∀ n, DecidableEq (U n)] [∀ n, Nonempty (U n)]
  (p : ∀ n, U n → ℝ) (hp0 : ∀ n i, 0 < p n i) (hp1 : ∀ n i, p n i < 1)
  (c : ℝ) (hc : 0 < c) (hcp : ∀ n i, c ≤ p n i) (hcq : ∀ n i, c ≤ 1 - p n i)
  (Y : ∀ n, PairOut (U n)) (K : ℝ) (hK : ∀ n i j b, |Y n i j b b| ≤ K)
  (hA5 : Tendsto (fun n => varBalance (Y n)) atTop (𝓝 0))

omit [∀ n, Nonempty (U n)] in
include hA5 in
lemma tendsto_const_mul_balance_sq (C : ℝ) :
    Tendsto (fun n => C * varBalance (Y n) ^ 2) atTop (𝓝 0) := by
  simpa using (hA5.pow 2).const_mul C

include hp0 hp1 hc hcp hcq hK hA5 in
/-- **Theorem 5 at the corrected scale.** For populations `U n` under Bernoulli assignment with
[probabilities in `[c, 1 − c]`](hyp:hc,hcp,hcq), [outcomes bounded by `K`](hyp:hK), and
[Assumption 5](hyp:hA5), [`(n/max_b d₂(b)) (σ̂² − σ² − bias) → 0` in probability](goal). The paper
prints the scale `max_b (n/d₂(b))`, at which this fails
(`varHat_printed_scale_counterexample`). -/
theorem tendsto_Pr_varHat_dev_ge_of_balance {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (bd (p n) (hp0 n) (hp1 n)).Pr (fun z => ε ≤ |corrDegScale (Y n)
        * (varHat (p n) (Y n) z - (bd (p n) (hp0 n) (hp1 n)).Var (pairHTb (p n) (Y n))
          - biasVarHat (Y n))|)) atTop (𝓝 0) :=
  tendsto_Pr_varHat_dev_ge p hp0 hp1 Y (fun n => corrDegScale (Y n))
    (fun _ => corrDegScale_nonneg _)
    (squeeze_zero (fun _ => mul_nonneg (sq_nonneg _) (FiniteDesign.Var_nonneg _ _))
      (fun n => scaled_var_varHat_le (p n) (hp0 n) (hp1 n) (Y n) K (hK n) c hc (hcp n) (hcq n))
      (tendsto_const_mul_balance_sq Y hA5 _)) hε

include hp0 hp1 hc hcp hcq hK hA5 in
/-- **Theorem 6, corrected.** Under the same conditions, for [any `Δₙ` at least every
counterfactual degree](hyp:hΔ), [`Pr{(n/max_b d₂(b)) (σ̂²(Δₙ) − σ²) ≤ −ε} → 0` for every
`ε > 0`](goal): `σ̂²(Δₙ)` is conservative up to `o_p(max_b d₂(b)/n)`. There is no upper bound on
`Δₙ`: `σ̂²(Δ)` is nondecreasing in `Δ`, so the variance is bounded at `Δ = max_b d_∞(b)` only. The
printed `Pr(σ̂²(Δ) ≥ σ²) → 1` is false (`varHatAdj_conservative_counterexample`). -/
theorem tendsto_Pr_varHatAdj_le_var_sub_of_balance (Δ : ℕ → ℝ)
    (hΔ : ∀ n i b, (nbrD (Y n) i b : ℝ) ≤ Δ n) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (bd (p n) (hp0 n) (hp1 n)).Pr (fun z => corrDegScale (Y n)
        * (varHatAdj (p n) (Δ n) (Y n) z
          - (bd (p n) (hp0 n) (hp1 n)).Var (pairHTb (p n) (Y n))) ≤ -ε)) atTop (𝓝 0) := by
  set Δ' : ℕ → ℝ := fun n => max (maxDeg (Y n) true : ℝ) (maxDeg (Y n) false)
  have hle : ∀ n, Δ' n ≤ Δ n := fun n => by
    have h : ∀ b, (maxDeg (Y n) b : ℝ) ≤ Δ n := fun b => by
      obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (univ : Finset (U n)) univ_nonempty
        fun i => nbrD (Y n) i b
      unfold maxDeg
      rw [hi]; exact hΔ n i b
    exact max_le (h true) (h false)
  have hdeg : ∀ n i b, (nbrD (Y n) i b : ℝ) ≤ Δ' n := fun n i b => by
    have h1 : (nbrD (Y n) i b : ℝ) ≤ maxDeg (Y n) b := by
      exact_mod_cast nbrD_le_maxDeg (Y n) i b
    refine h1.trans ?_
    cases b
    · exact le_max_right _ _
    · exact le_max_left _ _
  have hbase := tendsto_Pr_varHatAdj_le_var_sub p hp0 hp1 Y Δ' hdeg
    (fun n => corrDegScale (Y n)) (fun _ => corrDegScale_nonneg _)
    (squeeze_zero (fun _ => mul_nonneg (sq_nonneg _) (FiniteDesign.Var_nonneg _ _))
      (fun n => scaled_var_varHatAdj_le (p n) (hp0 n) (hp1 n) (Y n) K (hK n) c hc (hcp n) (hcq n))
      (tendsto_const_mul_balance_sq Y hA5 _)) hε
  refine squeeze_zero (fun n => FiniteDesign.Pr_nonneg _ _)
    (fun n => FiniteDesign.Pr_mono _ _ _ fun z hz => ?_) hbase
  have hm := varHatAdj_mono (p n) (hp0 n) (hp1 n) (Y n) (hle n) z
  have := mul_le_mul_of_nonneg_left (sub_le_sub_right hm
    ((bd (p n) (hp0 n) (hp1 n)).Var (pairHTb (p n) (Y n)))) (corrDegScale_nonneg (Y n))
  linarith

include hp0 hp1 hc hcp hcq hK hA5 in
/-- **Section 4, nonnegative effects.** Under the same conditions, if [every pair effect is
nonnegative](hyp:hτ), [`Pr{(n/max_b d₂(b)) (σ̂² − σ²) ≤ −ε} → 0` for every `ε > 0`](goal): the
unadjusted estimator is conservative up to `o_p(max_b d₂(b)/n)`. "Asymptotically conservative" in
the sense of Theorem 6 is false (`varHat_nonneg_conservative_counterexample`). -/
theorem tendsto_Pr_varHat_le_var_sub_of_nonneg (hτ : ∀ n i j, i ≠ j → 0 ≤ pairTau (Y n) i j)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (bd (p n) (hp0 n) (hp1 n)).Pr (fun z => corrDegScale (Y n)
        * (varHat (p n) (Y n) z
          - (bd (p n) (hp0 n) (hp1 n)).Var (pairHTb (p n) (Y n))) ≤ -ε)) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => FiniteDesign.Pr_nonneg _ _)
    (fun n => FiniteDesign.Pr_mono _ _ _ fun z hz => ?_)
    (tendsto_Pr_varHat_dev_ge_of_balance p hp0 hp1 c hc hcp hcq Y K hK hA5 hε)
  have hb : 0 ≤ biasVarHat (Y n) := by
    have h1 := varHat_conservative_of_nonneg (p n) (hp0 n) (hp1 n) (Y n) fun i j hij => by
      rw [pairT_eq]; exact add_nonneg (hτ n i j hij) (hτ n j i hij.symm)
    have h2 := bias_varHat (p n) (hp0 n) (hp1 n) (Y n)
    unfold biasVarHat
    linarith
  have h3 := mul_nonneg (corrDegScale_nonneg (Y n)) hb
  rw [← abs_neg]
  refine le_trans ?_ (le_abs_self _)
  rw [mul_sub]
  linarith

end Sequences

end Dyadic
end ExperimentLib
