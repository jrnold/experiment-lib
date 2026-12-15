module

public import ExperimentLib.Probability.ConditionalPIT
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Data.EReal.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Independence
import TauCeti.Probability.Cdf

/-!
# The polyhedral lemma and the truncated-Gaussian pivot

Let `y ~ N(μ, Σ)` on `ℝⁿ`, `η ∈ ℝⁿ` with `ηᵀΣη > 0`, `c = Ση / (ηᵀΣη)` and `z = (I - cηᵀ) y`.
Then `ηᵀy` and `z` are independent, `y = c (ηᵀy) + z`, and a polyhedron `{Ay ≤ b}` is the set
`{V⁻(z) ≤ ηᵀy ≤ V⁺(z), V⁰(z) ≥ 0}` [leesunsuntaylor2016, Lemma 5.1]. Conditional on `{Ay ≤ b}`,
the CDF of `N(ηᵀμ, ηᵀΣη)` truncated to `[V⁻(z), V⁺(z)]`, at `ηᵀy`, is uniform on `[0, 1]`
(Theorem 5.2). The same holds for a finite union of polyhedra, truncating to the union of the
intervals of the polyhedra whose `V⁰(z) ≥ 0` (Theorem 5.3, corrected: the printed statement
drops the `V⁰` condition).

## Main definitions

* `residual c η y = y - (ηᵀy) c`, the paper's `z = (I - cηᵀ)y`.
* `vMinus`, `vPlus`, `vZero`: the paper's `V⁻`, `V⁺`, `V⁰`, with values in `EReal`
  (`V⁻ = ⊥`, `V⁺ = ⊤`, `V⁰ = ⊤` when no constraint of that kind exists).
* `polySlice A b c z = {t | A(z + tc) ≤ b}`: the polyhedron cut along the line through `z`.
* `gaussDirection Σ η = Ση / (ηᵀΣη)`, the paper's `c`.

## Main results

* `polyhedron_iff`: the polyhedral lemma, for any `c` (the decomposition `y = c(ηᵀy) + z` is all
  it uses).
* `polySlice_eq`: the slice is the interval `[V⁻(z), V⁺(z)]` when `V⁰(z) ≥ 0`, and empty
  otherwise.
* `indepFun_inner_residual`: `ηᵀy ⊥ z` under `y ~ N(μ, Σ)`, singular `Σ` allowed.
* `polyhedral_pivot_uniform`: Theorem 5.2, `P{Ay ≤ b, F(ηᵀy) ≤ t} = t P{Ay ≤ b}`.
* `union_pivot_uniform`: Theorem 5.3 with the corrected truncation set.

## References

* [leesunsuntaylor2016], Section 5.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Matrix
open scoped ENNReal

namespace ExperimentLib
namespace Statistics
namespace Selective

open ExperimentLib.Probability

variable {n m : Type*} [Fintype n] [Fintype m]

/-! ### The deterministic polyhedral lemma -/

/-- The paper's `z = (I - cηᵀ) y`. -/
def residual (c η y : n → ℝ) : n → ℝ := y - (η ⬝ᵥ y) • c

theorem residual_add_smul (c η y : n → ℝ) : residual c η y + (η ⬝ᵥ y) • c = y := by
  simp [residual]

/-- `V⁻(z) = max_{j : (Ac)_j < 0} (b_j - (Az)_j) / (Ac)_j`, and `⊥` if there is no such `j`. -/
noncomputable def vMinus (A : Matrix m n ℝ) (b : m → ℝ) (c z : n → ℝ) : EReal :=
  (Finset.univ.filter fun j ↦ (A *ᵥ c) j < 0).sup
    fun j ↦ (((b j - (A *ᵥ z) j) / (A *ᵥ c) j : ℝ) : EReal)

/-- `V⁺(z) = min_{j : (Ac)_j > 0} (b_j - (Az)_j) / (Ac)_j`, and `⊤` if there is no such `j`. -/
noncomputable def vPlus (A : Matrix m n ℝ) (b : m → ℝ) (c z : n → ℝ) : EReal :=
  (Finset.univ.filter fun j ↦ 0 < (A *ᵥ c) j).inf
    fun j ↦ (((b j - (A *ᵥ z) j) / (A *ᵥ c) j : ℝ) : EReal)

/-- `V⁰(z) = min_{j : (Ac)_j = 0} (b_j - (Az)_j)`, and `⊤` if there is no such `j`. -/
noncomputable def vZero (A : Matrix m n ℝ) (b : m → ℝ) (c z : n → ℝ) : EReal :=
  (Finset.univ.filter fun j ↦ (A *ᵥ c) j = 0).inf
    fun j ↦ ((b j - (A *ᵥ z) j : ℝ) : EReal)

/-- The polyhedron `{Ay ≤ b}` cut along the line `t ↦ z + tc`. -/
def polySlice (A : Matrix m n ℝ) (b : m → ℝ) (c z : n → ℝ) : Set ℝ :=
  {t | ∀ j, (A *ᵥ (z + t • c)) j ≤ b j}

private theorem mul_le_iff_cases (a d x : ℝ) :
    a * x ≤ d ↔ (a < 0 → d / a ≤ x) ∧ (0 < a → x ≤ d / a) ∧ (a = 0 → 0 ≤ d) := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [div_le_iff_of_neg ha, mul_comm]
    exact ⟨fun h ↦ ⟨fun _ ↦ h, fun h' ↦ absurd h' (not_lt.2 ha.le), fun h' ↦ absurd h' ha.ne⟩,
      fun h ↦ h.1 ha⟩
  · simp
  · rw [le_div_iff₀ ha, mul_comm]
    exact ⟨fun h ↦ ⟨fun h' ↦ absurd h' (not_lt.2 ha.le), fun _ ↦ h, fun h' ↦ absurd h' ha.ne'⟩,
      fun h ↦ h.2.1 ha⟩

omit [Fintype m] in
theorem mem_polySlice_iff (A : Matrix m n ℝ) (b : m → ℝ) (c z : n → ℝ) (t : ℝ) :
    t ∈ polySlice A b c z ↔ ∀ j, (A *ᵥ c) j * t ≤ b j - (A *ᵥ z) j := by
  simp only [polySlice, mem_ofPred_eq, mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  exact forall_congr' fun j ↦ by constructor <;> intro h <;> linarith

/-- **The slice is an interval.** Along the line through `z` the polyhedron is
`[V⁻(z), V⁺(z)]` when `V⁰(z) ≥ 0` and empty otherwise. -/
theorem polySlice_eq (A : Matrix m n ℝ) (b : m → ℝ) (c z : n → ℝ) :
    polySlice A b c z =
      {t : ℝ | vMinus A b c z ≤ t ∧ (t : EReal) ≤ vPlus A b c z ∧ 0 ≤ vZero A b c z} := by
  ext t
  rw [mem_polySlice_iff, mem_ofPred_eq, vMinus, vPlus, vZero, Finset.sup_le_iff,
    Finset.le_inf_iff, Finset.le_inf_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, EReal.coe_le_coe_iff,
    EReal.coe_nonneg]
  simp_rw [mul_le_iff_cases]
  exact ⟨fun h ↦ ⟨fun j hj ↦ (h j).1 hj, fun j hj ↦ (h j).2.1 hj, fun j hj ↦ (h j).2.2 hj⟩,
    fun h j ↦ ⟨h.1 j, h.2.1 j, h.2.2 j⟩⟩

/-- **The polyhedral lemma** [leesunsuntaylor2016, Lemma 5.1]. For every `c`, with
`z = (I - cηᵀ)y`, `{Ay ≤ b} = {V⁻(z) ≤ ηᵀy ≤ V⁺(z), V⁰(z) ≥ 0}`. -/
theorem polyhedron_iff (A : Matrix m n ℝ) (b : m → ℝ) (c η y : n → ℝ) :
    (∀ j, (A *ᵥ y) j ≤ b j) ↔
      vMinus A b c (residual c η y) ≤ ((η ⬝ᵥ y : ℝ) : EReal) ∧
        ((η ⬝ᵥ y : ℝ) : EReal) ≤ vPlus A b c (residual c η y) ∧
          0 ≤ vZero A b c (residual c η y) := by
  have h : (η ⬝ᵥ y) ∈ polySlice A b c (residual c η y) ↔ ∀ j, (A *ᵥ y) j ≤ b j := by
    rw [polySlice, mem_ofPred_eq, residual_add_smul]
  rw [← h, polySlice_eq]
  rfl

omit [Fintype m] in
/-- A point lies in the polyhedron iff `ηᵀy` lies in the slice through `z`. -/
theorem mem_polySlice_residual_iff (A : Matrix m n ℝ) (b : m → ℝ) (c η y : n → ℝ) :
    (η ⬝ᵥ y) ∈ polySlice A b c (residual c η y) ↔ ∀ j, (A *ᵥ y) j ≤ b j := by
  rw [polySlice, mem_ofPred_eq, residual_add_smul]

/-! ### Gaussian independence -/

section Gaussian

variable [DecidableEq n] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The paper's `c = Ση (ηᵀΣη)⁻¹`. -/
noncomputable def gaussDirection (S : Matrix n n ℝ) (η : n → ℝ) : n → ℝ :=
  (η ⬝ᵥ S *ᵥ η)⁻¹ • (S *ᵥ η)

omit [DecidableEq n] in
private theorem vecMul_eq_mulVec {S : Matrix n n ℝ} (hS : S.PosSemidef) (η : n → ℝ) :
    η ᵥ* S = S *ᵥ η := by
  rw [← mulVec_transpose, ← conjTranspose_eq_transpose_of_trivial, hS.isHermitian.eq]

private theorem cross_cov_zero {S : Matrix n n ℝ} (hS : S.PosSemidef) (η : n → ℝ)
    (hη : η ⬝ᵥ S *ᵥ η ≠ 0) :
    (Matrix.of fun (_ : Unit) j ↦ η j) * S * (1 - vecMulVec (gaussDirection S η) η)ᵀ = 0 := by
  rw [transpose_sub, transpose_one, transpose_vecMulVec, Matrix.mul_sub, Matrix.mul_one,
    mul_vecMulVec]
  have hRS : (Matrix.of fun (_ : Unit) j ↦ η j) * S = Matrix.of fun (_ : Unit) j ↦ (η ᵥ* S) j := by
    ext u k
    simp [Matrix.mul_apply, vecMul, dotProduct]
  rw [hRS, vecMul_eq_mulVec hS]
  refine Matrix.ext fun u k ↦ ?_
  have : ((Matrix.of fun (_ : Unit) j ↦ (S *ᵥ η) j) *ᵥ η) u = η ⬝ᵥ S *ᵥ η := by
    simp [mulVec, dotProduct, mul_comm]
  rw [Matrix.sub_apply, vecMulVec_apply, this, of_apply, Matrix.zero_apply, gaussDirection,
    Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

omit [DecidableEq n] in
/-- `ηᵀy` as a continuous linear functional on `EuclideanSpace ℝ n`. -/
theorem dotProduct_ofLp_eq_inner (η : n → ℝ) (x : EuclideanSpace ℝ n) :
    η ⬝ᵥ x.ofLp = inner ℝ (WithLp.toLp 2 η) x := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

/-- **Independence of `ηᵀy` and `z`.** If `y ~ N(μ, S)` (`S` positive semidefinite, possibly
singular) and `ηᵀSη ≠ 0`, then `ηᵀy` is independent of `z = (I - cηᵀ)y` with `c = Sη/(ηᵀSη)`. -/
theorem indepFun_dotProduct_residual {y : Ω → EuclideanSpace ℝ n} {μ : EuclideanSpace ℝ n}
    {S : Matrix n n ℝ} (hS : S.PosSemidef) (hy : HasLaw y (multivariateGaussian μ S) P)
    (η : n → ℝ) (hη : η ⬝ᵥ S *ᵥ η ≠ 0) :
    IndepFun (fun ω ↦ η ⬝ᵥ (y ω).ofLp)
      (fun ω ↦ residual (gaussDirection S η) η (y ω).ofLp) P := by
  have h := (TauCeti.Probability.indepFun_matrix_of_hasLaw_multivariateGaussian_iff hS hy
    (Matrix.of fun (_ : Unit) j ↦ η j) (1 - vecMulVec (gaussDirection S η) η)).2
    (cross_cov_zero hS η hη)
  have h2 := h.comp (φ := fun v : EuclideanSpace ℝ Unit ↦ v ())
    (ψ := fun v : EuclideanSpace ℝ n ↦ v.ofLp) (by fun_prop) (by fun_prop)
  convert h2 using 1
  · funext ω
    simp [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, mulVec, dotProduct]
  · funext ω
    ext k
    simp [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, residual, vecMulVec_mulVec,
      mul_comm]

/-- **The law of `ηᵀy`.** If `y ~ N(μ, S)` then `ηᵀy ~ N(ηᵀμ, ηᵀSη)`. -/
theorem map_dotProduct_of_hasLaw {y : Ω → EuclideanSpace ℝ n} {μ : EuclideanSpace ℝ n}
    {S : Matrix n n ℝ} (hS : S.PosSemidef) (hy : HasLaw y (multivariateGaussian μ S) P)
    (η : n → ℝ) :
    P.map (fun ω ↦ η ⬝ᵥ (y ω).ofLp) =
      gaussianReal (η ⬝ᵥ μ.ofLp) (η ⬝ᵥ S *ᵥ η).toNNReal := by
  set L : EuclideanSpace ℝ n →L[ℝ] ℝ := innerSL ℝ (WithLp.toLp 2 η)
  have hL : (fun ω ↦ η ⬝ᵥ (y ω).ofLp) = L ∘ y := by
    funext ω; simp [L, dotProduct_ofLp_eq_inner]
  rw [hL, ← AEMeasurable.map_map_of_aemeasurable L.continuous.aemeasurable hy.aemeasurable,
    hy.map_eq, IsGaussian.map_eq_gaussianReal]
  congr 1
  · rw [ContinuousLinearMap.integral_comp_id_comm IsGaussian.integrable_id,
      integral_id_multivariateGaussian]
    simp [L, dotProduct_ofLp_eq_inner]
  · rw [show (L : EuclideanSpace ℝ n → ℝ) = fun u ↦ inner ℝ (WithLp.toLp 2 η) u from rfl,
      ← covarianceBilin_self IsGaussian.memLp_two_id, covarianceBilin_multivariateGaussian hS]

/-! ### The pivot -/

/-- The polyhedron `{Ay ≤ b}` in the coordinates `(ηᵀy, z)`: `{(t, z) | A(z + tc) ≤ b}`. -/
def polyRegion (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) : Set (ℝ × (n → ℝ)) :=
  {p | p.1 ∈ polySlice A b c p.2}

omit [DecidableEq n] [Fintype m] in
theorem isClosed_polyRegion (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) :
    IsClosed (polyRegion A b c) := by
  have : polyRegion A b c = ⋂ j, {p : ℝ × (n → ℝ) | (A *ᵥ (p.2 + p.1 • c)) j ≤ b j} := by
    ext p; simp [polyRegion, polySlice]
  rw [this]
  refine isClosed_iInter fun j ↦ isClosed_le ?_ continuous_const
  simp only [mulVec, dotProduct]
  fun_prop

omit [DecidableEq n] [Fintype m] in
theorem measurableSet_polyRegion (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) :
    MeasurableSet (polyRegion A b c) :=
  (isClosed_polyRegion A b c).measurableSet

omit [Fintype m] in
/-- **The truncated-Gaussian pivot is uniform given a polyhedron**
[leesunsuntaylor2016, Theorem 5.2]. Let `y ~ N(μ, S)` (`S` positive semidefinite) and
`ηᵀSη > 0`. Write `F` for the CDF of `N(ηᵀμ, ηᵀSη)` truncated to the slice of `{Ay ≤ b}` through
`z`. Then for `t ∈ [0, 1]`, `P{Ay ≤ b, F(ηᵀy) ≤ t} = t P{Ay ≤ b}`. Interval form: by
`polySlice_eq`, the slice is `{t | V⁻(z) ≤ t ≤ V⁺(z)}` when `V⁰(z) ≥ 0` and empty otherwise, and
on the event `V⁰(z) ≥ 0` holds, so `F` is the paper's `F^{[V⁻(z), V⁺(z)]}` of Eq. (5.8)
(`truncCdf_interval`). -/
theorem polyhedral_pivot_uniform [IsProbabilityMeasure P] {y : Ω → EuclideanSpace ℝ n}
    (hym : Measurable y) {μ : EuclideanSpace ℝ n} {S : Matrix n n ℝ} (hS : S.PosSemidef)
    (hy : HasLaw y (multivariateGaussian μ S) P) (η : n → ℝ) (hη : 0 < η ⬝ᵥ S *ᵥ η)
    (A : Matrix m n ℝ) (b : m → ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    P {ω | (∀ j, (A *ᵥ (y ω).ofLp) j ≤ b j) ∧
        truncCdf (gaussianReal (η ⬝ᵥ μ.ofLp) (η ⬝ᵥ S *ᵥ η).toNNReal)
          (polySlice A b (gaussDirection S η) (residual (gaussDirection S η) η (y ω).ofLp))
          (η ⬝ᵥ (y ω).ofLp) ≤ t} =
      ENNReal.ofReal t * P {ω | ∀ j, (A *ᵥ (y ω).ofLp) j ≤ b j} := by
  set c := gaussDirection S η
  have hv : (η ⬝ᵥ S *ᵥ η).toNNReal ≠ 0 := by simpa using hη
  have := nullSingletonClass_gaussianReal (μ := η ⬝ᵥ μ.ofLp) hv
  have hY : Measurable fun ω ↦ η ⬝ᵥ (y ω).ofLp := by
    simp only [dotProduct]; fun_prop
  have hZ : Measurable fun ω ↦ residual c η (y ω).ofLp := by
    simp only [residual, dotProduct]; fun_prop
  have key := measure_truncCdf_le_of_indepFun hY hZ
    (indepFun_dotProduct_residual hS hy η hη.ne') (map_dotProduct_of_hasLaw hS hy η)
    (measurableSet_polyRegion A b c) ht0 ht1
  simp only [polyRegion, slicePivot, slice, mem_ofPred_eq, mem_polySlice_residual_iff] at key
  exact key

omit [Fintype m] in
/-- **The conditional law of `ηᵀy` given the polyhedron and `z`** [leesunsuntaylor2016,
Theorem 5.2, "Furthermore"]. For every measurable set `B` of residuals and every `x`,
`P{Ay ≤ b, z ∈ B, ηᵀy ≤ x} = ∫_B ν(slice z) F^{slice z}(x) d(law of z)` with
`ν = N(ηᵀμ, ηᵀSη)`: on the event, `z` has the sub-probability law `ν(slice z) d(law of z)`, and
given `z = z₀` the CDF of `ηᵀy` is `F^{slice z₀}`, which by `polySlice_eq` and
`truncCdf_interval` is the CDF of `TN(ηᵀμ, ηᵀSη, V⁻(z₀), V⁺(z₀))`. -/
theorem polyhedral_conditional_law [IsProbabilityMeasure P] {y : Ω → EuclideanSpace ℝ n}
    (hym : Measurable y) {μ : EuclideanSpace ℝ n} {S : Matrix n n ℝ} (hS : S.PosSemidef)
    (hy : HasLaw y (multivariateGaussian μ S) P) (η : n → ℝ) (hη : 0 < η ⬝ᵥ S *ᵥ η)
    (A : Matrix m n ℝ) (b : m → ℝ) {B : Set (n → ℝ)} (hB : MeasurableSet B) (x : ℝ) :
    P {ω | (∀ j, (A *ᵥ (y ω).ofLp) j ≤ b j) ∧
        residual (gaussDirection S η) η (y ω).ofLp ∈ B ∧ η ⬝ᵥ (y ω).ofLp ≤ x} =
      ∫⁻ z in B, gaussianReal (η ⬝ᵥ μ.ofLp) (η ⬝ᵥ S *ᵥ η).toNNReal
          (polySlice A b (gaussDirection S η) z) *
        ENNReal.ofReal (truncCdf (gaussianReal (η ⬝ᵥ μ.ofLp) (η ⬝ᵥ S *ᵥ η).toNNReal)
          (polySlice A b (gaussDirection S η) z) x)
        ∂(P.map fun ω ↦ residual (gaussDirection S η) η (y ω).ofLp) := by
  set c := gaussDirection S η
  have hY : Measurable fun ω ↦ η ⬝ᵥ (y ω).ofLp := by
    simp only [dotProduct]; fun_prop
  have hZ : Measurable fun ω ↦ residual c η (y ω).ofLp := by
    simp only [residual, dotProduct]; fun_prop
  have key := measure_inter_le_eq_setLIntegral hY hZ
    (indepFun_dotProduct_residual hS hy η hη.ne') (map_dotProduct_of_hasLaw hS hy η)
    (measurableSet_polyRegion A b c) hB x
  simp only [polyRegion, slice, mem_ofPred_eq, mem_polySlice_residual_iff, ofPred_mem_eq] at key
  exact key

/-! ### Unions of polyhedra -/

omit [DecidableEq n] in
/-- The slice of a union of polyhedra along the line through `z` is the union of the intervals
`[V⁻ₛ(z), V⁺ₛ(z)]` over the polyhedra `s` with `V⁰ₛ(z) ≥ 0`. -/
theorem iUnion_polySlice_eq {ι : Type*} (A : ι → Matrix m n ℝ) (b : ι → m → ℝ) (c z : n → ℝ) :
    ⋃ s, polySlice (A s) (b s) c z =
      ⋃ (s) (_ : 0 ≤ vZero (A s) (b s) c z),
        {t : ℝ | vMinus (A s) (b s) c z ≤ t ∧ (t : EReal) ≤ vPlus (A s) (b s) c z} := by
  ext t
  simp only [mem_iUnion, polySlice_eq, mem_ofPred_eq, exists_prop]
  exact exists_congr fun s ↦ ⟨fun h ↦ ⟨h.2.2, h.1, h.2.1⟩, fun h ↦ ⟨h.2.1, h.2.2, h.1⟩⟩

omit [Fintype m] in
/-- **The pivot for a union of polyhedra** [leesunsuntaylor2016, Theorem 5.3, corrected]. With a
countable family of polyhedra `{Aₛy ≤ bₛ}` (not necessarily disjoint), truncate `N(ηᵀμ, ηᵀSη)` to
the slice of their union through `z`, the union of `[V⁻ₛ(z), V⁺ₛ(z)]` over the `s` with
`V⁰ₛ(z) ≥ 0` (`iUnion_polySlice_eq`). The pivot is uniform given the union. -/
theorem union_pivot_uniform [IsProbabilityMeasure P] {ι : Type*} [Countable ι]
    {y : Ω → EuclideanSpace ℝ n} (hym : Measurable y) {μ : EuclideanSpace ℝ n}
    {S : Matrix n n ℝ} (hS : S.PosSemidef) (hy : HasLaw y (multivariateGaussian μ S) P)
    (η : n → ℝ) (hη : 0 < η ⬝ᵥ S *ᵥ η) (A : ι → Matrix m n ℝ) (b : ι → m → ℝ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    P {ω | (∃ s, ∀ j, (A s *ᵥ (y ω).ofLp) j ≤ b s j) ∧
        truncCdf (gaussianReal (η ⬝ᵥ μ.ofLp) (η ⬝ᵥ S *ᵥ η).toNNReal)
          (⋃ s, polySlice (A s) (b s) (gaussDirection S η)
            (residual (gaussDirection S η) η (y ω).ofLp))
          (η ⬝ᵥ (y ω).ofLp) ≤ t} =
      ENNReal.ofReal t * P {ω | ∃ s, ∀ j, (A s *ᵥ (y ω).ofLp) j ≤ b s j} := by
  set c := gaussDirection S η
  have hv : (η ⬝ᵥ S *ᵥ η).toNNReal ≠ 0 := by simpa using hη
  have := nullSingletonClass_gaussianReal (μ := η ⬝ᵥ μ.ofLp) hv
  have hY : Measurable fun ω ↦ η ⬝ᵥ (y ω).ofLp := by
    simp only [dotProduct]; fun_prop
  have hZ : Measurable fun ω ↦ residual c η (y ω).ofLp := by
    simp only [residual, dotProduct]; fun_prop
  have key := measure_truncCdf_le_of_indepFun hY hZ
    (indepFun_dotProduct_residual hS hy η hη.ne') (map_dotProduct_of_hasLaw hS hy η)
    (MeasurableSet.iUnion fun s ↦ measurableSet_polyRegion (A s) (b s) c) ht0 ht1
  have hsl : ∀ z, slice (⋃ s, polyRegion (A s) (b s) c) z = ⋃ s, polySlice (A s) (b s) c z := by
    intro z; ext t; simp [slice, polyRegion]
  simp only [slicePivot, hsl] at key
  simp only [mem_iUnion, polyRegion, mem_ofPred_eq, mem_polySlice_residual_iff] at key
  exact key

end Gaussian

end Selective
end Statistics
end ExperimentLib
