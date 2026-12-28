/-
Berger & Hsu (1996), Sections 5.2 and 6.1: the two procedures built on a sample of normal vectors,
Chow and Shao's test (22) and the confidence region (24).

The data are `n` independent draws from a multivariate normal law with mean `m` and covariance `Σ`,
as an element `x : κ → EuclideanSpace ℝ ι`. `crossProducts x` is the sum of cross-products matrix
about the sample mean, and `sampleCov x` divides it by `n − 1`. For a fixed vector `l`, both
procedures use only the scalar sample `⟪l, xᵢ⟫`, whose Student statistic has the `t_{n−1}` law
(TauCeti's `HasLaw.studentizedMean_gaussianSample`).

* `chowShaoT_hasLaw`: the statistic `T_L` of (22) is Student's statistic divided by
  `√((n − 1)/(n − 2))`, which is the variable with the `t_{n−1}` law.
* `chowShao_isSize`: the IUT of (22) with critical value `c > 0` has size
  `P(t_{n−1} > c √((n − 1)/(n − 2)))`. The paper says `P(t_{n−1} > c)`.
* `chowShao_not_isSize`, `chowShao_corrected_isSize`: with `c = t_{α,n−1}`, the paper's repair,
  the size is below `α`; with `c = t_{α,n−1} √((n − 2)/(n − 1))` it is `α`.
* `mem_accept24_iff`, `coverage_region24`: the region (24) is the inversion of the printed
  acceptance regions, and its coverage is `1 − α` at every `θ ≠ 0`.
-/
module

public import ExperimentLib.Papers.BergerHsu.TOST
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.StudentT.Cdf
public import TauCeti.Statistics.GaussianSample.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped RealInnerProductSpace

namespace ExperimentLib
namespace BergerHsu

open Statistics.Testing TauCeti TauCeti.Probability

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-! ### The Student `t` law -/

/-- `P(T ≤ −c) = P(T > c)` for a `t` variable. -/
lemma studentT_Iic_neg {ν : ℝ} (hν : 0 < ν) (c : ℝ) :
    (studentTMeasure ν).real (Set.Iic (-c)) = (studentTMeasure ν).real (Set.Ioi c) := by
  have := isProbabilityMeasure_studentTMeasure hν
  have h : (studentTMeasure ν).real (Set.Iic (-c)) = (studentTMeasure ν).real (Set.Ici c) := by
    conv_lhs => rw [← studentTMeasure_map_neg ν]
    rw [map_measureReal_apply measurable_neg measurableSet_Iic]
    congr 1
    ext x; simp
  rw [h, measureReal_def, measureReal_def]
  congr 1
  refine (measure_congr ?_).symm
  exact (studentTMeasure_absolutelyContinuous ν).ae_le Ioi_ae_eq_Ici

/-- The `t` tail is strictly decreasing. -/
lemma studentT_Ioi_lt {ν : ℝ} (hν : 0 < ν) {c c' : ℝ} (h : c < c') :
    (studentTMeasure ν).real (Set.Ioi c') < (studentTMeasure ν).real (Set.Ioi c) := by
  have := isProbabilityMeasure_studentTMeasure hν
  have h1 := strictMono_cdf_studentTMeasure hν h
  rw [cdf_eq_real, cdf_eq_real] at h1
  rw [← Set.compl_Iic, ← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic,
    probReal_compl_eq_one_sub measurableSet_Iic]
  linarith

/-! ### The sample -/

/-- The sample mean vector. -/
noncomputable def sampleMean (x : κ → EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (Fintype.card κ : ℝ)⁻¹ • ∑ i, x i

/-- The sum of cross-products matrix about the sample mean. -/
noncomputable def crossProducts (x : κ → EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  Matrix.of fun j k => ∑ i, (x i j - sampleMean x j) * (x i k - sampleMean x k)

/-- The sample covariance matrix, with divisor `n − 1`. -/
noncomputable def sampleCov (x : κ → EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  ((Fintype.card κ - 1 : ℕ) : ℝ)⁻¹ • crossProducts x

/-- The quadratic form `l′Sl`. -/
def quadForm (S : Matrix ι ι ℝ) (l : EuclideanSpace ℝ ι) : ℝ := l.ofLp ⬝ᵥ S *ᵥ l.ofLp

/-- The scalar sample `l′xᵢ`. -/
noncomputable def project (l : EuclideanSpace ℝ ι) (x : κ → EuclideanSpace ℝ ι) : κ → ℝ :=
  fun i => ⟪l, x i⟫

omit [DecidableEq ι] in
lemma inner_sampleMean (l : EuclideanSpace ℝ ι) (x : κ → EuclideanSpace ℝ ι) :
    ⟪l, sampleMean x⟫ = finiteMean ℝ (project l x) := by
  rw [sampleMean, inner_smul_right, inner_sum, finiteMean_eq_inv_smul_sum, smul_eq_mul]
  rfl

omit [DecidableEq ι] in
lemma quadForm_crossProducts (l : EuclideanSpace ℝ ι) (x : κ → EuclideanSpace ℝ ι) :
    quadForm (crossProducts x) l = residualSumSquares (project l x) := by
  have h : ∀ i, project l x i - finiteMean ℝ (project l x) =
      ∑ j, l j * (x i j - sampleMean x j) := fun i => by
    rw [← inner_sampleMean, project, ← inner_sub_right, PiLp.inner_apply]
    simp [mul_comm]
  rw [residualSumSquares_def]
  simp_rw [h, sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  simp only [quadForm, dotProduct, mulVec, crossProducts, Matrix.of_apply, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm (s := Finset.univ (α := κ))]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring

/-- The law of `n` independent draws from the normal law with mean `θ.1` and covariance `θ.2`. -/
noncomputable def sampleLaw (κ : Type*) [Fintype κ]
    (θ : EuclideanSpace ℝ ι × Matrix ι ι ℝ) : Measure (κ → EuclideanSpace ℝ ι) :=
  Measure.pi fun _ => multivariateGaussian θ.1 θ.2

instance (θ : EuclideanSpace ℝ ι × Matrix ι ι ℝ) : IsProbabilityMeasure (sampleLaw κ θ) := by
  unfold sampleLaw; infer_instance

/-- The scalar sample is i.i.d. normal with mean `l′m` and variance `l′Σl`. -/
lemma hasLaw_project {θ : EuclideanSpace ℝ ι × Matrix ι ι ℝ} (hS : θ.2.PosSemidef)
    (l : EuclideanSpace ℝ ι) :
    HasLaw (project l) (Measure.pi fun _ : κ => gaussianReal ⟪l, θ.1⟫ (quadForm θ.2 l).toNNReal)
      (sampleLaw κ θ) := by
  have h := measurePreserving_pi _ _ fun _ : κ =>
    measurePreserving_inner_multivariateGaussian (μ := θ.1) hS l
  exact ⟨h.measurable.aemeasurable, h.map_eq⟩

omit [DecidableEq ι] in
lemma quadForm_pos {S : Matrix ι ι ℝ} (hS : S.PosDef) {l : EuclideanSpace ℝ ι} (hl : l ≠ 0) :
    0 < quadForm S l := by
  have h := hS.dotProduct_mulVec_pos (x := l.ofLp) (by simpa using hl)
  simpa [quadForm] using h

/-! ### Equation (22): Chow and Shao's test -/

/-- The statistic of (22): `T_l = l′X̄/√(l′Sl/(n(n − 2)))`, with `S` the sum of cross-products
matrix about the sample mean. -/
noncomputable def chowShaoT (l : EuclideanSpace ℝ ι) (x : κ → EuclideanSpace ℝ ι) : ℝ :=
  ⟪l, sampleMean x⟫ / √(quadForm (crossProducts x) l /
    ((Fintype.card κ : ℝ) * ((Fintype.card κ : ℝ) - 2)))

/-- The factor `√((n − 1)/(n − 2))` by which Student's statistic exceeds the statistic of (22). -/
noncomputable def chowShaoScale (κ : Type*) [Fintype κ] : ℝ :=
  √(((Fintype.card κ : ℝ) - 1) / ((Fintype.card κ : ℝ) - 2))

lemma one_lt_chowShaoScale (hκ : 3 ≤ Fintype.card κ) : 1 < chowShaoScale κ := by
  have h : (3 : ℝ) ≤ Fintype.card κ := by exact_mod_cast hκ
  rw [chowShaoScale, Real.lt_sqrt zero_le_one, one_pow, one_lt_div (by linarith)]
  linarith

/-- Student's statistic is the centred statistic of (22) times `√((n − 1)/(n − 2))`. -/
lemma studentizedMean_eq (hκ : 3 ≤ Fintype.card κ) (m : ℝ) (y : κ → ℝ) :
    studentizedMean m y = (finiteMean ℝ y - m) / √(residualSumSquares y /
      ((Fintype.card κ : ℝ) * ((Fintype.card κ : ℝ) - 2))) * chowShaoScale κ := by
  have h : (3 : ℝ) ≤ Fintype.card κ := by exact_mod_cast hκ
  have hR := residualSumSquares_nonneg y
  rw [studentizedMean_def, chowShaoScale, Nat.cast_sub (by omega), Nat.cast_one]
  set n : ℝ := (Fintype.card κ : ℝ)
  set R := residualSumSquares y
  have h0 : 0 < n := by linarith
  have h1 : 0 < n - 1 := by linarith
  have h2 : 0 < n - 2 := by linarith
  rw [Real.sqrt_div hR, Real.sqrt_div hR, Real.sqrt_div h1.le, Real.sqrt_mul h0.le]
  have := Real.sqrt_pos.2 h0
  have := Real.sqrt_pos.2 h1
  have := Real.sqrt_pos.2 h2
  rcases eq_or_lt_of_le (Real.sqrt_nonneg R) with h' | h'
  · rw [← h']; simp
  · field_simp

/-- **Equation (22), the law of `T_L`.** Student's statistic of the sample `l′xᵢ` is `T_l` times
`√((n − 1)/(n − 2))`, so when `l′μ = 0` it is `T_l √((n − 1)/(n − 2))`, not `T_l`, that has the
`t_{n−1}` law. -/
theorem chowShaoT_hasLaw (hκ : 3 ≤ Fintype.card κ) {θ : EuclideanSpace ℝ ι × Matrix ι ι ℝ}
    (hS : θ.2.PosDef) {l : EuclideanSpace ℝ ι} (hl : l ≠ 0) (h0 : ⟪l, θ.1⟫ = 0) :
    HasLaw (fun x => chowShaoT l x * chowShaoScale κ)
      (studentTMeasure (Fintype.card κ - 1 : ℕ)) (sampleLaw κ θ) := by
  have h := (hasLaw_project (κ := κ) hS.posSemidef l).studentizedMean_gaussianSample
    (Real.toNNReal_pos.2 (quadForm_pos hS hl)) (by omega)
  rw [h0] at h
  convert h using 2 with x
  rw [studentizedMean_eq hκ, chowShaoT, inner_sampleMean, quadForm_crossProducts, sub_zero]

omit [DecidableEq ι] in
lemma chowShaoT_eq (l : EuclideanSpace ℝ ι) (x : κ → EuclideanSpace ℝ ι) :
    chowShaoT l x = finiteMean ℝ (project l x) / √(residualSumSquares (project l x) /
      ((Fintype.card κ : ℝ) * ((Fintype.card κ : ℝ) - 2))) := by
  rw [chowShaoT, inner_sampleMean, quadForm_crossProducts]

/-- The vectors of (22): `l_L = (1, −δ_L)′` and `l_U = (1, −δ_U)′`. -/
noncomputable def ratioVec (δ : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[1, -δ]

/-- The nulls `l_L′μ ≤ 0` (`false`) and `l_U′μ ≥ 0` (`true`), that is `μ_T/μ_R ≤ δ_L` and
`μ_T/μ_R ≥ δ_U`, with `μ_R > 0` and a positive definite covariance matrix. -/
def ratioNulls (δL δU : ℝ) : Bool → Set (EuclideanSpace ℝ (Fin 2) × Matrix (Fin 2) (Fin 2) ℝ)
  | false => {θ | θ.2.PosDef ∧ 0 < θ.1 1 ∧ ⟪ratioVec δL, θ.1⟫ ≤ 0}
  | true => {θ | θ.2.PosDef ∧ 0 < θ.1 1 ∧ 0 ≤ ⟪ratioVec δU, θ.1⟫}

/-- The two one-sided tests of (22) with critical value `c`: `T_L > c` and `T_U < −c`. -/
def ratioTests (κ : Type*) [Fintype κ] (δL δU c : ℝ) :
    Bool → Set (κ → EuclideanSpace ℝ (Fin 2))
  | false => {x | c < chowShaoT (ratioVec δL) x}
  | true => {x | chowShaoT (ratioVec δU) x < -c}

lemma ratioVec_ne_zero (δ : ℝ) : ratioVec δ ≠ 0 := fun h => by
  have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  simp [ratioVec] at this

omit [DecidableEq ι] [Fintype κ] in
lemma measurable_project (l : EuclideanSpace ℝ ι) :
    Measurable (project l : (κ → EuclideanSpace ℝ ι) → κ → ℝ) := by
  unfold project; fun_prop

omit [DecidableEq ι] in
lemma measurable_chowShaoT (hκ : 3 ≤ Fintype.card κ) (l : EuclideanSpace ℝ ι) :
    Measurable (chowShaoT l : (κ → EuclideanSpace ℝ ι) → ℝ) := by
  have h : (chowShaoT l : (κ → EuclideanSpace ℝ ι) → ℝ) =
      fun x => studentizedMean 0 (project l x) / chowShaoScale κ := by
    ext x
    have := zero_lt_one.trans (one_lt_chowShaoScale hκ)
    rw [studentizedMean_eq hκ, sub_zero, mul_div_cancel_right₀ _ this.ne', chowShaoT_eq]
  rw [h]
  exact ((measurable_studentizedMean 0).comp (measurable_project l)).div_const _

/-- `P(T_l > c) ≤ P(t_{n−1} > c √((n − 1)/(n − 2)))` when `l′μ ≤ 0`. -/
lemma chowShao_lower_le (hκ : 3 ≤ Fintype.card κ) {θ : EuclideanSpace ℝ ι × Matrix ι ι ℝ}
    (hS : θ.2.PosDef) {l : EuclideanSpace ℝ ι} (hl : l ≠ 0) (hm : ⟪l, θ.1⟫ ≤ 0) (c : ℝ) :
    (sampleLaw κ θ).real {x | c < chowShaoT l x} ≤
      (studentTMeasure (Fintype.card κ - 1 : ℕ)).real (Set.Ioi (c * chowShaoScale κ)) := by
  have h := (hasLaw_project (κ := κ) hS.posSemidef l).studentizedMean_gaussianSample
    (Real.toNNReal_pos.2 (quadForm_pos hS hl)) (by omega)
  rw [← Set.Ioi_def, ← h.measureReal_eq (p := fun y => c * chowShaoScale κ < y) measurableSet_Ioi]
  refine measureReal_mono fun x hx => ?_
  have hk := zero_lt_one.trans (one_lt_chowShaoScale (κ := κ) hκ)
  simp only [Set.mem_ofPred_eq] at hx ⊢
  rw [chowShaoT_eq] at hx
  rw [studentizedMean_eq hκ]
  refine mul_lt_mul_of_pos_right (hx.trans_le ?_) hk
  exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

/-- `P(T_l < −c) ≤ P(t_{n−1} > c √((n − 1)/(n − 2)))` when `l′μ ≥ 0`. -/
lemma chowShao_upper_le (hκ : 3 ≤ Fintype.card κ) {θ : EuclideanSpace ℝ ι × Matrix ι ι ℝ}
    (hS : θ.2.PosDef) {l : EuclideanSpace ℝ ι} (hl : l ≠ 0) (hm : 0 ≤ ⟪l, θ.1⟫) (c : ℝ) :
    (sampleLaw κ θ).real {x | chowShaoT l x < -c} ≤
      (studentTMeasure (Fintype.card κ - 1 : ℕ)).real (Set.Ioi (c * chowShaoScale κ)) := by
  have hν : (0 : ℝ) < (Fintype.card κ - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have h := (hasLaw_project (κ := κ) hS.posSemidef l).studentizedMean_gaussianSample
    (Real.toNNReal_pos.2 (quadForm_pos hS hl)) (by omega)
  rw [← studentT_Iic_neg hν, ← Set.Iic_def,
    ← h.measureReal_eq (p := fun y => y ≤ -(c * chowShaoScale κ)) measurableSet_Iic]
  refine measureReal_mono fun x hx => ?_
  have hk := zero_lt_one.trans (one_lt_chowShaoScale (κ := κ) hκ)
  simp only [Set.mem_ofPred_eq] at hx ⊢
  rw [chowShaoT_eq] at hx
  rw [studentizedMean_eq hκ, ← neg_mul]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ hx.le) hk.le
  exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

/-- `P(T_l > c) = P(t_{n−1} > c √((n − 1)/(n − 2)))` when `l′μ = 0`. -/
lemma chowShao_lower_eq (hκ : 3 ≤ Fintype.card κ) {θ : EuclideanSpace ℝ ι × Matrix ι ι ℝ}
    (hS : θ.2.PosDef) {l : EuclideanSpace ℝ ι} (hl : l ≠ 0) (hm : ⟪l, θ.1⟫ = 0) (c : ℝ) :
    (sampleLaw κ θ).real {x | c < chowShaoT l x} =
      (studentTMeasure (Fintype.card κ - 1 : ℕ)).real (Set.Ioi (c * chowShaoScale κ)) := by
  have hk := zero_lt_one.trans (one_lt_chowShaoScale (κ := κ) hκ)
  rw [← Set.Ioi_def, ← (chowShaoT_hasLaw hκ hS hl hm).measureReal_eq
    (p := fun y => c * chowShaoScale κ < y) measurableSet_Ioi]
  simp only [mul_lt_mul_iff_of_pos_right hk]

/-- A normal sample with variance `v` whose mean `−a(l + 1)` tends to `−∞` has
`P(ȳ/√(SS/(n(n − 2))) < −c) → 1`. -/
lemma tendsto_stat_lt (hκ : 3 ≤ Fintype.card κ) {v : NNReal} (hv : 0 < v) {a : ℝ} (ha : 0 < a)
    (c : ℝ) :
    Tendsto (fun j : ℕ => (Measure.pi fun _ : κ => gaussianReal (-(a * ((j : ℝ) + 1))) v).real
      {y | finiteMean ℝ y / √(residualSumSquares y /
        ((Fintype.card κ : ℝ) * ((Fintype.card κ : ℝ) - 2))) < -c}) atTop (𝓝 1) := by
  have hn : (3 : ℝ) ≤ Fintype.card κ := by exact_mod_cast hκ
  set q : (κ → ℝ) → ℝ := fun y => √(residualSumSquares y /
    ((Fintype.card κ : ℝ) * ((Fintype.card κ : ℝ) - 2))) with hq
  have hqm : Measurable q := by
    have : Measurable (residualSumSquares : (κ → ℝ) → ℝ) := continuous_residualSumSquares.measurable
    exact (this.div_const _).sqrt
  have hfm : Measurable (finiteMean ℝ : (κ → ℝ) → ℝ) := by
    have : (finiteMean ℝ : (κ → ℝ) → ℝ) = fun y => (Fintype.card κ : ℝ)⁻¹ • ∑ i, y i :=
      funext fun y => finiteMean_eq_inv_smul_sum y
    rw [this]; fun_prop
  have hmean : ∀ (z : κ → ℝ) (m : ℝ), finiteMean ℝ (fun i => z i + m) = finiteMean ℝ z + m := by
    intro z m
    rw [finiteMean_eq_inv_smul_sum, finiteMean_eq_inv_smul_sum, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, nsmul_eq_mul]
    field_simp
  have hshift : ∀ (z : κ → ℝ) (m : ℝ), q (fun i => z i + m) = q z := by
    intro z m
    simp only [hq, residualSumSquares_def, hmean, add_sub_add_right_eq_sub]
  have hpos : ∀ᵐ z ∂(Measure.pi fun _ : κ => gaussianReal 0 v), 0 < q z := by
    have h := (HasLaw.id (μ := Measure.pi fun _ : κ => gaussianReal 0 v)
      ).ae_pos_residualSumSquares_gaussianSample hv (by omega)
    filter_upwards [h] with z hz
    exact Real.sqrt_pos.2 (div_pos hz (mul_pos (by linarith) (by linarith)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_real_lt_mul_succ (Measure.pi fun _ : κ => gaussianReal 0 v)
      (fun z => finiteMean ℝ z + c * q z) ha) tendsto_const_nhds
    (fun j => ?_) (fun j => measureReal_le_one)
  set m : ℝ := -(a * ((j : ℝ) + 1)) with hm
  have hmp : MeasurePreserving (fun (z : κ → ℝ) i => z i + m)
      (Measure.pi fun _ : κ => gaussianReal 0 v) (Measure.pi fun _ : κ => gaussianReal m v) := by
    have h1 : MeasurePreserving (fun z : ℝ => z + m) (gaussianReal 0 v) (gaussianReal m v) :=
      ⟨by fun_prop, by rw [gaussianReal_map_add_const, zero_add]⟩
    exact measurePreserving_pi _ _ fun _ : κ => h1
  have hset : MeasurableSet {y : κ → ℝ | finiteMean ℝ y / q y < -c} :=
    measurableSet_lt (hfm.div hqm) measurable_const
  change _ ≤ (Measure.pi fun _ : κ => gaussianReal m v).real {y | finiteMean ℝ y / q y < -c}
  rw [← hmp.map_eq, map_measureReal_apply hmp.measurable hset]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hpos] with z hz hlt
  change finiteMean ℝ (fun i => z i + m) / q (fun i => z i + m) < -c
  have hlt' : finiteMean ℝ z + c * q z < a * ((j : ℝ) + 1) := hlt
  rw [hmean, hshift, div_lt_iff₀ hz]
  linarith

/-- **Equation (22), its size.** For `n ≥ 3` patients and `δ_L < δ_U`, the test that rejects when
`T_L > c` and `T_U < −c` has size exactly `P(t_{n−1} > c √((n − 1)/(n − 2)))`. The paper gives
`P(t_{n−1} > c)`, for `c = √(2F)` as `α′` and for `c = t_{α,n−1}` as `α`. -/
theorem chowShao_isSize (hκ : 3 ≤ Fintype.card κ) {δL δU : ℝ} (hδ : δL < δU) (c : ℝ) :
    IsSize (sampleLaw κ) (⋃ b, ratioNulls δL δU b) (⋂ b, ratioTests κ δL δU c b)
      ((studentTMeasure (Fintype.card κ - 1 : ℕ)).real (Set.Ioi (c * chowShaoScale κ))) := by
  classical
  set a := (studentTMeasure (Fintype.card κ - 1 : ℕ)).real (Set.Ioi (c * chowShaoScale κ))
  have hlev : ∀ b, IsLevel (sampleLaw κ) (ratioNulls δL δU b) (ratioTests κ δL δU c b) a := by
    rintro (_ | _) θ ⟨hS, -, hm⟩
    · exact chowShao_lower_le hκ hS (ratioVec_ne_zero _) hm c
    · exact chowShao_upper_le hκ hS (ratioVec_ne_zero _) hm c
  have hmeas : ∀ b, MeasurableSet (ratioTests κ δL δU c b) := by
    rintro (_ | _)
    · exact measurableSet_lt measurable_const (measurable_chowShaoT hκ _)
    · exact measurableSet_lt (measurable_chowShaoT hκ _) measurable_const
  -- the boundary points `μ = (j + 1)(δ_L, 1)`, with identity covariance
  set θs : ℕ → EuclideanSpace ℝ (Fin 2) × Matrix (Fin 2) (Fin 2) ℝ :=
    fun j => (!₂[δL * ((j : ℝ) + 1), (j : ℝ) + 1], 1) with hθs
  have hinner : ∀ δ j, ⟪ratioVec δ, (θs j).1⟫ = -((δ - δL) * ((j : ℝ) + 1)) := by
    intro δ j
    simp only [hθs, ratioVec, PiLp.inner_apply, Fin.sum_univ_two]
    simp
    ring
  have hL0 : ∀ j, ⟪ratioVec δL, (θs j).1⟫ = 0 := fun j => by rw [hinner]; ring
  have hPD : ∀ j, (θs j).2.PosDef := fun j => Matrix.PosDef.one
  refine iut_isSize_max (α := fun _ => a) _ _ hmeas hlev false (fun _ => le_rfl) θs
    (fun j => ⟨hPD j, ?_, (hL0 j).le⟩) ?_ ?_
  · simp only [hθs]
    simp
    positivity
  · exact tendsto_const_nhds.congr fun j =>
      (chowShao_lower_eq hκ (hPD j) (ratioVec_ne_zero _) (hL0 j) c).symm
  · rintro (_ | _) hb
    · exact absurd rfl hb
    have hv := Real.toNNReal_pos.2 (quadForm_pos (Matrix.PosDef.one (n := Fin 2) (R := ℝ))
      (ratioVec_ne_zero δU))
    refine (tendsto_stat_lt hκ hv (sub_pos.2 hδ) c).congr fun j => ?_
    have h := hasLaw_project (κ := κ) (hPD j).posSemidef (ratioVec δU)
    rw [hinner] at h
    have hset : MeasurableSet {y : κ → ℝ | finiteMean ℝ y / √(residualSumSquares y /
        ((Fintype.card κ : ℝ) * ((Fintype.card κ : ℝ) - 2))) < -c} := by
      have h1 : Measurable (residualSumSquares : (κ → ℝ) → ℝ) :=
        continuous_residualSumSquares.measurable
      have h2 : (finiteMean ℝ : (κ → ℝ) → ℝ) = fun y => (Fintype.card κ : ℝ)⁻¹ • ∑ i, y i :=
        funext fun y => finiteMean_eq_inv_smul_sum y
      have h3 : Measurable (finiteMean ℝ : (κ → ℝ) → ℝ) := by rw [h2]; fun_prop
      exact measurableSet_lt (h3.div (h1.div_const _).sqrt) measurable_const
    rw [← h.measureReal_eq (p := fun y => finiteMean ℝ y / √(residualSumSquares y /
      ((Fintype.card κ : ℝ) * ((Fintype.card κ : ℝ) - 2))) < -c) hset]
    simp only [ratioTests, chowShaoT_eq]

/-- **Equation (22): the recommended test is not size `α`.** With a positive critical value `c`
such that `P(t_{n−1} > c) = α`, the test has size strictly below `α`. -/
theorem chowShao_not_isSize (hκ : 3 ≤ Fintype.card κ) {δL δU : ℝ} (hδ : δL < δU) {c α : ℝ}
    (hc : 0 < c) (hα : (studentTMeasure (Fintype.card κ - 1 : ℕ)).real (Set.Ioi c) = α) :
    (∃ β < α, IsSize (sampleLaw κ) (⋃ b, ratioNulls δL δU b)
      (⋂ b, ratioTests κ δL δU c b) β) ∧
    ¬ IsSize (sampleLaw κ) (⋃ b, ratioNulls δL δU b) (⋂ b, ratioTests κ δL δU c b) α := by
  have hν : (0 : ℝ) < (Fintype.card κ - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have h := chowShao_isSize hκ hδ c
  have hlt := studentT_Ioi_lt hν (lt_mul_of_one_lt_right hc (one_lt_chowShaoScale (κ := κ) hκ))
  rw [hα] at hlt
  exact ⟨⟨_, hlt, h⟩, fun h' => hlt.ne (h.unique h')⟩

/-- **Equation (22), corrected.** With critical value `c √((n − 2)/(n − 1))`, where
`P(t_{n−1} > c) = α`, the test has size exactly `α`. -/
theorem chowShao_corrected_isSize (hκ : 3 ≤ Fintype.card κ) {δL δU : ℝ} (hδ : δL < δU) {c α : ℝ}
    (hα : (studentTMeasure (Fintype.card κ - 1 : ℕ)).real (Set.Ioi c) = α) :
    IsSize (sampleLaw κ) (⋃ b, ratioNulls δL δU b)
      (⋂ b, ratioTests κ δL δU (c / chowShaoScale κ) b) α := by
  have h := chowShao_isSize hκ hδ (c / chowShaoScale κ)
  rwa [div_mul_cancel₀ _ (zero_lt_one.trans (one_lt_chowShaoScale (κ := κ) hκ)).ne', hα] at h

/-! ### Equation (24): the confidence region -/

/-- The printed acceptance region of `θ = θ₀`, a set of values of `(θ̂, Σ̂)`, with `n` the sample
size and `t` the critical value. -/
def accept24 (n t : ℝ) (θ₀ : EuclideanSpace ℝ ι) : Set (EuclideanSpace ℝ ι × Matrix ι ι ℝ) :=
  {p | -t < ⟪θ₀, p.1 - θ₀⟫ / √(quadForm p.2 θ₀ / n)}

/-- The confidence region (24). -/
def region24 (n t : ℝ) (p : EuclideanSpace ℝ ι × Matrix ι ι ℝ) : Set (EuclideanSpace ℝ ι) :=
  {θ | ⟪θ, θ⟫ / √(quadForm p.2 θ / n) < ⟪θ, p.1⟫ / √(quadForm p.2 θ / n) + t}

omit [DecidableEq ι] in
/-- **Equation (24), the inversion.** `(θ̂, Σ̂) ∈ A(θ)` exactly when `θ ∈ C(θ̂, Σ̂)`. -/
theorem mem_accept24_iff (n t : ℝ) (p : EuclideanSpace ℝ ι × Matrix ι ι ℝ)
    (θ : EuclideanSpace ℝ ι) : p ∈ accept24 n t θ ↔ θ ∈ region24 n t p := by
  simp only [accept24, region24, Set.mem_ofPred_eq, inner_sub_right, sub_div]
  constructor <;> intro h <;> linarith

/-- **Equation (24), the coverage.** For `n ≥ 2` draws from a normal law with mean `θ` and positive
definite covariance matrix, and `P(t_{n−1} > t) = α`, the region (24) covers `θ` with probability
exactly `1 − α` when `θ ≠ 0`, and at least `1 − α` at every `θ` when `t > 0` (at `θ = 0` the
region's ratios are `0/0`, read as `0`, so `0` always belongs). -/
theorem coverage_region24 (hκ : 2 ≤ Fintype.card κ) {θ : EuclideanSpace ℝ ι × Matrix ι ι ℝ}
    (hS : θ.2.PosDef) {t α : ℝ}
    (hα : (studentTMeasure (Fintype.card κ - 1 : ℕ)).real (Set.Ioi t) = α) :
    (θ.1 ≠ 0 → (sampleLaw κ θ).real
      {x | θ.1 ∈ region24 (Fintype.card κ) t (sampleMean x, sampleCov x)} = 1 - α) ∧
    (0 < t → 1 - α ≤ (sampleLaw κ θ).real
      {x | θ.1 ∈ region24 (Fintype.card κ) t (sampleMean x, sampleCov x)}) := by
  have hν : (0 : ℝ) < (Fintype.card κ - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hne : θ.1 ≠ 0 → (sampleLaw κ θ).real
      {x | θ.1 ∈ region24 (Fintype.card κ) t (sampleMean x, sampleCov x)} = 1 - α := by
    intro h0
    have := isProbabilityMeasure_studentTMeasure hν
    have h := (hasLaw_project (κ := κ) hS.posSemidef θ.1).studentizedMean_gaussianSample
      (Real.toNNReal_pos.2 (quadForm_pos hS h0)) hκ
    have hset : {x : κ → EuclideanSpace ℝ ι |
        θ.1 ∈ region24 (Fintype.card κ) t (sampleMean x, sampleCov x)} =
        {x | -t < studentizedMean ⟪θ.1, θ.1⟫ (project θ.1 x)} := by
      ext x
      have hR := residualSumSquares_nonneg (project θ.1 x)
      have hq : quadForm (sampleCov x) θ.1 =
          residualSumSquares (project θ.1 x) / (Fintype.card κ - 1 : ℕ) := by
        rw [← quadForm_crossProducts, quadForm, quadForm, sampleCov, smul_mulVec,
          dotProduct_smul,
          smul_eq_mul, div_eq_inv_mul]
      have hmem : (θ.1 ∈ region24 (Fintype.card κ) t (sampleMean x, sampleCov x)) ↔
          -t < ⟪θ.1, sampleMean x - θ.1⟫ / √(quadForm (sampleCov x) θ.1 / Fintype.card κ) :=
        (mem_accept24_iff _ _ _ _).symm
      rw [Set.mem_ofPred_eq, hmem, Set.mem_ofPred_eq, hq, inner_sub_right, inner_sampleMean,
        studentizedMean_def,
        Real.sqrt_div (div_nonneg hR hν.le) (Fintype.card κ : ℝ), div_div_eq_mul_div,
        mul_comm (√(Fintype.card κ : ℝ))]
    rw [hset, h.measureReal_eq (p := fun y => -t < y) measurableSet_Ioi, Set.Ioi_def,
      ← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, studentT_Iic_neg hν, hα]
  refine ⟨hne, fun ht => ?_⟩
  by_cases h0 : θ.1 = 0
  · have : {x : κ → EuclideanSpace ℝ ι |
        θ.1 ∈ region24 (Fintype.card κ) t (sampleMean x, sampleCov x)} = Set.univ := by
      ext x; simp [region24, h0, ht]
    rw [this, probReal_univ]
    linarith [hα ▸ (measureReal_nonneg : 0 ≤ (studentTMeasure _).real (Set.Ioi t))]
  · exact (hne h0).ge

end BergerHsu
end ExperimentLib
