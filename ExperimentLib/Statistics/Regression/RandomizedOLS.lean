module

public import PaperLib.Statistics.LinearModel.RobustVariance
public import PaperLib.Probability.CentralLimitTheorem.FinitePopulationMoments
public import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.InProbability
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Least squares under randomization: coefficients and sandwich variances

A finite population of units is randomized to finitely many arms `g`. Unit `i` has a fixed row of
regressors `f g i` and a fixed outcome `y g i` for each arm; the experimenter observes the row and
the outcome of the arm the unit is assigned to, and runs ordinary least squares. Neither the
regression model nor any superpopulation is assumed: the assignment is the only randomness.

Along a sequence of populations with bounded fourth moments and convergent second moments, and
under any design that satisfies a law of large numbers within arms (`ArmLLN`), the coefficients
converge in probability to the solution of the limiting normal equations, and the scaled
Eicker-Huber-White variance of a coefficient whose influence is constant within arms converges in
probability. The weights of a weighted regression can be absorbed in `f` and `y`.

## Main definitions

* `armShare Z g q`: the total of `q` over the units in arm `g`, divided by the population size.
* `ArmLLN P Z p`: the law of large numbers within arms, with limiting arm shares `p`.
* `armRows`, `armResponse`: the observed regressors and outcomes.
* `RandomizedOLSLimits`: the conditions on the sequence of populations.

## Main results

* `RandomizedOLSLimits.tendstoInProbability_olsEstimate`: the coefficients converge.
* `RandomizedOLSLimits.tendstoInProbability_hcCovMatrix`: `n` times the sandwich variance
  converges.

## References

* [lin2013]
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory TauCeti
open scoped Topology Matrix Matrix.Norms.Elementwise

namespace ExperimentLib.Statistics.Regression

section Defs

variable {G D ι : Type*} [DecidableEq G] [Fintype ι]

/-- The total of `q` over the units that `Z` assigns to arm `g`, divided by the number of all
units. -/
noncomputable def armShare (Z : ι → G) (g : G) (q : ι → ℝ) : ℝ :=
  (∑ i, if Z i = g then q i else 0) / (Fintype.card ι : ℝ)

/-- The observed regressors: unit `i` contributes the row `f (Z i) i`. -/
def armRows (f : G → ι → D → ℝ) (Z : ι → G) : Matrix ι D ℝ :=
  Matrix.of fun i d ↦ f (Z i) i d

omit [DecidableEq G] [Fintype ι] in
@[simp] lemma armRows_apply (f : G → ι → D → ℝ) (Z : ι → G) (i : ι) (d : D) :
    armRows f Z i d = f (Z i) i d := rfl

/-- The observed outcomes: unit `i` contributes `y (Z i) i`. -/
def armResponse (y : G → ι → ℝ) (Z : ι → G) : ι → ℝ := fun i ↦ y (Z i) i

omit [DecidableEq G] [Fintype ι] in
@[simp] lemma armResponse_apply (y : G → ι → ℝ) (Z : ι → G) (i : ι) :
    armResponse y Z i = y (Z i) i := rfl

lemma armShare_mono (Z : ι → G) (g : G) {q r : ι → ℝ} (h : ∀ i, q i ≤ r i) :
    armShare Z g q ≤ armShare Z g r := by
  unfold armShare
  gcongr with i
  split_ifs
  · exact h i
  · exact le_rfl

lemma armShare_sub (Z : ι → G) (g : G) (q r : ι → ℝ) :
    armShare Z g (fun i ↦ q i - r i) = armShare Z g q - armShare Z g r := by
  unfold armShare
  rw [← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp

lemma armShare_const_mul (Z : ι → G) (g : G) (c : ℝ) (q : ι → ℝ) :
    armShare Z g (fun i ↦ c * q i) = c * armShare Z g q := by
  unfold armShare
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp

lemma abs_armShare_le (Z : ι → G) (g : G) (q : ι → ℝ) :
    |armShare Z g q| ≤ fpMean fun i ↦ |q i| := by
  unfold armShare
  rw [fpMean_def, abs_div, Nat.abs_cast]
  gcongr
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  split_ifs
  · exact le_rfl
  · simp

/-- A population average of a function of the assigned arm splits into arm totals. -/
lemma sum_div_card_eq_sum_armShare [Fintype G] (Z : ι → G) (h : G → ι → ℝ) :
    (∑ i, h (Z i) i) / (Fintype.card ι : ℝ) = ∑ g, armShare Z g (h g) := by
  unfold armShare
  rw [← Finset.sum_div, Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by simp

end Defs

section Sequence

variable {G D : Type*} [Fintype G] [DecidableEq G] [Fintype D] [DecidableEq D]
  {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : ∀ n, Measure (Ω n)} {Z : ∀ n, Ω n → ι n → G} {p : G → ℝ}

/-- The law of large numbers within arms: if the second moments of `q n` over the population are
bounded and its population mean converges to `l`, the total of `q n` over arm `g`, divided by the
population size, converges in probability to `p g * l`. -/
def ArmLLN (P : ∀ n, Measure (Ω n)) (Z : ∀ n, Ω n → ι n → G) (p : G → ℝ) : Prop :=
  ∀ (g : G) (q : ∀ n, ι n → ℝ) (K l : ℝ), (∀ n, fpMean (fun i ↦ q n i ^ 2) ≤ K) →
    Tendsto (fun n ↦ fpMean (q n)) atTop (𝓝 l) →
    TendstoInProbability P (fun n ω ↦ armShare (Z n ω) g (q n)) atTop (p g * l)

/-- Conditions on a sequence of finite populations with regressors `f g n i` and outcomes
`y g n i` in arm `g`: bounded fourth moments, convergent second moments of the regressors with an
invertible limit across arms, and a coefficient vector `β` that solves the limiting normal
equations. -/
structure RandomizedOLSLimits (f : G → ∀ n, ι n → D → ℝ) (y : G → ∀ n, ι n → ℝ) (p : G → ℝ)
    (Γ : G → Matrix D D ℝ) (β : D → ℝ) : Prop where
  bound_f : ∃ K, ∀ g n d, fpMean (fun i ↦ f g n i d ^ 4) ≤ K
  bound_y : ∃ K, ∀ g n, fpMean (fun i ↦ y g n i ^ 4) ≤ K
  gram : ∀ g d d', Tendsto (fun n ↦ fpMean fun i ↦ f g n i d * f g n i d') atTop
    (𝓝 (Γ g d d'))
  isUnit : IsUnit (∑ g, p g • Γ g).det
  normal : ∃ r : G → D → ℝ,
    (∀ g d, Tendsto (fun n ↦ fpMean fun i ↦ f g n i d * (y g n i - f g n i ⬝ᵥ β)) atTop
      (𝓝 (r g d))) ∧ ∀ d, ∑ g, p g * r g d = 0

omit [Fintype G] [DecidableEq G] [DecidableEq D] [Fintype D] in
/-- A real sequence dominated by one that tends to zero in probability tends to zero in
probability. -/
lemma tendstoInProbability_zero_of_abs_le {X Y : ∀ n, Ω n → ℝ}
    (hY : TendstoInProbability P Y atTop 0) (h : ∀ᶠ n in atTop, ∀ ω, |X n ω| ≤ Y n ω) :
    TendstoInProbability P X atTop 0 := by
  refine tendstoInProbability_iff_dist.2 fun ε hε ↦ ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendstoInProbability_iff_dist.1 hY ε hε) (.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [h] with n hn
  refine measure_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero] at hω ⊢
  exact hω.trans ((hn ω).trans (le_abs_self _))

omit [Fintype G] [DecidableEq G] [DecidableEq D] [Fintype D] in
/-- Convergence in probability depends only on eventual values. -/
lemma tendstoInProbability_congr {E : Type*} [PseudoMetricSpace E] {X Y : ∀ n, Ω n → E} {c : E}
    (hX : TendstoInProbability P X atTop c) (h : ∀ᶠ n in atTop, ∀ ω, X n ω = Y n ω) :
    TendstoInProbability P Y atTop c := by
  refine tendstoInProbability_iff_dist.2 fun ε hε ↦
    (tendstoInProbability_iff_dist.1 hX ε hε).congr' ?_
  filter_upwards [h] with n hn
  simp only [hn]

omit [Fintype G] [DecidableEq G] [DecidableEq D] [Fintype D] in
/-- Convergence in probability depends only on eventual values, up to null sets. -/
lemma tendstoInProbability_congr_ae {E : Type*} [PseudoMetricSpace E] {X Y : ∀ n, Ω n → E} {c : E}
    (hX : TendstoInProbability P X atTop c) (h : ∀ᶠ n in atTop, ∀ᵐ ω ∂P n, X n ω = Y n ω) :
    TendstoInProbability P Y atTop c := by
  refine tendstoInProbability_iff_dist.2 fun ε hε ↦
    (tendstoInProbability_iff_dist.1 hX ε hε).congr' ?_
  filter_upwards [h] with n hn
  refine measure_congr ?_
  filter_upwards [hn] with ω hω
  rw [hω]

omit [Fintype G] [DecidableEq G] [DecidableEq D] [Fintype D] in
/-- A deterministic convergent sequence converges in probability. -/
lemma tendstoInProbability_of_tendsto {E : Type*} [PseudoMetricSpace E] {a : ℕ → E} {c : E}
    (h : Tendsto a atTop (𝓝 c)) : TendstoInProbability P (fun n _ ↦ a n) atTop c := by
  refine tendstoInProbability_iff_dist.2 fun ε hε ↦ ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(Metric.tendsto_nhds.1 h) ε hε] with n hn
  simp [not_le.2 hn]

omit [DecidableEq G] [DecidableEq D] [Fintype D] in
/-- Finite sums of real sequences converge in probability to the sum of the limits. -/
lemma tendstoInProbability_finset_sum {X : G → ∀ n, Ω n → ℝ} {c : G → ℝ}
    (h : ∀ g, TendstoInProbability P (X g) atTop (c g)) :
    TendstoInProbability P (fun n ω ↦ ∑ g, X g n ω) atTop (∑ g, c g) :=
  (tendstoInProbability_pi_iff (X := fun n ω g ↦ X g n ω) (c := c).2 h).continuousAt_comp
    (g := fun q : G → ℝ ↦ ∑ g, q g) (by fun_prop)

/-- The size of a unit's outcome and regressors in one arm. -/
noncomputable def rowSize {ι : Type*} (f : ι → D → ℝ) (y : ι → ℝ) (i : ι) : ℝ :=
  |y i| + ∑ d, |f i d|

section RowSize

variable {ι : Type*} (f : ι → D → ℝ) (y : ι → ℝ)

omit [DecidableEq D] in
lemma rowSize_nonneg (i : ι) : 0 ≤ rowSize f y i := by unfold rowSize; positivity

omit [DecidableEq D] in
lemma abs_dotProduct_le (i : ι) (v : D → ℝ) : |f i ⬝ᵥ v| ≤ ‖v‖ * rowSize f y i := by
  unfold rowSize dotProduct
  calc |∑ d, f i d * v d| ≤ ∑ d, |f i d * v d| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d, ‖v‖ * |f i d| := Finset.sum_le_sum fun d _ ↦ by
        rw [abs_mul, mul_comm]
        gcongr
        exact norm_le_pi_norm v d
    _ = ‖v‖ * ∑ d, |f i d| := by rw [Finset.mul_sum]
    _ ≤ _ := by gcongr; linarith [abs_nonneg (y i)]

omit [DecidableEq D] in
lemma abs_le_rowSize (i : ι) (d : D) : |f i d| ≤ rowSize f y i := by
  unfold rowSize
  have := Finset.single_le_sum (f := fun d ↦ |f i d|) (fun d _ ↦ abs_nonneg _) (Finset.mem_univ d)
  linarith [abs_nonneg (y i)]

omit [DecidableEq D] in
lemma abs_residual_le (i : ι) (v : D → ℝ) :
    |y i - f i ⬝ᵥ v| ≤ (1 + ‖v‖) * rowSize f y i := by
  have h1 := abs_dotProduct_le f y i v
  have h2 : |y i| ≤ rowSize f y i := by
    unfold rowSize
    linarith [Finset.sum_nonneg fun d (_ : d ∈ Finset.univ) ↦ abs_nonneg (f i d)]
  linarith [abs_sub (y i) (f i ⬝ᵥ v)]

omit [DecidableEq D] in
lemma rowSize_pow_four_le (i : ι) :
    rowSize f y i ^ 4 ≤ ((Fintype.card D : ℝ) + 1) ^ 3 * (y i ^ 4 + ∑ d, f i d ^ 4) := by
  have h := pow_sum_div_card_le_sum_pow (s := (Finset.univ : Finset (Option D)))
    (f := fun o ↦ o.elim |y i| fun d ↦ |f i d|)
    (fun o _ ↦ by cases o <;> simp) 3
  simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, Finset.card_univ,
    Fintype.card_option, Nat.reduceAdd, Even.pow_abs (show Even 4 by decide)] at h
  rw [div_le_iff₀ (by positivity)] at h
  unfold rowSize
  push_cast at h
  linarith

end RowSize

variable {f : G → ∀ n, ι n → D → ℝ} {y : G → ∀ n, ι n → ℝ} {Γ : G → Matrix D D ℝ} {β : D → ℝ}

omit [DecidableEq G] [Fintype D] [DecidableEq D] [Fintype G] in
lemma fpMean_mono {ι : Type*} [Fintype ι] {q r : ι → ℝ} (h : ∀ i, q i ≤ r i) :
    fpMean q ≤ fpMean r := by
  rw [fpMean_def, fpMean_def]
  gcongr with i
  exact h i

omit [DecidableEq G] in
lemma RandomizedOLSLimits.exists_rowSize_bound (h : RandomizedOLSLimits f y p Γ β) :
    ∃ K, 0 ≤ K ∧ ∀ g n, fpMean (fun i ↦ rowSize (f g n) (y g n) i ^ 4) ≤ K := by
  obtain ⟨K₁, h₁⟩ := h.bound_f
  obtain ⟨K₂, h₂⟩ := h.bound_y
  refine ⟨((Fintype.card D : ℝ) + 1) ^ 3 * (|K₂| + Fintype.card D * |K₁|), by positivity,
    fun g n ↦ ?_⟩
  refine (fpMean_mono fun i ↦ rowSize_pow_four_le (f g n) (y g n) i).trans ?_
  have : fpMean (fun i ↦ ((Fintype.card D : ℝ) + 1) ^ 3 *
      (y g n i ^ 4 + ∑ d, f g n i d ^ 4)) = ((Fintype.card D : ℝ) + 1) ^ 3 *
      (fpMean (fun i ↦ y g n i ^ 4) + ∑ d, fpMean fun i ↦ f g n i d ^ 4) := by
    simp only [fpMean_def]
    rw [← Finset.sum_div, ← add_div, ← mul_div_assoc, ← Finset.mul_sum, Finset.sum_add_distrib]
    congr 3
    exact Finset.sum_comm
  rw [this]
  gcongr
  · exact (h₂ g n).trans (le_abs_self _)
  · refine (Finset.sum_le_sum fun d _ ↦ (h₁ g n d).trans (le_abs_self _)).trans ?_
    simp

omit [Fintype D] [DecidableEq D] in
/-- The Gram matrix divided by the population size. -/
lemma smul_gramMatrix_armRows {ι : Type*} [Fintype ι] (f : G → ι → D → ℝ) (Z : ι → G) (d d' : D) :
    ((Fintype.card ι : ℝ)⁻¹ • gramMatrix (armRows f Z)) d d' =
      ∑ g, armShare Z g fun i ↦ f g i d * f g i d' := by
  rw [← sum_div_card_eq_sum_armShare Z fun g i ↦ f g i d * f g i d']
  simp [Matrix.smul_apply, gramMatrix_apply, div_eq_inv_mul]

omit [DecidableEq D] in
lemma smul_transpose_mulVec_armRows {ι : Type*} [Fintype ι] (f : G → ι → D → ℝ) (y : G → ι → ℝ)
    (Z : ι → G) (β : D → ℝ) (d : D) :
    ((Fintype.card ι : ℝ)⁻¹ •
      ((armRows f Z)ᵀ *ᵥ (armResponse y Z - armRows f Z *ᵥ β))) d =
      ∑ g, armShare Z g fun i ↦ f g i d * (y g i - f g i ⬝ᵥ β) := by
  rw [← sum_div_card_eq_sum_armShare Z fun g i ↦ f g i d * (y g i - f g i ⬝ᵥ β)]
  simp [Matrix.mulVec, dotProduct, div_eq_inv_mul]

omit [Fintype G] [DecidableEq G] in
/-- The inverse of a matrix is continuous at an invertible matrix. -/
lemma continuousAt_matrix_inv {A : Matrix D D ℝ} (hA : IsUnit A.det) :
    ContinuousAt (fun B : Matrix D D ℝ ↦ B⁻¹) A := by
  have h : (fun B : Matrix D D ℝ ↦ B⁻¹) = fun B ↦ (B.det)⁻¹ • B.adjugate := by
    ext1 B
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [h]
  exact ((Continuous.matrix_det continuous_id).continuousAt.inv₀ hA.ne_zero).smul
    (Continuous.matrix_adjugate continuous_id).continuousAt

omit [Fintype G] [DecidableEq G] [DecidableEq D] [Fintype D] in
lemma inv_smul_matrix_inv [Fintype D] [DecidableEq D] (A : Matrix D D ℝ) {c : ℝ} (hc : c ≠ 0) :
    (c⁻¹ • A)⁻¹ = c • A⁻¹ := by
  by_cases hA : IsUnit A.det
  · have := Matrix.inv_smul' A (Units.mk0 c⁻¹ (inv_ne_zero hc)) hA
    simpa [Units.smul_def] using this
  · have h1 : ¬ IsUnit (c⁻¹ • A).det := by
      rw [Matrix.det_smul, isUnit_iff_ne_zero, not_not]
      rw [isUnit_iff_ne_zero, not_not] at hA
      simp [hA]
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hA, Matrix.nonsing_inv_apply_not_isUnit _ h1,
      smul_zero]

/-- The scaled Gram matrix converges in probability to the limit across arms. -/
lemma RandomizedOLSLimits.tendstoInProbability_gram
    (h : RandomizedOLSLimits f y p Γ β) (hZ : ArmLLN P Z p) :
    TendstoInProbability P (fun n ω ↦ (Fintype.card (ι n) : ℝ)⁻¹ •
      gramMatrix (armRows (fun g ↦ f g n) (Z n ω))) atTop (∑ g, p g • Γ g) := by
  obtain ⟨K, -, hK⟩ := h.exists_rowSize_bound
  refine tendstoInProbability_pi_iff.2 fun d ↦ tendstoInProbability_pi_iff.2 fun d' ↦ ?_
  have hlim : (∑ g, p g • Γ g) d d' = ∑ g, p g * Γ g d d' := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hlim]
  refine tendstoInProbability_congr (tendstoInProbability_finset_sum fun g ↦
    hZ g (fun n i ↦ f g n i d * f g n i d') K _ (fun n ↦ ?_) (h.gram g d d'))
    (.of_forall fun n ω ↦ (smul_gramMatrix_armRows _ _ d d').symm)
  refine (fpMean_mono fun i ↦ ?_).trans (hK g n)
  have h1 := abs_le_rowSize (f g n) (y g n) i d
  have h2 := abs_le_rowSize (f g n) (y g n) i d'
  calc (f g n i d * f g n i d') ^ 2 = |f g n i d| ^ 2 * |f g n i d'| ^ 2 := by
        rw [sq_abs, sq_abs, mul_pow]
    _ ≤ rowSize (f g n) (y g n) i ^ 2 * rowSize (f g n) (y g n) i ^ 2 := by gcongr
    _ = _ := by ring

/-- The probability that the regressors are collinear tends to zero. -/
lemma RandomizedOLSLimits.tendsto_measure_not_isUnit
    (h : RandomizedOLSLimits f y p Γ β) (hZ : ArmLLN P Z p)
    (hι : ∀ᶠ n in atTop, 0 < Fintype.card (ι n)) :
    Tendsto (fun n ↦ P n {ω | ¬ IsUnit (gramMatrix (armRows (fun g ↦ f g n) (Z n ω))).det})
      atTop (𝓝 0) := by
  have hd := (h.tendstoInProbability_gram hZ).continuousAt_comp
    (g := fun B : Matrix D D ℝ ↦ B.det) (Continuous.matrix_det continuous_id).continuousAt
  have hpos : 0 < |(∑ g, p g • Γ g).det| := abs_pos.2 h.isUnit.ne_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendstoInProbability_iff_dist.1 hd _ hpos) (.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hι] with n hn
  refine measure_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq, isUnit_iff_ne_zero, not_not] at hω ⊢
  rw [Matrix.det_smul, hω, mul_zero, Real.dist_eq, zero_sub, abs_neg]

/-- The normal equations hold in the limit. -/
lemma RandomizedOLSLimits.tendstoInProbability_score
    (h : RandomizedOLSLimits f y p Γ β) (hZ : ArmLLN P Z p) :
    TendstoInProbability P (fun n ω ↦ (Fintype.card (ι n) : ℝ)⁻¹ •
      ((armRows (fun g ↦ f g n) (Z n ω))ᵀ *ᵥ (armResponse (fun g ↦ y g n) (Z n ω) -
        armRows (fun g ↦ f g n) (Z n ω) *ᵥ β))) atTop 0 := by
  obtain ⟨K, -, hK⟩ := h.exists_rowSize_bound
  obtain ⟨r, hr, hr0⟩ := h.normal
  refine tendstoInProbability_pi_iff.2 fun d ↦ ?_
  simp only [smul_transpose_mulVec_armRows, Pi.zero_apply]
  rw [← hr0 d]
  refine tendstoInProbability_finset_sum fun g ↦
    hZ g _ ((1 + ‖β‖) ^ 2 * K) _ (fun n ↦ ?_) (hr g d)
  have h3 : fpMean (fun i ↦ (1 + ‖β‖) ^ 2 * rowSize (f g n) (y g n) i ^ 4) ≤
      (1 + ‖β‖) ^ 2 * K := by
    have := fpMean_smul ((1 + ‖β‖) ^ 2) fun i ↦ rowSize (f g n) (y g n) i ^ 4
    simp only [Pi.smul_def, smul_eq_mul] at this
    rw [this]
    gcongr
    exact hK g n
  refine (fpMean_mono fun i ↦ ?_).trans h3
  have h1 := abs_le_rowSize (f g n) (y g n) i d
  have h2 := abs_residual_le (f g n) (y g n) i β
  calc (f g n i d * (y g n i - f g n i ⬝ᵥ β)) ^ 2
      = |f g n i d| ^ 2 * |y g n i - f g n i ⬝ᵥ β| ^ 2 := by rw [sq_abs, sq_abs, mul_pow]
    _ ≤ rowSize (f g n) (y g n) i ^ 2 * ((1 + ‖β‖) * rowSize (f g n) (y g n) i) ^ 2 := by
        gcongr
    _ = _ := by ring

/-- **Consistency of least squares under randomization.** The coefficients converge in
probability to the solution `β` of the limiting normal equations. -/
theorem RandomizedOLSLimits.tendstoInProbability_olsEstimate
    (h : RandomizedOLSLimits f y p Γ β) (hZ : ArmLLN P Z p)
    (hι : ∀ᶠ n in atTop, 0 < Fintype.card (ι n)) :
    TendstoInProbability P (fun n ω ↦ multipleOlsEstimate
      (armRows (fun g ↦ f g n) (Z n ω)) (armResponse (fun g ↦ y g n) (Z n ω))) atTop β := by
  set A : Matrix D D ℝ := ∑ g, p g • Γ g with hA
  have hcont : ContinuousAt (fun B : Matrix D D ℝ × (D → ℝ) ↦ B.1⁻¹ *ᵥ (B.2 + B.1 *ᵥ β))
      (A, 0) := by
    have h1 : ContinuousAt (fun B : Matrix D D ℝ × (D → ℝ) ↦ B.1⁻¹) (A, 0) :=
      ContinuousAt.comp (f := Prod.fst) (continuousAt_matrix_inv h.isUnit) continuousAt_fst
    have h2 : Continuous fun B : Matrix D D ℝ × (D → ℝ) ↦ B.2 + B.1 *ᵥ β :=
      continuous_snd.add (continuous_fst.matrix_mulVec continuous_const)
    have h3 : Continuous fun q : Matrix D D ℝ × (D → ℝ) ↦ q.1 *ᵥ q.2 :=
      continuous_fst.matrix_mulVec continuous_snd
    exact h3.continuousAt.comp (h1.prodMk h2.continuousAt)
  have key := ((h.tendstoInProbability_gram hZ).prodMk
    (h.tendstoInProbability_score hZ)).continuousAt_comp hcont
  simp only [zero_add] at key
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ h.isUnit, Matrix.one_mulVec] at key
  refine tendstoInProbability_congr key ?_
  filter_upwards [hι] with n hn ω
  have hc : (Fintype.card (ι n) : ℝ) ≠ 0 := by positivity
  rw [inv_smul_matrix_inv _ hc, multipleOlsEstimate_def, Matrix.mulVec_sub, smul_sub,
    Matrix.mulVec_mulVec, ← gramMatrix_def, Matrix.smul_mulVec, Matrix.smul_mulVec,
    sub_add_cancel, Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]

/-- The influence vector `n (X'X)⁻¹ e` of a coefficient converges in probability. -/
lemma RandomizedOLSLimits.tendstoInProbability_influence
    (h : RandomizedOLSLimits f y p Γ β) (hZ : ArmLLN P Z p)
    (hι : ∀ᶠ n in atTop, 0 < Fintype.card (ι n)) {u e : D → ℝ}
    (hu : (∑ g, p g • Γ g) *ᵥ u = e) :
    TendstoInProbability P (fun n ω ↦ (Fintype.card (ι n) : ℝ) •
      ((gramMatrix (armRows (fun g ↦ f g n) (Z n ω)))⁻¹ *ᵥ e)) atTop u := by
  have hcont : ContinuousAt (fun B : Matrix D D ℝ ↦ B⁻¹ *ᵥ e) (∑ g, p g • Γ g) :=
    ((continuous_id.matrix_mulVec continuous_const).continuousAt
      (x := (∑ g, p g • Γ g)⁻¹)).comp (continuousAt_matrix_inv h.isUnit)
  have key := (h.tendstoInProbability_gram hZ).continuousAt_comp hcont
  rw [← hu, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ h.isUnit, Matrix.one_mulVec] at key
  rw [← hu]
  refine tendstoInProbability_congr key ?_
  filter_upwards [hι] with n hn ω
  rw [inv_smul_matrix_inv _ (by positivity), Matrix.smul_mulVec]

/-- The scaled sandwich variance of a coefficient, as a sum over arms. -/
lemma card_mul_hcCovMatrix_zero_apply {ι : Type*} [Fintype ι] (f : G → ι → D → ℝ)
    (y : G → ι → ℝ) (Z : ι → G) (d : D) (hι : 0 < Fintype.card ι) :
    (Fintype.card ι : ℝ) * hcCovMatrix 0 (armRows f Z) (armResponse y Z) d d =
      ∑ g, armShare Z g fun i ↦
        (y g i - f g i ⬝ᵥ multipleOlsEstimate (armRows f Z) (armResponse y Z)) ^ 2 *
          (f g i ⬝ᵥ ((Fintype.card ι : ℝ) •
            ((gramMatrix (armRows f Z))⁻¹ *ᵥ Pi.single d 1))) ^ 2 := by
  rw [← sum_div_card_eq_sum_armShare Z fun g i ↦
    (y g i - f g i ⬝ᵥ multipleOlsEstimate (armRows f Z) (armResponse y Z)) ^ 2 *
          (f g i ⬝ᵥ ((Fintype.card ι : ℝ) •
            ((gramMatrix (armRows f Z))⁻¹ *ᵥ Pi.single d 1))) ^ 2]
  have hq := hcCovMatrix_quadForm_eq 0 (armRows f Z) (armResponse y Z) (Pi.single d 1)
  have hd : (Pi.single d 1 : D → ℝ) ⬝ᵥ
      (hcCovMatrix 0 (armRows f Z) (armResponse y Z) *ᵥ Pi.single d 1) =
      hcCovMatrix 0 (armRows f Z) (armResponse y Z) d d := by
    simp
  rw [← hd, hq, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hc : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  have hrow : armRows f Z i = f (Z i) i := rfl
  rw [hcWeight_zero, multipleOlsResidual_apply, armResponse_apply, dotProduct_smul, hrow]
  have hm : (armRows f Z *ᵥ multipleOlsEstimate (armRows f Z) (armResponse y Z)) i =
      f (Z i) i ⬝ᵥ multipleOlsEstimate (armRows f Z) (armResponse y Z) := rfl
  rw [hm, smul_eq_mul]
  field_simp

omit [DecidableEq D] in
/-- A product of a squared residual and a squared influence, perturbed in both coefficients. -/
lemma abs_sq_mul_sq_sub_le {ι : Type*} (f : ι → D → ℝ) (y : ι → ℝ) (i : ι) (β β' u u' : D → ℝ) :
    |(y i - f i ⬝ᵥ β') ^ 2 * (f i ⬝ᵥ u') ^ 2 - (y i - f i ⬝ᵥ β) ^ 2 * (f i ⬝ᵥ u) ^ 2| ≤
      (‖β' - β‖ * (2 + ‖β'‖ + ‖β‖) * ‖u'‖ ^ 2 +
        (1 + ‖β‖) ^ 2 * (‖u' - u‖ * (‖u'‖ + ‖u‖))) * rowSize f y i ^ 4 := by
  set S := rowSize f y i
  have hS : 0 ≤ S := rowSize_nonneg f y i
  have e1 := abs_residual_le f y i β
  have e2 := abs_residual_le f y i β'
  have e3 := abs_dotProduct_le f y i u
  have e4 := abs_dotProduct_le f y i u'
  have e5 := abs_dotProduct_le f y i (β' - β)
  have e6 := abs_dotProduct_le f y i (u' - u)
  rw [dotProduct_sub] at e5 e6
  set r := y i - f i ⬝ᵥ β
  set r' := y i - f i ⬝ᵥ β'
  have e5' : |r' - r| ≤ ‖β' - β‖ * S := by
    rw [show r' - r = -(f i ⬝ᵥ β' - f i ⬝ᵥ β) by simp only [r, r']; ring, abs_neg]
    exact e5
  set w := f i ⬝ᵥ u
  set w' := f i ⬝ᵥ u'
  calc |r' ^ 2 * w' ^ 2 - r ^ 2 * w ^ 2|
      = |(r' - r) * (r' + r) * w' ^ 2 + r ^ 2 * ((w' - w) * (w' + w))| := by congr 1; ring
    _ ≤ |r' - r| * (|r'| + |r|) * |w'| ^ 2 + |r| ^ 2 * (|w' - w| * (|w'| + |w|)) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow]
        gcongr <;> exact abs_add_le _ _
    _ ≤ (‖β' - β‖ * S) * ((1 + ‖β'‖) * S + (1 + ‖β‖) * S) * (‖u'‖ * S) ^ 2 +
        ((1 + ‖β‖) * S) ^ 2 * ((‖u' - u‖ * S) * (‖u'‖ * S + ‖u‖ * S)) := by gcongr
    _ = _ := by ring

/-- **The sandwich variance under randomization.** Let `u` be the limiting influence vector of the
coefficient `d`, and suppose the influence `f g n i ⬝ᵥ u` is a constant `s g` within each arm.
If the mean squared residual about the limiting coefficients converges to `R g` in arm `g`, then
`n` times the Eicker-Huber-White variance of the coefficient converges in probability to
`∑ g, p g * (s g ^ 2 * R g)`. -/
theorem RandomizedOLSLimits.tendstoInProbability_hcCovMatrix
    (h : RandomizedOLSLimits f y p Γ β) (hZ : ArmLLN P Z p)
    (hι : ∀ᶠ n in atTop, 0 < Fintype.card (ι n)) {d : D} {u : D → ℝ}
    (hu : (∑ g, p g • Γ g) *ᵥ u = Pi.single d 1) {s R : G → ℝ}
    (hs : ∀ g n i, f g n i ⬝ᵥ u = s g)
    (hR : ∀ g, Tendsto (fun n ↦ fpMean fun i ↦ (y g n i - f g n i ⬝ᵥ β) ^ 2) atTop (𝓝 (R g))) :
    TendstoInProbability P (fun n ω ↦ (Fintype.card (ι n) : ℝ) *
      hcCovMatrix 0 (armRows (fun g ↦ f g n) (Z n ω))
        (armResponse (fun g ↦ y g n) (Z n ω)) d d) atTop (∑ g, p g * (s g ^ 2 * R g)) := by
  obtain ⟨K, hK0, hK⟩ := h.exists_rowSize_bound
  have hβ := h.tendstoInProbability_olsEstimate hZ hι
  have hinf := h.tendstoInProbability_influence hZ hι hu
  set b : ∀ n, Ω n → D → ℝ := fun n ω ↦ multipleOlsEstimate
      (armRows (fun g ↦ f g n) (Z n ω)) (armResponse (fun g ↦ y g n) (Z n ω)) with hb
  set v : ∀ n, Ω n → D → ℝ := fun n ω ↦ (Fintype.card (ι n) : ℝ) •
      ((gramMatrix (armRows (fun g ↦ f g n) (Z n ω)))⁻¹ *ᵥ Pi.single d 1) with hv
  let H : (D → ℝ) × (D → ℝ) → ℝ := fun q ↦
    ‖q.1 - β‖ * (2 + ‖q.1‖ + ‖β‖) * ‖q.2‖ ^ 2 +
        (1 + ‖β‖) ^ 2 * (‖q.2 - u‖ * (‖q.2‖ + ‖u‖))
  have hH : Continuous H := by fun_prop
  have hHlim := (hβ.prodMk hinf).continuousAt_comp (g := fun q ↦ Fintype.card G * (H q * K))
    (by fun_prop)
  have hH0 : Fintype.card G * (H (β, u) * K) = 0 := by simp [H]
  rw [hH0] at hHlim
  -- the leading term
  have hlead : TendstoInProbability P (fun n ω ↦ ∑ g, armShare (Z n ω) g fun i ↦
      (y g n i - f g n i ⬝ᵥ β) ^ 2 * (f g n i ⬝ᵥ u) ^ 2) atTop (∑ g, p g * (s g ^ 2 * R g)) := by
    refine tendstoInProbability_finset_sum fun g ↦ ?_
    refine hZ g _ (((1 + ‖β‖) ^ 2) ^ 2 * (s g ^ 2) ^ 2 * K) _ (fun n ↦ ?_) ?_
    · have h3 : fpMean (fun i ↦ ((1 + ‖β‖) ^ 2) ^ 2 * (s g ^ 2) ^ 2 *
          rowSize (f g n) (y g n) i ^ 4) ≤ ((1 + ‖β‖) ^ 2) ^ 2 * (s g ^ 2) ^ 2 * K := by
        have := fpMean_smul (((1 + ‖β‖) ^ 2) ^ 2 * (s g ^ 2) ^ 2)
          fun i ↦ rowSize (f g n) (y g n) i ^ 4
        simp only [Pi.smul_def, smul_eq_mul] at this
        rw [this]
        gcongr
        exact hK g n
      refine (fpMean_mono fun i ↦ ?_).trans h3
      have h2 := abs_residual_le (f g n) (y g n) i β
      calc ((y g n i - f g n i ⬝ᵥ β) ^ 2 * (f g n i ⬝ᵥ u) ^ 2) ^ 2
          = |y g n i - f g n i ⬝ᵥ β| ^ 4 * (s g ^ 2) ^ 2 := by
            rw [hs, Even.pow_abs (by decide)]; ring
        _ ≤ ((1 + ‖β‖) * rowSize (f g n) (y g n) i) ^ 4 * (s g ^ 2) ^ 2 := by gcongr
        _ = _ := by ring
    · refine ((hR g).const_mul (s g ^ 2)).congr fun n ↦ ?_
      have := fpMean_smul (s g ^ 2) fun i ↦ (y g n i - f g n i ⬝ᵥ β) ^ 2
      simp only [Pi.smul_def, smul_eq_mul] at this
      rw [← this]
      simp only [hs, mul_comm]
  have hrem : TendstoInProbability P (fun n ω ↦ (∑ g, armShare (Z n ω) g fun i ↦
      (y g n i - f g n i ⬝ᵥ b n ω) ^ 2 * (f g n i ⬝ᵥ v n ω) ^ 2) -
      ∑ g, armShare (Z n ω) g fun i ↦
      (y g n i - f g n i ⬝ᵥ β) ^ 2 * (f g n i ⬝ᵥ u) ^ 2) atTop 0 := by
    refine tendstoInProbability_zero_of_abs_le hHlim (.of_forall fun n ω ↦ ?_)
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← nsmul_eq_mul, ← Finset.card_univ]
    refine Finset.sum_le_card_nsmul _ _ _ fun g _ ↦ ?_
    rw [← armShare_sub]
    refine (abs_armShare_le _ _ _).trans ?_
    refine (fpMean_mono fun i ↦ abs_sq_mul_sq_sub_le (f g n) (y g n) i β (b n ω) u (v n ω)).trans ?_
    have := fpMean_smul (H (b n ω, v n ω)) fun i ↦ rowSize (f g n) (y g n) i ^ 4
    simp only [Pi.smul_def, smul_eq_mul] at this
    change fpMean (fun i ↦ H (b n ω, v n ω) * rowSize (f g n) (y g n) i ^ 4) ≤ _
    rw [this]
    have hHnn : 0 ≤ H (b n ω, v n ω) := by simp only [H]; positivity
    exact mul_le_mul_of_nonneg_left (hK g n) hHnn
  have hsum := hlead.add hrem
  rw [add_zero] at hsum
  refine tendstoInProbability_congr hsum ?_
  filter_upwards [hι] with n hn ω
  rw [card_mul_hcCovMatrix_zero_apply _ _ _ _ hn]
  simp only [hb, hv]
  ring

end Sequence

end ExperimentLib.Statistics.Regression
