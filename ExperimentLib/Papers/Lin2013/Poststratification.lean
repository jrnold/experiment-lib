module

public import ExperimentLib.Papers.Lin2013.Setup
public import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# Lin (2013): poststratification

Sections 2.2 and 6 of Lin (arXiv:1208.2301). The subgroups are the values of a categorical variable
`c : ι → Option κ`, and the covariates are the indicators of the values `some k`; `none` is the
reference category.

## Main definitions

* `indicators`, `cell`, `cellMean`, `postStrat`, `stratifiedSet`.

## Main results

* `ateInteract_eq_postStrat`: the interacted estimator is the poststratified estimator.
* `integral_postStrat`: conditional on the numbers of subgroup members assigned to each treatment,
  the poststratified estimator is unbiased.
* `ateUnadj_conditionally_biased`: the difference in means need not be.

## References

* [lin2013]
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory ExperimentLib.Statistics.Regression
open ExperimentLib.Statistics.DesignBased
open scoped Matrix

namespace ExperimentLib.Lin2013

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- The indicators of the values of a categorical variable, without the reference category. -/
def indicators (c : ι → Option κ) : ι → κ → ℝ := fun i k ↦ if c i = some k then 1 else 0

/-- The members of subgroup `s`. -/
def stratum (c : ι → Option κ) (s : Option κ) : Finset ι := Finset.univ.filter fun i ↦ c i = s

/-- The members of subgroup `s` in treatment group `g`. -/
def cell (T : ι → Bool) (c : ι → Option κ) (g : Bool) (s : Option κ) : Finset ι :=
  Finset.univ.filter fun i ↦ T i = g ∧ c i = s

/-- The mean of `Y` over the members of subgroup `s` in treatment group `g`. -/
noncomputable def cellMean (T : ι → Bool) (c : ι → Option κ) (Y : ι → ℝ) (g : Bool)
    (s : Option κ) : ℝ := (∑ i ∈ cell T c g s, Y i) / (cell T c g s).card

/-- The poststratified estimator: the population-weighted average of the differences in means
within subgroups. -/
noncomputable def postStrat (T : ι → Bool) (c : ι → Option κ) (Y : ι → ℝ) : ℝ :=
  ∑ s, ((stratum c s).card : ℝ) / Fintype.card ι * (cellMean T c Y true s - cellMean T c Y false s)

section Saturated

/-- A coefficient vector whose residuals are orthogonal to the regressors is the least squares
estimate. -/
lemma multipleOlsEstimate_eq_of_orthogonal {D : Type*} [Fintype D] [DecidableEq D]
    {X : Matrix ι D ℝ} (hX : IsUnit (gramMatrix X).det) {Y : ι → ℝ} {β : D → ℝ}
    (h : ∀ d, ∑ i, X i d * (Y i - X i ⬝ᵥ β) = 0) : multipleOlsEstimate X Y = β := by
  have h1 : Xᵀ *ᵥ Y = gramMatrix X *ᵥ β := by
    rw [gramMatrix_def, ← Matrix.mulVec_mulVec]
    ext d
    have h2 := h d
    simp only [mul_sub, Finset.sum_sub_distrib, sub_eq_zero] at h2
    exact h2
  rw [multipleOlsEstimate_def, h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hX,
    Matrix.one_mulVec]

variable {T : ι → Bool} {c : ι → Option κ}

omit [Fintype ι] in
lemma indicators_dotProduct (c : ι → Option κ) (i : ι) (q : κ → ℝ) :
    indicators c i ⬝ᵥ q = (c i).elim 0 q := by
  simp only [indicators, dotProduct, ite_mul, one_mul, zero_mul]
  cases h : c i with
  | none => simp
  | some k => simp

lemma sum_by_cells (T : ι → Bool) (c : ι → Option κ) (f : ι → ℝ) :
    ∑ i, f i = ∑ x : Bool × Option κ, ∑ i ∈ cell T c x.1 x.2, f i := by
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := fun i ↦ (T i, c i))]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext i
  simp [cell, Prod.ext_iff]

omit [Fintype κ] in
lemma sum_cell_residual (T : ι → Bool) (c : ι → Option κ) (Y : ι → ℝ) (g : Bool) (s : Option κ) :
    ∑ i ∈ cell T c g s, (Y i - cellMean T c Y g s) = 0 := by
  rcases (cell T c g s).eq_empty_or_nonempty with h | h
  · simp [h]
  · have hc : ((cell T c g s).card : ℝ) ≠ 0 := by exact_mod_cast h.card_pos.ne'
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, cellMean, mul_div_cancel₀ _ hc,
      sub_self]

/-- The coefficients of the interacted regression on the indicators. -/
noncomputable def cellCoef (T : ι → Bool) (c : ι → Option κ) (Y : ι → ℝ) :
    Fin 2 ⊕ (κ ⊕ κ) → ℝ :=
  let m := cellMean T c Y
  let r : κ → ℝ := fun k ↦ (m true (some k) - m true none) - (m false (some k) - m false none)
  Sum.elim ![m false none, m true none - m false none + zbar (indicators c) ⬝ᵥ r]
    (Sum.elim (fun k ↦ m false (some k) - m false none) r)

lemma interactDesign_cellCoef (Y : ι → ℝ) (i : ι) :
    interactDesign T (indicators c) i ⬝ᵥ cellCoef T c Y = cellMean T c Y (T i) (c i) := by
  rw [cellCoef, interactDesign_dotProduct, indicators_dotProduct]
  cases T i <;> cases c i <;> simp

/-- The regressors are not collinear when each subgroup has members in both treatment groups. -/
lemma isUnit_interact_indicators (h : ∀ g s, (cell T c g s).Nonempty) :
    IsUnit (gramMatrix (interactDesign T (indicators c))).det := by
  rw [isUnit_det_gramMatrix_iff_injective, ← Matrix.coe_mulVecLin, ← LinearMap.ker_eq_bot,
    LinearMap.ker_eq_bot']
  intro v hv
  have hcoef : v = Sum.elim (fun j ↦ v (Sum.inl j)) (Sum.elim (fun k ↦ v (Sum.inr (Sum.inl k)))
      fun k ↦ v (Sum.inr (Sum.inr k))) := by
    ext (j | k | k) <;> rfl
  have hrow : ∀ (g : Bool) (s : Option κ), (v (Sum.inl 0) +
      if g then v (Sum.inl 1) - zbar (indicators c) ⬝ᵥ
      (fun k ↦ v (Sum.inr (Sum.inr k))) else 0) + s.elim 0
        ((fun k ↦ v (Sum.inr (Sum.inl k))) + if g then fun k ↦ v (Sum.inr (Sum.inr k)) else 0) =
      0 := by
    intro g s
    obtain ⟨i, hi⟩ := h g s
    obtain ⟨-, hi1, hi2⟩ := Finset.mem_filter.1 hi
    have h1 : interactDesign T (indicators c) i ⬝ᵥ v = 0 := congrFun hv i
    rwa [hcoef, interactDesign_dotProduct, indicators_dotProduct, hi1, hi2] at h1
  have h0 : v (Sum.inl 0) = 0 := by simpa using hrow false none
  have hq : ∀ k, v (Sum.inr (Sum.inl k)) = 0 := fun k ↦ by simpa [h0] using hrow false (some k)
  have h1 := hrow true none
  simp only [h0, ite_true, zero_add, Option.elim_none, add_zero] at h1
  have hr : ∀ k, v (Sum.inr (Sum.inr k)) = 0 := fun k ↦ by
    have h2 := hrow true (some k)
    simp only [h0, ite_true, zero_add, h1, Option.elim_some, Pi.add_apply, hq] at h2
    exact h2
  have h3 : v (Sum.inl 1) = 0 := by simpa [hr, dotProduct] using h1
  ext (m | m | m)
  · fin_cases m
    · exact h0
    · exact h3
  · exact hq m
  · exact hr m

omit [Fintype κ] in
lemma zbar_indicators (c : ι → Option κ) (k : κ) :
    zbar (indicators c) k = ((stratum c (some k)).card : ℝ) / Fintype.card ι := by
  simp only [zbar, indicators, fpMean_def, Finset.sum_boole, stratum]

lemma sum_card_stratum (c : ι → Option κ) :
    ∑ s, ((stratum c s).card : ℝ) = Fintype.card ι := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset ι)) (f := c)
    (t := Finset.univ) fun _ _ ↦ Finset.mem_coe.2 (Finset.mem_univ _)
  rw [← Finset.card_univ, h]
  push_cast
  rfl

/-- **Section 2.2**: when the covariates are the indicators of a categorical variable and each
subgroup has members in both treatment groups, `ATÊ_interact` is the poststratified estimator. -/
theorem ateInteract_eq_postStrat (h : ∀ g s, (cell T c g s).Nonempty) (Y : ι → ℝ) :
    ateInteract T Y (indicators c) = postStrat T c Y := by
  have hX := isUnit_interact_indicators h
  have hcoef : ∀ d, ∃ f : Bool → Option κ → ℝ,
      ∀ i, interactDesign T (indicators c) i d = f (T i) (c i) := by
    intro d
    rcases d with j | k | k
    · refine ⟨fun g _ ↦ ![1, if g then 1 else 0] j, fun i ↦ ?_⟩
      simp [interactDesign]
    · refine ⟨fun _ s ↦ if s = some k then 1 else 0, fun i ↦ ?_⟩
      simp [interactDesign, indicators]
    · refine ⟨fun g s ↦ if g then (if s = some k then 1 else 0) - zbar (indicators c) k else 0,
        fun i ↦ ?_⟩
      simp [interactDesign, indicators]
  have hest : multipleOlsEstimate (interactDesign T (indicators c)) Y = cellCoef T c Y := by
    refine multipleOlsEstimate_eq_of_orthogonal hX fun d ↦ ?_
    obtain ⟨f, hf⟩ := hcoef d
    rw [sum_by_cells T c]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have h1 : ∀ i ∈ cell T c x.1 x.2, interactDesign T (indicators c) i d *
        (Y i - interactDesign T (indicators c) i ⬝ᵥ cellCoef T c Y) =
        f x.1 x.2 * (Y i - cellMean T c Y x.1 x.2) := fun i hi ↦ by
      obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hi
      rw [hf, interactDesign_cellCoef, h1, h2]
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, sum_cell_residual, mul_zero]
  have hne : (Fintype.card ι : ℝ) ≠ 0 := by
    obtain ⟨i, -⟩ := h true none
    have : Nonempty ι := ⟨i⟩
    positivity
  have hnone : ((stratum c none).card : ℝ) / Fintype.card ι =
      1 - ∑ k, ((stratum c (some k)).card : ℝ) / Fintype.card ι := by
    have h1 := sum_card_stratum c
    rw [Fintype.sum_option] at h1
    rw [← Finset.sum_div]
    field_simp
    linarith
  rw [ateInteract, ite_eq_left hX, hest, postStrat, Fintype.sum_option, hnone]
  simp only [cellCoef, Sum.elim_inl, Matrix.cons_val_one, dotProduct, zbar_indicators, sub_mul,
    one_mul, Finset.sum_mul]
  have hs : ∀ (w A B : κ → ℝ) (A₀ B₀ : ℝ), ∑ k, w k * (A k - A₀ - (B k - B₀)) =
      ∑ k, w k * (A k - B k) - ∑ k, w k * (A₀ - B₀) := fun w A B A₀ B₀ ↦ by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  change cellMean T c Y true none - cellMean T c Y false none + ∑ k, _ * _ = _
  rw [hs]
  ring

end Saturated

section Conditional

variable [DecidableEq ι]

/-- The assignments with `m s` members of each subgroup `s` in group `A`. -/
def stratifiedSet (c : ι → Option κ) (m : Option κ → ℕ) : Finset (ι → Bool) :=
  Finset.univ.filter fun T ↦ ∀ s, (cell T c true s).card = m s

variable {c : ι → Option κ} {m : Option κ → ℕ}

omit [DecidableEq ι] in
lemma card_armSet_eq_sum (T : ι → Bool) (c : ι → Option κ) :
    (armSet T true).card = ∑ s, (cell T c true s).card := by
  rw [Finset.card_eq_sum_card_fiberwise (s := armSet T true) (f := c)
    (t := Finset.univ) fun _ _ ↦ Finset.mem_coe.2 (Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  congr 1
  ext i
  simp [cell, armSet_def]

omit [Fintype κ] in
lemma card_cell_add (T : ι → Bool) (c : ι → Option κ) (s : Option κ) :
    (cell T c true s).card + (cell T c false s).card = (stratum c s).card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext i
    simp only [cell, stratum, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases T i <;> simp
  · refine Finset.disjoint_left.2 fun i h1 h2 ↦ ?_
    have h3 := (Finset.mem_filter.1 h1).2.1
    have h4 := (Finset.mem_filter.1 h2).2.1
    rw [h3] at h4
    exact absurd h4 (by decide)

/-- Conditioning on the numbers of subgroup members assigned to each treatment gives the uniform
distribution on `stratifiedSet c m`. -/
lemma cond_creSubsetMeasure (c : ι → Option κ) (m : Option κ → ℕ) :
    (creSubsetMeasure ι (∑ s, m s))[|{T | ∀ s, (cell T c true s).card = m s}] =
      uniformOn (stratifiedSet c m : Set (ι → Bool)) := by
  have hsub : creAssignmentSet ι (∑ s, m s) ∩ {T | ∀ s, (cell T c true s).card = m s} =
      (stratifiedSet c m : Set (ι → Bool)) := by
    ext T
    simp only [Set.mem_inter_iff, mem_creAssignmentSet, Set.mem_ofPred_eq, stratifiedSet,
      Finset.coe_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro hT
    rw [card_armSet_eq_sum T c]
    exact Finset.sum_congr rfl fun s _ ↦ hT s
  rw [creSubsetMeasure_def, uniformOn, uniformOn, ← hsub]
  exact cond_cond_eq_cond_inter' (Set.toFinite _).measurableSet (Set.toFinite _).measurableSet
    (Measure.count_apply_lt_top.2 (Set.toFinite _)).ne

lemma swap_mem_stratifiedSet {i j : ι} (hij : c i = c j) {T : ι → Bool}
    (hT : T ∈ stratifiedSet c m) : T ∘ Equiv.swap i j ∈ stratifiedSet c m := by
  have hT' := (Finset.mem_filter.1 hT).2
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun s ↦ ?_⟩
  rw [← hT' s]
  have hc : ∀ x, c (Equiv.swap i j x) = c x := fun x ↦ by
    rcases eq_or_ne x i with rfl | h1
    · rw [Equiv.swap_apply_left, hij]
    · rcases eq_or_ne x j with rfl | h2
      · rw [Equiv.swap_apply_right, hij]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  refine Finset.card_equiv (Equiv.swap i j) fun x ↦ ?_
  simp [cell, hc]

/-- Members of the same subgroup are equally often in each treatment group. -/
lemma sum_indicator_eq {i j : ι} (hij : c i = c j) (g : Bool) :
    ∑ T ∈ stratifiedSet c m, (if T i = g then (1 : ℝ) else 0) =
      ∑ T ∈ stratifiedSet c m, if T j = g then (1 : ℝ) else 0 := by
  refine Finset.sum_nbij' (fun T ↦ T ∘ Equiv.swap i j) (fun T ↦ T ∘ Equiv.swap i j)
    (fun T hT ↦ swap_mem_stratifiedSet hij hT) (fun T hT ↦ swap_mem_stratifiedSet hij hT)
    (fun T _ ↦ ?_) (fun T _ ↦ ?_) fun T _ ↦ ?_
  · ext x; simp
  · ext x; simp
  · simp

/-- The total of a cell mean over the assignments with given subgroup counts. -/
lemma sum_cellMean {g : Bool} {s : Option κ} {k : ℕ} (hk : 0 < k)
    (hcard : ∀ T ∈ stratifiedSet c m, (cell T c g s).card = k) (y : ι → ℝ) :
    ∑ T ∈ stratifiedSet c m, cellMean T c y g s =
      (stratifiedSet c m).card * ((∑ i ∈ stratum c s, y i) / (stratum c s).card) := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hcell : ∀ (T : ι → Bool) (f : ι → ℝ), ∑ i ∈ cell T c g s, f i =
      ∑ i ∈ stratum c s, (if T i = g then 1 else 0) * f i := fun T f ↦ by
    simp only [ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext i
    simp [cell, stratum, and_comm]
  -- The number of assignments that put `i` in group `g`.
  have hcount : ∀ i ∈ stratum c s, (∑ T ∈ stratifiedSet c m, if T i = g then (1 : ℝ) else 0) *
      (stratum c s).card = (stratifiedSet c m).card * k := by
    intro i hi
    have h1 : ∑ j ∈ stratum c s, ∑ T ∈ stratifiedSet c m, (if T j = g then (1 : ℝ) else 0) =
        (stratifiedSet c m).card * k := by
      rw [Finset.sum_comm]
      rw [Finset.sum_congr rfl fun T hT ↦ show
        ∑ j ∈ stratum c s, (if T j = g then (1 : ℝ) else 0) = k by
          have h2 := hcell T fun _ ↦ 1
          simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at h2
          rw [← h2, hcard T hT]]
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [← h1, Finset.sum_congr rfl fun j hj ↦ sum_indicator_eq (m := m) (i := j) (j := i)
      (((Finset.mem_filter.1 hj).2).trans (Finset.mem_filter.1 hi).2.symm) g,
      Finset.sum_const, nsmul_eq_mul, mul_comm]
  rcases (stratum c s).eq_empty_or_nonempty with h0 | h0
  · have : ∀ T, cell T c g s = ∅ := fun T ↦ Finset.eq_empty_of_forall_notMem fun i hi ↦ by
      have : i ∈ stratum c s := Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (Finset.mem_filter.1 hi).2.2⟩
      simp [h0] at this
    simp [cellMean, this, h0]
  · have hs : ((stratum c s).card : ℝ) ≠ 0 := by exact_mod_cast h0.card_pos.ne'
    calc ∑ T ∈ stratifiedSet c m, cellMean T c y g s
        = ∑ T ∈ stratifiedSet c m, (∑ i ∈ stratum c s, (if T i = g then 1 else 0) * y i) / k :=
          Finset.sum_congr rfl fun T hT ↦ by rw [cellMean, hcard T hT, hcell]
      _ = (∑ i ∈ stratum c s, (∑ T ∈ stratifiedSet c m, if T i = g then (1 : ℝ) else 0) * y i) /
            k := by
          rw [← Finset.sum_div, Finset.sum_comm]
          simp only [Finset.sum_mul]
      _ = (∑ i ∈ stratum c s, ((stratifiedSet c m).card * k / (stratum c s).card) * y i) / k := by
          congr 1
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [← hcount i hi, mul_div_cancel_right₀ _ hs]
      _ = _ := by rw [← Finset.mul_sum]; field_simp

/-- **Section 6, remark (ii)**: conditional on the numbers of subgroup members assigned to each
treatment, the poststratified estimator is unbiased. -/
theorem integral_postStrat (hm : ∀ s, 0 < m s) (hm' : ∀ s, m s < (stratum c s).card)
    (hne : (stratifiedSet c m).Nonempty) (a b : ι → ℝ) :
    ∫ T, postStrat T c (observed T a b)
      ∂(creSubsetMeasure ι (∑ s, m s))[|{T | ∀ s, (cell T c true s).card = m s}] = ate a b := by
  have hA : ∀ s, ∀ T ∈ stratifiedSet c m, (cell T c true s).card = m s :=
    fun s T hT ↦ (Finset.mem_filter.1 hT).2 s
  have hB : ∀ s, ∀ T ∈ stratifiedSet c m, (cell T c false s).card = (stratum c s).card - m s :=
    fun s T hT ↦ by
      have := card_cell_add T c s
      rw [hA s T hT] at this
      omega
  have hobsA : ∀ T s, cellMean T c (observed T a b) true s = cellMean T c a true s := fun T s ↦ by
    rw [cellMean, cellMean]
    congr 1
    exact Finset.sum_congr rfl fun i hi ↦ by simp [observed, (Finset.mem_filter.1 hi).2.1]
  have hobsB : ∀ T s, cellMean T c (observed T a b) false s = cellMean T c b false s :=
    fun T s ↦ by
      rw [cellMean, cellMean]
      congr 1
      exact Finset.sum_congr rfl fun i hi ↦ by simp [observed, (Finset.mem_filter.1 hi).2.1]
  have hc0 : ((stratifiedSet c m).card : ℝ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
  have hsum : ∑ T ∈ stratifiedSet c m, postStrat T c (observed T a b) =
      (stratifiedSet c m).card * ate a b := by
    simp only [postStrat, hobsA, hobsB]
    rw [Finset.sum_comm]
    have h1 : ∀ s, ∑ T ∈ stratifiedSet c m, ((stratum c s).card : ℝ) / Fintype.card ι *
        (cellMean T c a true s - cellMean T c b false s) = (stratifiedSet c m).card *
        ((∑ i ∈ stratum c s, a i) / Fintype.card ι - (∑ i ∈ stratum c s, b i) /
          Fintype.card ι) := fun s ↦ by
      have hs : ((stratum c s).card : ℝ) ≠ 0 := by
        exact_mod_cast ((Nat.zero_le _).trans_lt (hm' s)).ne'
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, sum_cellMean (hm s) (hA s),
        sum_cellMean (Nat.sub_pos_of_lt (hm' s)) (hB s)]
      field_simp
    have h2 : ∀ f : ι → ℝ, ∑ s, ∑ i ∈ stratum c s, f i = ∑ i, f i := fun f ↦
      Finset.sum_fiberwise _ _ _
    simp only [h1]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, h2, h2, ate,
      fpMean_def, fpMean_def]
  rw [cond_creSubsetMeasure, Finset.integral_uniformOn_finset, hsum, smul_eq_mul,
    inv_mul_cancel_left₀ hc0]

/-- **Section 6, remark (ii)**: conditional on the same numbers, the difference in means can be
biased. Subjects 0-2 form one subgroup, with two members in group `A`, and subjects 3 and 4 the
other, with one; `a` is the indicator of the first subgroup and `b` is zero. -/
theorem ateUnadj_conditionally_biased :
    ∃ (c : Fin 5 → Option Unit) (m : Option Unit → ℕ) (a b : Fin 5 → ℝ),
      (∀ s, 0 < m s) ∧ (∀ s, m s < (stratum c s).card) ∧ (stratifiedSet c m).Nonempty ∧
      ∫ T, ateUnadj T (observed T a b)
        ∂(creSubsetMeasure (Fin 5) (∑ s, m s))[|{T | ∀ s, (cell T c true s).card = m s}] ≠
          ate a b := by
  let c : Fin 5 → Option Unit := fun i ↦ if (i : ℕ) < 3 then none else some ()
  let m : Option Unit → ℕ := fun s ↦ s.elim 2 fun _ ↦ 1
  let a : Fin 5 → ℝ := fun i ↦ if (i : ℕ) < 3 then 1 else 0
  have hne : (stratifiedSet c m).Nonempty :=
    ⟨![true, true, false, true, false], by decide⟩
  refine ⟨c, m, a, 0, by decide, by decide, hne, ?_⟩
  have hval : ∀ T ∈ stratifiedSet c m, ateUnadj T (observed T a 0) = 2 / 3 := by
    intro T hT
    have hT' := (Finset.mem_filter.1 hT).2
    have h1 : (armSet T true).card = 3 := by
      rw [card_armSet_eq_sum T c, Finset.sum_congr rfl fun s _ ↦ hT' s]
      decide
    have h2 : (cell T c true none).card = 2 := hT' none
    have h0 : ∑ i ∈ armSet T false, observed T a 0 i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [observed, mem_armSet.1 hi]
    rw [ateUnadj, armMean_def, armMean_def, h1, h0, zero_div, sub_zero]
    congr 1
    have h3 : ∑ i ∈ armSet T true, observed T a 0 i = ((cell T c true none).card : ℝ) := by
      rw [cell, Finset.card_filter, sum_armSet_eq_ite]
      push_cast
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h4 : (i : ℕ) < 3 <;> cases h5 : T i <;> simp [observed, a, c, h4, h5]
    rw [h3, h2]
    norm_num
  have hc0 : ((stratifiedSet c m).card : ℝ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
  rw [cond_creSubsetMeasure, Finset.integral_uniformOn_finset, Finset.sum_congr rfl hval,
    Finset.sum_const, nsmul_eq_mul, smul_eq_mul, inv_mul_cancel_left₀ hc0, ate, fpMean_def,
    fpMean_def]
  simp only [a, Fin.sum_univ_five, Pi.zero_apply, Finset.sum_const_zero]
  norm_num [Fintype.card_fin]

end Conditional

end ExperimentLib.Lin2013
