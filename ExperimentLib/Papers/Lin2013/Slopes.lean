module

public import ExperimentLib.Papers.Lin2013.Limits

/-!
# Lin (2013): the regressions satisfy the conditions for consistency

The regressors of the adjusted and the interacted regressions are linear images `C g *ᵥ (1, z i)`
of one covariate row. This file gives the matrices `C g`, solves the limiting normal equations, and
derives the limits of the estimated slopes (supplement, Lemmas 4 and 5) and of the sandwich
variance estimators.

## Main results

* `Conditions.adjLimits`, `Conditions.interactLimits`: the regressions satisfy
  `RandomizedOLSLimits`.
* `Conditions.tendsto_slopeAdj`, `Conditions.tendsto_slopeArm`: the slopes converge.

## References

* [lin2013]
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory TauCeti
open ExperimentLib.Statistics.Regression ExperimentLib.Statistics.DesignBased
open scoped Matrix Topology Matrix.Norms.Elementwise

namespace ExperimentLib.Lin2013

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The row `(1, 0)`. -/
def unitRow : Unit ⊕ κ → ℝ := Sum.elim (fun _ ↦ 1) 0

/-- The row that picks covariate `k`, centered at `t`. -/
def covRow (k : κ) (t : ℝ) : Unit ⊕ κ → ℝ := Sum.elim (fun _ ↦ -t) (Pi.single k 1)

/-- The matrix that maps `(1, z i)` to the regressors `(1, T, z)` of group `g`. -/
def adjCoef (g : Bool) : Matrix (Fin 2 ⊕ κ) (Unit ⊕ κ) ℝ :=
  Matrix.of (Sum.elim ![unitRow, if g then unitRow else 0] fun k ↦ covRow k 0)

/-- The matrix that maps `(1, z i)` to the regressors `(1, T, z, T (z - t))` of group `g`. -/
def interactCoef (t : κ → ℝ) (g : Bool) : Matrix (Fin 2 ⊕ (κ ⊕ κ)) (Unit ⊕ κ) ℝ :=
  Matrix.of (Sum.elim ![unitRow, if g then unitRow else 0]
    (Sum.elim (fun k ↦ covRow k 0) fun k ↦ if g then covRow k (t k) else 0))

omit [DecidableEq κ] in
lemma unitRow_dotProduct (w : Unit ⊕ κ → ℝ) : unitRow ⬝ᵥ w = w (Sum.inl ()) := by
  simp [unitRow, dotProduct, Fintype.sum_sum_type]

lemma covRow_dotProduct (k : κ) (t : ℝ) (w : Unit ⊕ κ → ℝ) :
    covRow k t ⬝ᵥ w = w (Sum.inr k) - t * w (Sum.inl ()) := by
  simp only [covRow, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Finset.univ_unique, Finset.sum_singleton, Pi.single_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  change -t * w (Sum.inl ()) + _ = _
  ring

lemma adjCoef_mulVec (g : Bool) (w : Unit ⊕ κ → ℝ) :
    adjCoef g *ᵥ w = Sum.elim ![w (Sum.inl ()), if g then w (Sum.inl ()) else 0]
      fun k ↦ w (Sum.inr k) := by
  ext d
  rcases d with d | k
  · fin_cases d
    · exact unitRow_dotProduct w
    · cases g
      · exact zero_dotProduct w
      · exact unitRow_dotProduct w
  · exact (covRow_dotProduct k 0 w).trans (by simp)

lemma interactCoef_mulVec (t : κ → ℝ) (g : Bool) (w : Unit ⊕ κ → ℝ) :
    interactCoef t g *ᵥ w = Sum.elim ![w (Sum.inl ()), if g then w (Sum.inl ()) else 0]
      (Sum.elim (fun k ↦ w (Sum.inr k))
        fun k ↦ if g then w (Sum.inr k) - t k * w (Sum.inl ()) else 0) := by
  ext d
  rcases d with d | k | k
  · fin_cases d
    · exact unitRow_dotProduct w
    · cases g
      · exact zero_dotProduct w
      · exact unitRow_dotProduct w
  · exact (covRow_dotProduct k 0 w).trans (by simp)
  · cases g
    · exact zero_dotProduct w
    · exact covRow_dotProduct k (t k) w

lemma adjCoef_transpose_mulVec (g : Bool) (v : Fin 2 ⊕ κ → ℝ) :
    (adjCoef g)ᵀ *ᵥ v = Sum.elim
      (fun _ ↦ v (Sum.inl 0) + if g then v (Sum.inl 1) else 0) fun k ↦ v (Sum.inr k) := by
  ext (j | j)
  · cases g <;> simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, adjCoef, unitRow, covRow]
  · cases g <;> simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, adjCoef, unitRow, covRow,
      Pi.single_apply]

lemma interactCoef_transpose_mulVec (t : κ → ℝ) (g : Bool) (v : Fin 2 ⊕ (κ ⊕ κ) → ℝ) :
    (interactCoef t g)ᵀ *ᵥ v = Sum.elim
      (fun _ ↦ v (Sum.inl 0) +
        if g then v (Sum.inl 1) - t ⬝ᵥ (fun k ↦ v (Sum.inr (Sum.inr k))) else 0)
      fun k ↦ v (Sum.inr (Sum.inl k)) + if g then v (Sum.inr (Sum.inr k)) else 0 := by
  ext (j | j)
  · cases g <;> simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, interactCoef, unitRow,
      covRow, sub_eq_add_neg, add_assoc]
  · cases g <;> simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, interactCoef, unitRow,
      covRow, Pi.single_apply]

section Rows

variable (S : Populations κ)

lemma armRows_adj (c : Bool → ℕ → ℝ) (n : ℕ) (T : Fin n → Bool) :
    armRows (fun g ↦ factorRows (fun g n ↦ c g n • adjCoef g) (fun n ↦ zRow (S.z n)) g n) T =
      scaledDesign (fun g ↦ c g n) T (S.z n) := by
  ext i d
  simp only [armRows_apply, factorRows, Matrix.smul_mulVec, adjCoef_mulVec, Pi.smul_apply,
    smul_eq_mul, scaledDesign, Matrix.of_apply, adjDesign, zRow]
  rcases d with d | k
  · fin_cases d <;> simp
  · simp

lemma armRows_interact (n : ℕ) (T : Fin n → Bool) :
    armRows (fun g ↦ factorRows (fun g n ↦ interactCoef (zbar (S.z n)) g)
      (fun n ↦ zRow (S.z n)) g n) T = interactDesign T (S.z n) := by
  ext i d
  simp only [armRows_apply, factorRows, interactCoef_mulVec, interactDesign, Matrix.of_apply,
    zRow]
  rcases d with d | k | k
  · fin_cases d <;> simp
  · simp
  · simp

omit [Fintype κ] [DecidableEq κ] in
lemma armResponse_scaled (c : Bool → ℕ → ℝ) (n : ℕ) (T : Fin n → Bool) :
    armResponse (fun g i ↦ c g n * S.y g n i) T = scaledOutcome (fun g ↦ c g n) T (S.Y n T) := by
  ext i
  simp only [armResponse_apply, scaledOutcome, Populations.Y, observed, Populations.y]
  cases T i <;> simp

omit [Fintype κ] [DecidableEq κ] in
lemma armResponse_y (n : ℕ) (T : Fin n → Bool) :
    armResponse (fun g i ↦ S.y g n i) T = S.Y n T := by
  ext i
  simp only [armResponse_apply, Populations.Y, observed, Populations.y]
  cases T i <;> simp

end Rows

/-- The limiting intercept of group `g` when its slope is `q`. -/
def LimitValues.intercept (l : LimitValues κ) (g : Bool) (q : κ → ℝ) : ℝ := l.ybar g - l.mu ⬝ᵥ q

omit [DecidableEq κ] in
lemma LimitValues.score_eq (l : LimitValues κ) (g : Bool) (q : κ → ℝ) :
    l.m g - l.H *ᵥ Sum.elim (fun _ ↦ l.intercept g q) q =
      Sum.elim (fun _ ↦ 0) (l.s g - l.szz *ᵥ q) := by
  have hdot : ∀ (c : ℝ) (v : Unit ⊕ κ → ℝ), v ⬝ᵥ Sum.elim (fun _ : Unit ↦ c) q =
      v (Sum.inl ()) * c + ∑ j, v (Sum.inr j) * q j := fun c v ↦ by
    simp [dotProduct, Fintype.sum_sum_type]
  ext (j | j)
  · change l.ybar g - l.H (Sum.inl j) ⬝ᵥ Sum.elim (fun _ ↦ l.intercept g q) q = 0
    rw [hdot]
    simp only [LimitValues.H, Matrix.of_apply, LimitValues.intercept, dotProduct]
    ring
  · change (l.s g j + l.mu j * l.ybar g) - l.H (Sum.inr j) ⬝ᵥ
      Sum.elim (fun _ ↦ l.intercept g q) q = l.s g j - l.szz j ⬝ᵥ q
    rw [hdot]
    simp only [LimitValues.H, Matrix.of_apply, LimitValues.intercept, dotProduct, add_mul,
      Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    ring

/-- The limiting coefficients of the regression on `T` and `z` when the limiting slope is `q`. -/
def adjLimit (l : LimitValues κ) (q : κ → ℝ) : Fin 2 ⊕ κ → ℝ :=
  Sum.elim ![l.intercept false q, l.intercept true q - l.intercept false q] q

/-- The limiting coefficients of the interacted regression when the slopes are `q g`. -/
def interactLimit (l : LimitValues κ) (q : Bool → κ → ℝ) : Fin 2 ⊕ (κ ⊕ κ) → ℝ :=
  Sum.elim ![l.intercept false (q false), l.intercept true (q true) -
    l.intercept false (q false) + l.mu ⬝ᵥ (q true - q false)]
    (Sum.elim (q false) (q true - q false))

lemma adjCoef_transpose_mulVec_adjLimit (l : LimitValues κ) (q : κ → ℝ) (g : Bool) :
    (adjCoef g)ᵀ *ᵥ adjLimit l q = Sum.elim (fun _ ↦ l.intercept g q) q := by
  rw [adjCoef_transpose_mulVec]
  cases g <;> simp [adjLimit]

lemma interactCoef_transpose_mulVec_interactLimit (l : LimitValues κ) (q : Bool → κ → ℝ)
    (g : Bool) : (interactCoef l.mu g)ᵀ *ᵥ interactLimit l q =
      Sum.elim (fun _ ↦ l.intercept g (q g)) (q g) := by
  rw [interactCoef_transpose_mulVec]
  have h : (fun k ↦ interactLimit l q (Sum.inr (Sum.inr k))) = q true - q false := rfl
  rw [h]
  cases g
  · simp [interactLimit]
  · ext (j | j) <;> simp [interactLimit]

omit [Fintype κ] [DecidableEq κ] in
lemma boolShare_pos {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (g : Bool) : 0 < boolShare p g := by
  cases g <;> simp [boolShare, h0, h1]

omit [Fintype κ] [DecidableEq κ] in
/-- Scaling the outcomes of each group by a convergent factor scales the limiting moments. -/
lemma IsLimit.covariates_scaled {S : Populations κ} {l : LimitValues κ} (hl : IsLimit S l)
    {c : Bool → ℕ → ℝ} {c' : Bool → ℝ} (hc : ∀ g, Tendsto (c g) atTop (𝓝 (c' g))) :
    CovariateLimits (fun n ↦ zRow (S.z n)) (fun g n i ↦ c g n * S.y g n i) l.H
      (fun g ↦ c' g • l.m g) where
  bound_w := hl.covariates.bound_w
  gram := hl.covariates.gram
  bound_y := by
    obtain ⟨K, hK⟩ := hl.covariates.bound_y
    have hbd : ∀ g, ∃ B, ∀ n, |c g n| ≤ B := fun g ↦ by
      obtain ⟨B, hB⟩ := (hc g).abs.bddAbove_range
      exact ⟨B, fun n ↦ hB ⟨n, rfl⟩⟩
    choose B hB using hbd
    refine ⟨∑ g, |B g| ^ 4 * |K|, fun g n ↦ ?_⟩
    have h1 : fpMean (fun i ↦ (c g n * S.y g n i) ^ 4) = c g n ^ 4 * fpMean fun i ↦
        S.y g n i ^ 4 := by simp only [mul_pow, fpMean_const_mul]
    rw [h1]
    have h2 : c g n ^ 4 ≤ |B g| ^ 4 := by
      rw [← Even.pow_abs (by decide) (c g n)]
      exact pow_le_pow_left₀ (abs_nonneg _) ((hB g n).trans (le_abs_self _)) 4
    have h3 : 0 ≤ fpMean fun i ↦ S.y g n i ^ 4 := fpMean_nonneg fun i ↦ by positivity
    calc _ ≤ |B g| ^ 4 * |K| := by gcongr; exact (hK g n).trans (le_abs_self _)
      _ ≤ _ := Finset.single_le_sum (f := fun g ↦ |B g| ^ 4 * |K|)
        (fun g _ ↦ by positivity) (Finset.mem_univ g)
  cross g j := by
    refine ((hc g).mul (hl.covariates.cross g j)).congr fun n ↦ ?_
    rw [← fpMean_const_mul]
    congr 1
    ext i
    ring

lemma IsLimit.isUnit_det_H {S : Populations κ} {l : LimitValues κ} (hl : IsLimit S l) :
    IsUnit l.H.det := by
  refine isUnit_iff_ne_zero.2 fun h0 ↦ ?_
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have hone : ∀ w : Unit ⊕ κ → ℝ, (l.H *ᵥ w) (Sum.inl ()) =
      w (Sum.inl ()) + l.mu ⬝ᵥ fun k ↦ w (Sum.inr k) := fun w ↦ by
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, LimitValues.H]
  have h1 := hone v
  rw [hv0] at h1
  have hsplit : v = Sum.elim (fun _ ↦ -(l.mu ⬝ᵥ fun k ↦ v (Sum.inr k))) fun k ↦ v (Sum.inr k) := by
    ext (j | j)
    · simp only [Pi.zero_apply] at h1
      simp only [Sum.elim_inl]
      change v (Sum.inl ()) = _
      linarith
    · rfl
  have h2 := l.H_quadratic fun k ↦ v (Sum.inr k)
  rw [← hsplit, hv0, dotProduct_zero] at h2
  have h3 : (fun k ↦ v (Sum.inr k)) = 0 := by
    by_contra hne
    have := hl.posDef.dotProduct_mulVec_pos hne
    rw [star_trivial, ← h2] at this
    exact lt_irrefl _ this
  refine hv ?_
  rw [hsplit, h3]
  ext (j | j) <;> simp

/-- The regression on `T` and `z`, with the rows of group `g` scaled by `c g n`, satisfies the
conditions for consistency; the limiting slope `q` balances the scaled limiting scores. -/
theorem Conditions.adjLimits {S : Populations κ} {p : ℝ} (h : Conditions S p) {l : LimitValues κ}
    (hl : IsLimit S l) {c : Bool → ℕ → ℝ} {c' : Bool → ℝ}
    (hc : ∀ g, Tendsto (c g) atTop (𝓝 (c' g))) (hc0 : ∀ g, c' g ≠ 0) {q : κ → ℝ}
    (hq : ∑ g, (boolShare p g * c' g ^ 2) • (l.s g - l.szz *ᵥ q) = 0) :
    RandomizedOLSLimits
      (factorRows (fun g n ↦ c g n • adjCoef g) fun n ↦ zRow (S.z n))
      (fun g n i ↦ c g n * S.y g n i) (boolShare p)
      (fun g ↦ (c' g • adjCoef g) * l.H * (c' g • adjCoef g)ᵀ) (adjLimit l q) := by
  refine (hl.covariates_scaled hc).randomizedOLSLimits hl.isUnit_det_H
    (fun g ↦ (hc g).smul_const _) (boolShare_pos h.share_pos h.share_lt_one) (fun v hv ↦ ?_) ?_
  · have h1 : ∀ g, (adjCoef g)ᵀ *ᵥ v = 0 := fun g ↦ by
      have := hv g
      rw [Matrix.transpose_smul, Matrix.smul_mulVec] at this
      exact (smul_eq_zero.1 this).resolve_left (hc0 g)
    have hf := h1 false
    have ht := h1 true
    rw [adjCoef_transpose_mulVec] at hf ht
    have hf0 := congrFun hf (Sum.inl ())
    have ht0 := congrFun ht (Sum.inl ())
    simp only [Sum.elim_inl, Bool.false_eq_true, ite_false, ite_true, add_zero,
      Pi.zero_apply] at hf0 ht0
    ext (d | k)
    · fin_cases d
      · exact hf0
      · simpa [hf0] using ht0
    · exact congrFun hf (Sum.inr k)
  · have hterm : ∀ g, boolShare p g • ((c' g • adjCoef g) *ᵥ (c' g • l.m g -
        l.H *ᵥ ((c' g • adjCoef g)ᵀ *ᵥ adjLimit l q))) =
        adjCoef g *ᵥ Sum.elim (fun _ ↦ 0)
          ((boolShare p g * c' g ^ 2) • (l.s g - l.szz *ᵥ q)) := fun g ↦ by
      have h1 : l.H *ᵥ ((c' g • adjCoef g)ᵀ *ᵥ adjLimit l q) =
          c' g • (l.H *ᵥ Sum.elim (fun _ ↦ l.intercept g q) q) := by
        rw [Matrix.transpose_smul, Matrix.smul_mulVec, adjCoef_transpose_mulVec_adjLimit,
          Matrix.mulVec_smul]
      rw [h1, ← smul_sub, l.score_eq, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul,
        smul_smul, ← Matrix.mulVec_smul]
      congr 1
      ext (j | j)
      · simp
      · simp only [Pi.smul_apply, Sum.elim_inr, smul_eq_mul]
        ring
    simp only [hterm, adjCoef_mulVec]
    ext (d | k)
    · rw [Finset.sum_apply]
      refine Finset.sum_eq_zero fun g _ ↦ ?_
      fin_cases d <;> simp
    · have := congrFun hq k
      rw [Finset.sum_apply] at this ⊢
      exact this

/-- The interacted regression satisfies the conditions for consistency, with limiting slopes `Q_a`
and `Q_b`. -/
theorem Conditions.interactLimits {S : Populations κ} {p : ℝ} (h : Conditions S p)
    {l : LimitValues κ} (hl : IsLimit S l) :
    RandomizedOLSLimits
      (factorRows (fun g n ↦ interactCoef (zbar (S.z n)) g) fun n ↦ zRow (S.z n))
      S.y (boolShare p) (fun g ↦ interactCoef l.mu g * l.H * (interactCoef l.mu g)ᵀ)
      (interactLimit l fun g ↦ if g then S.Qa else S.Qb) := by
  have hC : ∀ g, Tendsto (fun n ↦ interactCoef (zbar (S.z n)) g) atTop
      (𝓝 (interactCoef l.mu g)) := fun g ↦ by
    refine tendsto_pi_nhds.2 fun d ↦ tendsto_pi_nhds.2 fun j ↦ ?_
    rcases d with d | k | k
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · cases g
      · exact tendsto_const_nhds
      · rcases j with j | j
        · exact (hl.mean_z k).neg
        · exact tendsto_const_nhds
  refine hl.covariates.randomizedOLSLimits hl.isUnit_det_H hC
    (boolShare_pos h.share_pos h.share_lt_one) (fun v hv ↦ ?_) ?_
  · have hf := hv false
    have ht := hv true
    rw [interactCoef_transpose_mulVec] at hf ht
    have hf0 := congrFun hf (Sum.inl ())
    have ht0 := congrFun ht (Sum.inl ())
    have hfk := fun k ↦ congrFun hf (Sum.inr k)
    have htk := fun k ↦ congrFun ht (Sum.inr k)
    simp only [Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true, ite_false, ite_true, add_zero,
      Pi.zero_apply] at hf0 ht0 hfk htk
    have hr : (fun k ↦ v (Sum.inr (Sum.inr k))) = 0 := funext fun k ↦ by
      simpa [hfk k] using htk k
    rw [hr, hf0] at ht0
    ext (d | k | k)
    · fin_cases d
      · exact hf0
      · simpa using ht0
    · exact hfk k
    · exact congrFun hr k
  · refine Finset.sum_eq_zero fun g _ ↦ ?_
    rw [interactCoef_transpose_mulVec_interactLimit, l.score_eq]
    have h0 : l.s g - l.szz *ᵥ (if g then S.Qa else S.Qb) = 0 := by
      cases g
      · simp [hl.szz_mulVec_Qb]
      · simp [hl.szz_mulVec_Qa]
    rw [h0]
    have h1 : (Sum.elim (fun _ ↦ 0) 0 : Unit ⊕ κ → ℝ) = 0 := by ext (j | j) <;> rfl
    rw [h1, Matrix.mulVec_zero, smul_zero]

section Convergence

variable {S : Populations κ} {p : ℝ}

/-- Group averages obey a law of large numbers under Conditions 1-3. -/
lemma Conditions.armLLN (h : Conditions S p) :
    ArmLLN S.law (fun n (T : Fin n → Bool) ↦ T) (boolShare p) :=
  armLLN_creSubsetMeasure (ι := fun n ↦ Fin n)
    (by simp only [Fintype.card_fin]; exact Filter.tendsto_id) (by simpa using S.nA_le)
    (by simpa using h.share) h.share_pos h.share_lt_one

omit [Fintype κ] [DecidableEq κ] in
lemma eventually_card_pos : ∀ᶠ n in atTop, 0 < Fintype.card (Fin n) := by
  filter_upwards [eventually_gt_atTop 0] with n hn
  simpa using hn

/-- The slopes of the scaled regression on `T` and `z` converge. -/
theorem Conditions.tendsto_scaledCoef (h : Conditions S p) {l : LimitValues κ}
    (hl : IsLimit S l) {c : Bool → ℕ → ℝ} {c' : Bool → ℝ}
    (hc : ∀ g, Tendsto (c g) atTop (𝓝 (c' g))) (hc0 : ∀ g, c' g ≠ 0) {q : κ → ℝ}
    (hq : ∑ g, (boolShare p g * c' g ^ 2) • (l.s g - l.szz *ᵥ q) = 0) :
    TendstoInProbability S.law
      (fun n T ↦ scaledCoef (fun g ↦ c g n) T (S.Y n T) (S.z n)) atTop (adjLimit l q) := by
  have := (h.adjLimits hl hc hc0 hq).tendstoInProbability_olsEstimate h.armLLN eventually_card_pos
  refine tendstoInProbability_congr this (.of_forall fun n T ↦ ?_)
  rw [armRows_adj, armResponse_scaled]
  rfl

/-- The scaled regressors are collinear with vanishing probability. -/
theorem Conditions.tendsto_scaled_not_isUnit (h : Conditions S p) {l : LimitValues κ}
    (hl : IsLimit S l) {c : Bool → ℕ → ℝ} {c' : Bool → ℝ}
    (hc : ∀ g, Tendsto (c g) atTop (𝓝 (c' g))) (hc0 : ∀ g, c' g ≠ 0) {q : κ → ℝ}
    (hq : ∑ g, (boolShare p g * c' g ^ 2) • (l.s g - l.szz *ᵥ q) = 0) :
    Tendsto (fun n ↦ S.law n {T | ¬ IsUnit (gramMatrix
      (scaledDesign (fun g ↦ c g n) T (S.z n))).det}) atTop (𝓝 0) := by
  refine ((h.adjLimits hl hc hc0 hq).tendsto_measure_not_isUnit h.armLLN
    eventually_card_pos).congr fun n ↦ ?_
  simp only [armRows_adj]

lemma IsLimit.balance {l : LimitValues κ} (hl : IsLimit S l) {w : Bool → ℝ}
    (hw : w true + w false = 1) :
    ∑ g, w g • (l.s g - l.szz *ᵥ (w true • S.Qa + w false • S.Qb)) = 0 := by
  rw [Fintype.sum_bool, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    hl.szz_mulVec_Qa, hl.szz_mulVec_Qb]
  ext k
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.zero_apply]
  linear_combination (- l.s true k * w true - l.s false k * w false) * hw

lemma IsLimit.balance_adj {l : LimitValues κ} (hl : IsLimit S l) :
    ∑ g, (boolShare p g * (1 : ℝ) ^ 2) • (l.s g - l.szz *ᵥ S.Q p) = 0 := by
  have := hl.balance (w := boolShare p) (by simp [boolShare])
  simpa [boolShare, Populations.Q] using this

/-- **Lemma 4**: the pooled slope converges in probability to `Q`. -/
theorem Conditions.tendsto_slopeAdj (h : Conditions S p) :
    TendstoInProbability S.law (fun n T ↦ slopeAdj T (S.Y n T) (S.z n)) atTop (S.Q p) := by
  obtain ⟨l, hl⟩ := h.exists_isLimit
  have := h.tendsto_scaledCoef hl (c := fun _ _ ↦ 1) (fun _ ↦ tendsto_const_nhds)
    (fun _ ↦ one_ne_zero) hl.balance_adj
  simp only [scaledCoef_one] at this
  exact tendstoInProbability_pi_iff.2 fun k ↦ tendstoInProbability_pi_iff.1 this (Sum.inr k)

/-- The regressors `(1, T, z)` are collinear with vanishing probability. -/
theorem Conditions.tendsto_adj_not_isUnit (h : Conditions S p) :
    Tendsto (fun n ↦ S.law n {T | ¬ IsUnit (gramMatrix (adjDesign T (S.z n))).det})
      atTop (𝓝 0) := by
  obtain ⟨l, hl⟩ := h.exists_isLimit
  have := h.tendsto_scaled_not_isUnit hl (c := fun _ _ ↦ 1) (fun _ ↦ tendsto_const_nhds)
    (fun _ ↦ one_ne_zero) hl.balance_adj
  simpa only [scaledDesign_one] using this

/-- The regressors `(1, T, z, T (z - z̄))` are collinear with vanishing probability. -/
theorem Conditions.tendsto_interact_not_isUnit (h : Conditions S p) :
    Tendsto (fun n ↦ S.law n {T | ¬ IsUnit (gramMatrix (interactDesign T (S.z n))).det})
      atTop (𝓝 0) := by
  obtain ⟨l, hl⟩ := h.exists_isLimit
  refine ((h.interactLimits hl).tendsto_measure_not_isUnit h.armLLN eventually_card_pos).congr
    fun n ↦ ?_
  simp only [armRows_interact]

/-- The slopes of the interacted regression converge. -/
theorem Conditions.tendsto_slopeInteract (h : Conditions S p) (g : Bool) :
    TendstoInProbability S.law (fun n T ↦ slopeInteract T (S.Y n T) (S.z n) g) atTop
      (if g then S.Qa else S.Qb) := by
  obtain ⟨l, hl⟩ := h.exists_isLimit
  have h1 := (h.interactLimits hl).tendstoInProbability_olsEstimate h.armLLN eventually_card_pos
  have h2 := h1.continuousAt_comp (g := fun v : Fin 2 ⊕ (κ ⊕ κ) → ℝ ↦
    fun k ↦ v (Sum.inr (Sum.inl k)) + if g then v (Sum.inr (Sum.inr k)) else 0)
    (Continuous.continuousAt (by cases g <;> simp <;> fun_prop))
  have h3 : (fun k ↦ interactLimit l (fun g ↦ if g then S.Qa else S.Qb) (Sum.inr (Sum.inl k)) +
      if g then interactLimit l (fun g ↦ if g then S.Qa else S.Qb) (Sum.inr (Sum.inr k)) else 0) =
      if g then S.Qa else S.Qb := by
    ext k; cases g <;> simp [interactLimit]
  rw [h3] at h2
  refine tendstoInProbability_congr h2 (.of_forall fun n T ↦ ?_)
  simp only [armRows_interact, armResponse_y]
  rfl

end Convergence

end ExperimentLib.Lin2013
