module

public import ExperimentLib.Papers.Lin2013.Setup

/-!
# Lin (2013): Conditions 1-3 and the limits they imply

Section 4.2 of Lin (arXiv:1208.2301): the sequence of finite populations, Conditions 1-3, the
limiting population slopes `Q_a` and `Q_b`, and the prediction errors. The limits are written with
`limUnder`, as the paper writes `lim`; `Conditions.exists_isLimit` shows that they exist.

## Main definitions

* `Populations`: one finite population and one group size for each `n`.
* `Conditions S p`: Conditions 1-3.
* `Populations.Qa`, `Populations.Qb`: the limits of the population least squares slopes.
* `resid x z q`: the prediction error `(x - x̄) - (z - z̄) q`.

## References

* [lin2013]
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory TauCeti
open ExperimentLib.Statistics.Regression ExperimentLib.Statistics.DesignBased
open scoped Matrix Topology Matrix.Norms.Elementwise

namespace ExperimentLib.Lin2013

section Finite

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- The row `(1, z i)`. -/
def zRow (z : ι → κ → ℝ) : ι → Unit ⊕ κ → ℝ := fun i ↦ Sum.elim (fun _ ↦ 1) (z i)

/-- The matrix whose `i`th row is `(1, z i)`. -/
def zMatrix (z : ι → κ → ℝ) : Matrix ι (Unit ⊕ κ) ℝ := Matrix.of (zRow z)

/-- The slopes in the population least squares regression of `x` on `z`. -/
noncomputable def popSlope (z : ι → κ → ℝ) (x : ι → ℝ) : κ → ℝ :=
  (Matrix.of fun j k ↦ ∑ i, (z i j - zbar z j) * (z i k - zbar z k))⁻¹ *ᵥ
    fun k ↦ ∑ i, (z i k - zbar z k) * (x i - fpMean x)

/-- The prediction error `(x i - x̄) - (z i - z̄) q`. -/
noncomputable def resid (x : ι → ℝ) (z : ι → κ → ℝ) (q : κ → ℝ) : ι → ℝ :=
  fun i ↦ (x i - fpMean x) - (z i - zbar z) ⬝ᵥ q

/-- The population variance `σ²_x`, with divisor `n`. -/
noncomputable def popVar (x : ι → ℝ) : ℝ := popCov x x

omit [Fintype κ] [DecidableEq κ] in
lemma popCov_add_const (x y : ι → ℝ) (c d : ℝ) :
    popCov (fun i ↦ x i + c) (fun i ↦ y i + d) = popCov x y := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp [popCov, fpMean_def]
  · simp only [popCov, fpMean_add, fpMean_const, add_sub_add_right_eq_sub]

omit [DecidableEq κ] in
/-- The covariance of two linearly adjusted variables. -/
lemma popCov_sub_dotProduct (x y : ι → ℝ) (z : ι → κ → ℝ) (u v : κ → ℝ) :
    popCov (fun i ↦ x i - z i ⬝ᵥ u) (fun i ↦ y i - z i ⬝ᵥ v) =
      popCov x y - ∑ k, v k * popCov (fun i ↦ z i k) x - ∑ k, u k * popCov (fun i ↦ z i k) y +
        ∑ j, u j * ∑ k, v k * popCov (fun i ↦ z i j) (fun i ↦ z i k) := by
  have hm : ∀ (t : ι → ℝ) (w : κ → ℝ), fpMean (fun i ↦ t i - z i ⬝ᵥ w) =
      fpMean t - ∑ k, w k * fpMean fun i ↦ z i k := fun t w ↦ by
    rw [fpMean_sub]
    congr 1
    simp only [dotProduct, mul_comm (z _ _)]
    rw [fpMean_finset_sum]
    exact Finset.sum_congr rfl fun k _ ↦ fpMean_const_mul _ _
  have hprod : popCov (fun i ↦ x i - z i ⬝ᵥ u) (fun i ↦ y i - z i ⬝ᵥ v) =
      fpMean fun i ↦ ((x i - fpMean x) - ∑ j, u j * (z i j - fpMean fun i ↦ z i j)) *
        ((y i - fpMean y) - ∑ k, v k * (z i k - fpMean fun i ↦ z i k)) := by
    rw [popCov, hm, hm]
    congr 1
    ext i
    congr 1 <;>
    · simp only [mul_sub, Finset.sum_sub_distrib, dotProduct, mul_comm (z _ _)]
      ring
  rw [hprod]
  have hexp : ∀ i, ((x i - fpMean x) - ∑ j, u j * (z i j - fpMean fun i ↦ z i j)) *
        ((y i - fpMean y) - ∑ k, v k * (z i k - fpMean fun i ↦ z i k)) =
      (((x i - fpMean x) * (y i - fpMean y) -
        ∑ k, v k * ((z i k - fpMean fun i ↦ z i k) * (x i - fpMean x))) -
        ∑ k, u k * ((z i k - fpMean fun i ↦ z i k) * (y i - fpMean y))) +
        ∑ j, u j * ∑ k, v k * ((z i j - fpMean fun i ↦ z i j) *
          (z i k - fpMean fun i ↦ z i k)) := fun i ↦ by
    have key : ∀ A B U V : ℝ, (A - U) * (B - V) = A * B - A * V - U * B + U * V := by
      intros; ring
    rw [key, Finset.sum_mul_sum]
    have e1 : (x i - fpMean x) * ∑ k, v k * (z i k - fpMean fun i ↦ z i k) =
        ∑ k, v k * ((z i k - fpMean fun i ↦ z i k) * (x i - fpMean x)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    have e2 : (∑ j, u j * (z i j - fpMean fun i ↦ z i j)) * (y i - fpMean y) =
        ∑ k, u k * ((z i k - fpMean fun i ↦ z i k) * (y i - fpMean y)) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    have e3 : ∑ j, ∑ k, u j * (z i j - fpMean fun i ↦ z i j) *
        (v k * (z i k - fpMean fun i ↦ z i k)) =
        ∑ j, u j * ∑ k, v k * ((z i j - fpMean fun i ↦ z i j) *
          (z i k - fpMean fun i ↦ z i k)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [e1, e2, e3]
  simp only [hexp]
  rw [fpMean_add, fpMean_sub, fpMean_sub, fpMean_finset_sum, fpMean_finset_sum, fpMean_finset_sum]
  simp only [fpMean_const_mul, fpMean_finset_sum]
  rfl

omit [DecidableEq κ] in
lemma popCov_resid (x y : ι → ℝ) (z : ι → κ → ℝ) (u v : κ → ℝ) :
    popCov (resid x z u) (resid y z v) =
      popCov (fun i ↦ x i - z i ⬝ᵥ u) (fun i ↦ y i - z i ⬝ᵥ v) := by
  rw [← popCov_add_const (fun i ↦ x i - z i ⬝ᵥ u) (fun i ↦ y i - z i ⬝ᵥ v)
    (zbar z ⬝ᵥ u - fpMean x) (zbar z ⬝ᵥ v - fpMean y)]
  congr 1 <;>
  · ext i
    simp only [resid, sub_dotProduct]
    ring

lemma popSlope_eq [Nonempty ι] (z : ι → κ → ℝ) (x : ι → ℝ) :
    popSlope z x = (Matrix.of fun j k ↦ popCov (fun i ↦ z i j) fun i ↦ z i k)⁻¹ *ᵥ
      fun k ↦ popCov (fun i ↦ z i k) x := by
  have hc : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  have h1 : (Matrix.of fun j k ↦ popCov (fun i ↦ z i j) fun i ↦ z i k) =
      (Fintype.card ι : ℝ)⁻¹ •
        Matrix.of fun j k ↦ ∑ i, (z i j - zbar z j) * (z i k - zbar z k) := by
    ext j k
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, popCov, fpMean_def, zbar]
    rw [div_eq_inv_mul]
  have h2 : (fun k ↦ popCov (fun i ↦ z i k) x) = (Fintype.card ι : ℝ)⁻¹ •
      fun k ↦ ∑ i, (z i k - zbar z k) * (x i - fpMean x) := by
    ext k
    simp only [Pi.smul_apply, smul_eq_mul, popCov, fpMean_def, zbar]
    rw [div_eq_inv_mul]
  rw [h1, h2, inv_smul_matrix_inv _ hc, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul,
    mul_inv_cancel₀ hc, one_smul, popSlope]

end Finite

/-- A sequence of finite populations: `n` subjects with potential outcomes `a n`, `b n` and
covariates `z n`, of whom `nA n` are assigned to treatment `A`. -/
structure Populations (κ : Type*) where
  a : ∀ n, Fin n → ℝ
  b : ∀ n, Fin n → ℝ
  z : ∀ n, Fin n → κ → ℝ
  nA : ℕ → ℕ
  nA_le : ∀ n, nA n ≤ n

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The law of the assignment: a simple random sample of `nA n` of the `n` subjects gets
treatment `A`. -/
noncomputable def Populations.law (S : Populations κ) (n : ℕ) : Measure (Fin n → Bool) :=
  creSubsetMeasure (Fin n) (S.nA n)

omit [Fintype κ] [DecidableEq κ] in
instance (S : Populations κ) (n : ℕ) : IsProbabilityMeasure (S.law n) :=
  isProbabilityMeasure_creSubsetMeasure (by simpa using S.nA_le n)

/-- The observed outcomes. -/
def Populations.Y (S : Populations κ) (n : ℕ) (T : Fin n → Bool) : Fin n → ℝ :=
  observed T (S.a n) (S.b n)

/-- The average treatment effect in the population of size `n`. -/
noncomputable def Populations.ATE (S : Populations κ) (n : ℕ) : ℝ := ate (S.a n) (S.b n)

/-- `Q_a`, the limit of the slopes in the population regression of `a` on `z`. -/
noncomputable def Populations.Qa (S : Populations κ) : κ → ℝ :=
  limUnder atTop fun n ↦ popSlope (S.z n) (S.a n)

/-- `Q_b`, the limit of the slopes in the population regression of `b` on `z`. -/
noncomputable def Populations.Qb (S : Populations κ) : κ → ℝ :=
  limUnder atTop fun n ↦ popSlope (S.z n) (S.b n)

/-- `Q = p_A Q_a + (1 - p_A) Q_b`, the limit of the pooled slope. -/
noncomputable def Populations.Q (S : Populations κ) (p : ℝ) : κ → ℝ :=
  p • S.Qa + (1 - p) • S.Qb

/-- `Q_E = (1 - p_A) Q_a + p_A Q_b`. -/
noncomputable def Populations.QE (S : Populations κ) (p : ℝ) : κ → ℝ :=
  (1 - p) • S.Qa + p • S.Qb

/-- The limit of the population covariance of two variables. -/
noncomputable def limCov (x y : ∀ n, Fin n → ℝ) : ℝ := limUnder atTop fun n ↦ popCov (x n) (y n)

/-- The limit of the population variance of a variable. -/
noncomputable def limVar (x : ∀ n, Fin n → ℝ) : ℝ := limUnder atTop fun n ↦ popVar (x n)

/-- **Conditions 1-3** of Lin (2013). -/
structure Conditions (S : Populations κ) (p : ℝ) : Prop where
  /-- Condition 1: bounded fourth moments. -/
  fourth : ∃ L, ∀ n, fpMean (fun i ↦ S.a n i ^ 4) < L ∧ fpMean (fun i ↦ S.b n i ^ 4) < L ∧
    ∀ k, fpMean (fun i ↦ S.z n i k ^ 4) < L
  /-- Condition 2, first part: `n⁻¹ Z'Z` converges to an invertible matrix. -/
  gram : ∃ H : Matrix (Unit ⊕ κ) (Unit ⊕ κ) ℝ, IsUnit H.det ∧
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • gramMatrix (zMatrix (S.z n))) atTop (𝓝 H)
  /-- Condition 2, second part: the population means of `a`, `b`, `a²`, `b²`, `ab`, `az`, and
  `bz` converge. -/
  moments : (∃ l, Tendsto (fun n ↦ fpMean (S.a n)) atTop (𝓝 l)) ∧
    (∃ l, Tendsto (fun n ↦ fpMean (S.b n)) atTop (𝓝 l)) ∧
    (∃ l, Tendsto (fun n ↦ fpMean fun i ↦ S.a n i ^ 2) atTop (𝓝 l)) ∧
    (∃ l, Tendsto (fun n ↦ fpMean fun i ↦ S.b n i ^ 2) atTop (𝓝 l)) ∧
    (∃ l, Tendsto (fun n ↦ fpMean fun i ↦ S.a n i * S.b n i) atTop (𝓝 l)) ∧
    (∃ l : κ → ℝ, Tendsto (fun n k ↦ fpMean fun i ↦ S.a n i * S.z n i k) atTop (𝓝 l)) ∧
    ∃ l : κ → ℝ, Tendsto (fun n k ↦ fpMean fun i ↦ S.b n i * S.z n i k) atTop (𝓝 l)
  /-- Condition 3: the share of treatment `A` converges to `p`. -/
  share : Tendsto (fun n ↦ (S.nA n : ℝ) / n) atTop (𝓝 p)
  share_pos : 0 < p
  share_lt_one : p < 1

/-- The potential outcome of each group. -/
def Populations.y (S : Populations κ) : Bool → ∀ n, Fin n → ℝ := fun g ↦ if g then S.a else S.b

/-- The limits of the population moments. -/
structure LimitValues (κ : Type*) where
  /-- Limit of `z̄`. -/
  mu : κ → ℝ
  /-- Limits of the mean potential outcomes. -/
  ybar : Bool → ℝ
  /-- Limits of the covariances of the potential outcomes. -/
  vyy : Bool → Bool → ℝ
  /-- Limits of the covariances of the covariates with the potential outcomes. -/
  s : Bool → κ → ℝ
  /-- Limit of the covariance matrix of the covariates. -/
  szz : Matrix κ κ ℝ

/-- The limit of `n⁻¹ Z'Z`, in terms of the mean and the covariance matrix. -/
def LimitValues.H (l : LimitValues κ) : Matrix (Unit ⊕ κ) (Unit ⊕ κ) ℝ :=
  Matrix.of fun j k ↦ match j, k with
    | Sum.inl _, Sum.inl _ => 1
    | Sum.inl _, Sum.inr k => l.mu k
    | Sum.inr j, Sum.inl _ => l.mu j
    | Sum.inr j, Sum.inr k => l.szz j k + l.mu j * l.mu k

/-- The limit of `n⁻¹ Z'y`. -/
def LimitValues.m (l : LimitValues κ) (g : Bool) : Unit ⊕ κ → ℝ :=
  Sum.elim (fun _ ↦ l.ybar g) fun k ↦ l.s g k + l.mu k * l.ybar g

/-- `l` holds the limits of the moments of the populations `S`. -/
structure IsLimit (S : Populations κ) (l : LimitValues κ) : Prop where
  covariates : CovariateLimits (fun n ↦ zRow (S.z n)) S.y l.H l.m
  posDef : l.szz.PosDef
  mean_z : ∀ k, Tendsto (fun n ↦ zbar (S.z n) k) atTop (𝓝 (l.mu k))
  cov_yy : ∀ g h, Tendsto (fun n ↦ popCov (S.y g n) (S.y h n)) atTop (𝓝 (l.vyy g h))
  cov_zy : ∀ g k, Tendsto (fun n ↦ popCov (fun i ↦ S.z n i k) (S.y g n)) atTop (𝓝 (l.s g k))
  cov_zz : ∀ j k, Tendsto (fun n ↦ popCov (fun i ↦ S.z n i j) fun i ↦ S.z n i k) atTop
    (𝓝 (l.szz j k))

omit [DecidableEq κ] in
lemma LimitValues.H_quadratic (l : LimitValues κ) (v : κ → ℝ) :
    Sum.elim (fun _ ↦ -(l.mu ⬝ᵥ v)) v ⬝ᵥ (l.H *ᵥ Sum.elim (fun _ ↦ -(l.mu ⬝ᵥ v)) v) =
      v ⬝ᵥ (l.szz *ᵥ v) := by
  have h1 : ∀ j, (l.H *ᵥ Sum.elim (fun _ : Unit ↦ -(l.mu ⬝ᵥ v)) v) (Sum.inr j) =
      (l.szz *ᵥ v) j := fun j ↦ by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, LimitValues.H, Matrix.of_apply,
      Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton, add_mul,
      Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    ring
  have h0 : (l.H *ᵥ Sum.elim (fun _ : Unit ↦ -(l.mu ⬝ᵥ v)) v) (Sum.inl ()) = 0 := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, LimitValues.H, Matrix.of_apply,
      Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton]
    ring
  have key : ∀ (c : ℝ) (w : Unit ⊕ κ → ℝ), Sum.elim (fun _ : Unit ↦ c) v ⬝ᵥ w =
      c * w (Sum.inl ()) + ∑ j, v j * w (Sum.inr j) := fun c w ↦ by
    simp [dotProduct, Fintype.sum_sum_type]
  rw [key, h0, mul_zero, zero_add]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [h1]

/-- Conditions 1-3 imply that all the limits exist, and that the limiting covariance matrix of the
covariates is positive definite. -/
theorem Conditions.exists_isLimit {S : Populations κ} {p : ℝ} (h : Conditions S p) :
    ∃ l, IsLimit S l := by
  obtain ⟨H, hHu, hH⟩ := h.gram
  obtain ⟨⟨a1, ha1⟩, ⟨b1, hb1⟩, ⟨a2, ha2⟩, ⟨b2, hb2⟩, ⟨ab, hab⟩, ⟨az, haz⟩, ⟨bz, hbz⟩⟩ := h.moments
  obtain ⟨L, hL⟩ := h.fourth
  have hgram : ∀ j k, Tendsto (fun n ↦ fpMean fun i ↦ zRow (S.z n) i j * zRow (S.z n) i k)
      atTop (𝓝 (H j k)) := fun j k ↦ by
    refine ((tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hH j)) k).congr fun n ↦ ?_
    simp [fpMean_def, gramMatrix_apply, div_eq_inv_mul, zMatrix]
  have hmu : ∀ k, Tendsto (fun n ↦ zbar (S.z n) k) atTop (𝓝 (H (Sum.inl ()) (Sum.inr k))) :=
    fun k ↦ (hgram (Sum.inl ()) (Sum.inr k)).congr fun n ↦ by simp [zRow, zbar]
  have hzz : ∀ j k, Tendsto (fun n ↦ fpMean fun i ↦ S.z n i j * S.z n i k) atTop
      (𝓝 (H (Sum.inr j) (Sum.inr k))) :=
    fun j k ↦ (hgram (Sum.inr j) (Sum.inr k)).congr fun n ↦ by simp [zRow]
  have hone : H (Sum.inl ()) (Sum.inl ()) = 1 := by
    refine tendsto_nhds_unique (hgram (Sum.inl ()) (Sum.inl ())) ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    simp [zRow, fpMean_const]
  have hsymm : ∀ k, H (Sum.inr k) (Sum.inl ()) = H (Sum.inl ()) (Sum.inr k) := fun k ↦
    tendsto_nhds_unique (hgram (Sum.inr k) (Sum.inl ())) ((hgram (Sum.inl ()) (Sum.inr k)).congr
      fun n ↦ by simp only [mul_comm])
  let ybar : Bool → ℝ := fun g ↦ if g then a1 else b1
  let yz : Bool → κ → ℝ := fun g ↦ if g then az else bz
  let yy : Bool → Bool → ℝ := fun g h ↦ if g then (if h then a2 else ab) else (if h then ab else b2)
  have hybar : ∀ g, Tendsto (fun n ↦ fpMean (S.y g n)) atTop (𝓝 (ybar g)) := by
    intro g; cases g <;> simpa [Populations.y, ybar]
  have hyz : ∀ g k, Tendsto (fun n ↦ fpMean fun i ↦ S.z n i k * S.y g n i) atTop
      (𝓝 (yz g k)) := by
    intro g k
    cases g
    · simpa [Populations.y, yz, mul_comm] using (tendsto_pi_nhds.1 hbz) k
    · simpa [Populations.y, yz, mul_comm] using (tendsto_pi_nhds.1 haz) k
  have hyy : ∀ g h, Tendsto (fun n ↦ fpMean fun i ↦ S.y g n i * S.y h n i) atTop
      (𝓝 (yy g h)) := by
    intro g h
    cases g <;> cases h
    · simpa [Populations.y, yy, sq] using hb2
    · simpa [Populations.y, yy, mul_comm] using hab
    · simpa [Populations.y, yy] using hab
    · simpa [Populations.y, yy, sq] using ha2
  let l : LimitValues κ :=
    { mu := fun k ↦ H (Sum.inl ()) (Sum.inr k)
      ybar := ybar
      vyy := fun g h ↦ yy g h - ybar g * ybar h
      s := fun g k ↦ yz g k - H (Sum.inl ()) (Sum.inr k) * ybar g
      szz := Matrix.of fun j k ↦ H (Sum.inr j) (Sum.inr k) -
        H (Sum.inl ()) (Sum.inr j) * H (Sum.inl ()) (Sum.inr k) }
  have hlH : l.H = H := by
    ext (j | j) (k | k)
    · exact hone.symm
    · rfl
    · exact (hsymm j).symm
    · simp [LimitValues.H, l]
  have hcov : CovariateLimits (fun n ↦ zRow (S.z n)) S.y l.H l.m := by
    refine ⟨⟨|L| + 1, fun n j ↦ ?_⟩, ⟨L, fun g n ↦ ?_⟩, fun j k ↦ hlH ▸ hgram j k, fun g j ↦ ?_⟩
    · rcases j with j | k
      · simp only [zRow, Sum.elim_inl, one_pow]
        rcases isEmpty_or_nonempty (Fin n) with h0 | h0
        · simp only [fpMean_def, Finset.univ_eq_empty, Finset.sum_empty, zero_div]; positivity
        · rw [fpMean_const]; linarith [abs_nonneg L]
      · simp only [zRow, Sum.elim_inr]
        linarith [((hL n).2.2 k), le_abs_self L]
    · cases g
      · exact (hL n).2.1.le
      · exact (hL n).1.le
    · rcases j with j | k
      · simpa [zRow, LimitValues.m, l] using hybar g
      · simpa [zRow, LimitValues.m, l] using hyz g k
  have hHpos : l.H.PosDef := hcov.posDef (hlH ▸ hHu)
  refine ⟨l, hcov, ?_, hmu, fun g h ↦ ?_, fun g k ↦ ?_, fun j k ↦ ?_⟩
  · have hs : l.szz.IsHermitian := by
      refine Matrix.isHermitian_iff_isSymm.mpr ?_
      ext j k
      have := tendsto_nhds_unique (hzz k j) ((hzz j k).congr fun n ↦ by simp only [mul_comm])
      simp only [Matrix.transpose_apply, l, Matrix.of_apply, this, mul_comm]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hs fun v hv ↦ ?_
    rw [star_trivial, ← l.H_quadratic v]
    have := hHpos.dotProduct_mulVec_pos (x := Sum.elim (fun _ ↦ -(l.mu ⬝ᵥ v)) v)
      fun h0 ↦ hv (funext fun k ↦ congrFun h0 (Sum.inr k))
    simpa using this
  · simp only [popCov_eq]
    exact (hyy g h).sub ((hybar g).mul (hybar h))
  · simp only [popCov_eq]
    exact (hyz g k).sub ((hmu k).mul (hybar g))
  · simp only [popCov_eq]
    exact (hzz j k).sub ((hmu j).mul (hmu k))

namespace IsLimit

variable {S : Populations κ} {l : LimitValues κ}

/-- The population slopes converge. -/
lemma tendsto_popSlope (hl : IsLimit S l) (g : Bool) :
    Tendsto (fun n ↦ popSlope (S.z n) (S.y g n)) atTop (𝓝 (l.szz⁻¹ *ᵥ l.s g)) := by
  have hdet : IsUnit l.szz.det := (Matrix.isUnit_iff_isUnit_det _).1 hl.posDef.isUnit
  have h1 : Tendsto (fun n ↦ (Matrix.of fun j k ↦ popCov (fun i ↦ S.z n i j) fun i ↦ S.z n i k :
      Matrix κ κ ℝ)) atTop (𝓝 l.szz) :=
    tendsto_pi_nhds.2 fun j ↦ tendsto_pi_nhds.2 fun k ↦ hl.cov_zz j k
  have h2 : Tendsto (fun n k ↦ popCov (fun i ↦ S.z n i k) (S.y g n)) atTop (𝓝 (l.s g)) :=
    tendsto_pi_nhds.2 fun k ↦ hl.cov_zy g k
  have h3 := (continuousAt_matrix_inv hdet).tendsto.comp h1
  have h4 : Continuous fun q : Matrix κ κ ℝ × (κ → ℝ) ↦ q.1 *ᵥ q.2 :=
    continuous_fst.matrix_mulVec continuous_snd
  refine ((h4.tendsto _).comp (h3.prodMk_nhds h2)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [popSlope_eq]
  rfl

lemma Qa_eq (hl : IsLimit S l) : S.Qa = l.szz⁻¹ *ᵥ l.s true :=
  (hl.tendsto_popSlope true).limUnder_eq

lemma Qb_eq (hl : IsLimit S l) : S.Qb = l.szz⁻¹ *ᵥ l.s false :=
  (hl.tendsto_popSlope false).limUnder_eq

lemma szz_mulVec_Qa (hl : IsLimit S l) : l.szz *ᵥ S.Qa = l.s true := by
  rw [hl.Qa_eq, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).1 hl.posDef.isUnit), Matrix.one_mulVec]

lemma szz_mulVec_Qb (hl : IsLimit S l) : l.szz *ᵥ S.Qb = l.s false := by
  rw [hl.Qb_eq, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).1 hl.posDef.isUnit), Matrix.one_mulVec]

omit [DecidableEq κ] in
/-- The covariance of two prediction errors converges. -/
lemma tendsto_popCov_resid (hl : IsLimit S l) (g h : Bool) (u v : κ → ℝ) :
    Tendsto (fun n ↦ popCov (resid (S.y g n) (S.z n) u) (resid (S.y h n) (S.z n) v)) atTop
      (𝓝 (l.vyy g h - v ⬝ᵥ l.s g - u ⬝ᵥ l.s h + u ⬝ᵥ (l.szz *ᵥ v))) := by
  have hlim := (((hl.cov_yy g h).sub (tendsto_finsetSum Finset.univ fun k _ ↦
    (hl.cov_zy g k).const_mul (v k))).sub (tendsto_finsetSum Finset.univ fun k _ ↦
    (hl.cov_zy h k).const_mul (u k))).add (tendsto_finsetSum Finset.univ fun j _ ↦
    (tendsto_finsetSum Finset.univ fun k _ ↦ (hl.cov_zz j k).const_mul (v k)).const_mul (u j))
  have hval : l.vyy g h - ∑ k, v k * l.s g k - ∑ k, u k * l.s h k +
      ∑ j, u j * ∑ k, v k * l.szz j k =
      l.vyy g h - v ⬝ᵥ l.s g - u ⬝ᵥ l.s h + u ⬝ᵥ (l.szz *ᵥ v) := by
    simp only [dotProduct, Matrix.mulVec, mul_comm (v _) (l.szz _ _)]
  rw [hval] at hlim
  refine hlim.congr fun n ↦ ?_
  rw [popCov_resid, popCov_sub_dotProduct]

end IsLimit

end ExperimentLib.Lin2013
