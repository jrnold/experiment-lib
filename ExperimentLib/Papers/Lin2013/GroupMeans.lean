module

public import ExperimentLib.Papers.Lin2013.Sandwich
public import ExperimentLib.Papers.Lin2013.Centered

/-!
# Lin (2013): laws of large numbers for group means

Lemmas 1, 7, and 9 of the supplement: group means of products, of squared linear forms, and of
squared residuals converge in probability to limits of population means.

## Main results

* `Conditions.tendsto_armMean`: group means converge when second moments are bounded.
* `Conditions.groupMeans`: Lemma 1. `Conditions.tendsto_armMean_sq`: Lemma 7.
* `Conditions.tendsto_armMean_residual`, `Conditions.bounded_residual_moments`: Lemma 9.

## References

* [lin2013]
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory TauCeti
open ExperimentLib.Statistics.Regression ExperimentLib.Statistics.DesignBased
open scoped Matrix Topology Matrix.Norms.Elementwise

namespace ExperimentLib.Lin2013

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {S : Populations κ} {p : ℝ}

/-- Group means converge in probability to the limits of the population means when the second
moments are bounded. -/
theorem Conditions.tendsto_armMean (h : Conditions S p) (g : Bool) {q : ∀ n, Fin n → ℝ} {K l : ℝ}
    (hK : ∀ n, fpMean (fun i ↦ q n i ^ 2) ≤ K) (hl : Tendsto (fun n ↦ fpMean (q n)) atTop (𝓝 l)) :
    TendstoInProbability S.law (fun n T ↦ armMean T (q n) g) atTop l := by
  have hpos := boolShare_pos h.share_pos h.share_lt_one g
  have hone : Tendsto (fun n ↦ fpMean fun _ : Fin n ↦ (1 : ℝ)) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rw [fpMean_const]
  have h1 := h.armLLN g q K l hK hl
  have h2 := h.armLLN g (fun _ _ ↦ 1) 1 1 (fun n ↦ by
    simp only [one_pow, fpMean_def, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact div_self_le_one _) hone
  rw [mul_one] at h2
  have h3 := (h1.prodMk h2).continuousAt_comp (g := fun x : ℝ × ℝ ↦ x.1 / x.2)
    (continuousAt_fst.div continuousAt_snd hpos.ne')
  simp only [mul_div_cancel_left₀ _ hpos.ne'] at h3
  refine tendstoInProbability_congr h3 ?_
  filter_upwards [eventually_gt_atTop 0] with n hn T
  have hn' : (n : ℝ) ≠ 0 := by positivity
  simp only [armShare, Fintype.card_fin, ← sum_armSet_eq_ite]
  rw [div_div_div_cancel_right₀ hn', armMean_def]
  simp

omit [DecidableEq κ] in
lemma fpMean_sq_mul_le {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    fpMean (fun i ↦ (x i * y i) ^ 2) ≤ fpMean (fun i ↦ x i ^ 4) + fpMean fun i ↦ y i ^ 4 := by
  rw [← fpMean_add]
  refine fpMean_mono fun i ↦ ?_
  nlinarith [sq_nonneg (x i ^ 2 - y i ^ 2), sq_nonneg (x i ^ 2), sq_nonneg (y i ^ 2)]

omit [Fintype κ] [DecidableEq κ] in
/-- The regressors `(1, z)` and outcomes have uniformly bounded fourth moments. -/
lemma IsLimit.exists_bound_row {l : LimitValues κ} (hl : IsLimit S l) :
    ∃ K, (∀ n j, fpMean (fun i ↦ zRow (S.z n) i j ^ 4) ≤ K) ∧
      ∀ g n, fpMean (fun i ↦ S.y g n i ^ 4) ≤ K := by
  obtain ⟨K₁, h₁⟩ := hl.covariates.bound_w
  obtain ⟨K₂, h₂⟩ := hl.covariates.bound_y
  exact ⟨max K₁ K₂, fun n j ↦ (h₁ n j).trans (le_max_left _ _),
    fun g n ↦ (h₂ g n).trans (le_max_right _ _)⟩

/-- **Lemma 1**: the group means of the potential outcomes, the covariates, and their products
converge in probability to the limits of the population means. Taking `j` or `k` to be the
intercept `Sum.inl ()` gives the means of single variables. -/
theorem Conditions.groupMeans (h : Conditions S p) (g : Bool) :
    (∀ g₁ g₂, TendstoInProbability S.law (fun n T ↦ armMean T (fun i ↦ S.y g₁ n i * S.y g₂ n i) g)
        atTop (limUnder atTop fun n ↦ fpMean fun i ↦ S.y g₁ n i * S.y g₂ n i)) ∧
      (∀ g₁ j, TendstoInProbability S.law
        (fun n T ↦ armMean T (fun i ↦ S.y g₁ n i * zRow (S.z n) i j) g)
        atTop (limUnder atTop fun n ↦ fpMean fun i ↦ S.y g₁ n i * zRow (S.z n) i j)) ∧
      ∀ j k, TendstoInProbability S.law
        (fun n T ↦ armMean T (fun i ↦ zRow (S.z n) i j * zRow (S.z n) i k) g)
        atTop (limUnder atTop fun n ↦ fpMean fun i ↦ zRow (S.z n) i j * zRow (S.z n) i k) := by
  obtain ⟨l, hl⟩ := h.exists_isLimit
  obtain ⟨K, hKz, hKy⟩ := hl.exists_bound_row
  have hyy : ∀ g₁ g₂, ∃ v, Tendsto (fun n ↦ fpMean fun i ↦ S.y g₁ n i * S.y g₂ n i) atTop
      (𝓝 v) := fun g₁ g₂ ↦ by
    have hm : ∀ g, Tendsto (fun n ↦ fpMean (S.y g n)) atTop (𝓝 (l.ybar g)) := fun g ↦ by
      simpa [zRow, LimitValues.m] using hl.covariates.cross g (Sum.inl ())
    refine ⟨_, ((hl.cov_yy g₁ g₂).add ((hm g₁).mul (hm g₂))).congr fun n ↦ ?_⟩
    rw [popCov_eq]; ring
  have key : ∀ x y : ∀ n, Fin n → ℝ, (∀ n, fpMean (fun i ↦ x n i ^ 4) ≤ K) →
      (∀ n, fpMean (fun i ↦ y n i ^ 4) ≤ K) →
      (∃ v, Tendsto (fun n ↦ fpMean fun i ↦ x n i * y n i) atTop (𝓝 v)) →
      TendstoInProbability S.law (fun n T ↦ armMean T (fun i ↦ x n i * y n i) g)
        atTop (limUnder atTop fun n ↦ fpMean fun i ↦ x n i * y n i) := fun x y hx hy ⟨v, hv⟩ ↦ by
    rw [hv.limUnder_eq]
    exact h.tendsto_armMean g (K := K + K)
      (fun n ↦ (fpMean_sq_mul_le _ _).trans (add_le_add (hx n) (hy n))) hv
  refine ⟨fun g₁ g₂ ↦ key _ _ (hKy g₁) (hKy g₂) (hyy g₁ g₂), fun g₁ j ↦ key _ _ (hKy g₁)
    (fun n ↦ hKz n j) ⟨_, (hl.covariates.cross g₁ j).congr fun n ↦ by simp only [mul_comm]⟩,
    fun j k ↦ key _ _ (fun n ↦ hKz n j) (fun n ↦ hKz n k) ⟨_, hl.covariates.gram j k⟩⟩

/-- **Lemma 7**: the group means of `(a + z θ)²` in group `A` and of `(b + z θ)²` in group `B`
converge in probability to the limits of the population means. -/
theorem Conditions.tendsto_armMean_sq (h : Conditions S p) (g : Bool) (θ : κ → ℝ) :
    TendstoInProbability S.law (fun n T ↦ armMean T (fun i ↦ (S.y g n i + S.z n i ⬝ᵥ θ) ^ 2) g)
      atTop (limUnder atTop fun n ↦ fpMean fun i ↦ (S.y g n i + S.z n i ⬝ᵥ θ) ^ 2) := by
  obtain ⟨l, hl⟩ := h.exists_isLimit
  obtain ⟨K, hK⟩ := h.exists_bound_adjusted g (-θ)
  simp only [dotProduct_neg, sub_neg_eq_add] at hK
  have hlim := hl.tendsto_sq_residual g (-θ) (α := fun _ ↦ 0 + l.intercept g (-θ)) (by simp)
  have hcov := hl.tendsto_popCov_resid g g (-θ) (-θ)
  have hm : Tendsto (fun n ↦ fpMean fun i ↦ S.y g n i + S.z n i ⬝ᵥ θ) atTop
      (𝓝 (l.ybar g + ∑ k, θ k * l.mu k)) := by
    have h1 : Tendsto (fun n ↦ fpMean (S.y g n)) atTop (𝓝 (l.ybar g)) := by
      simpa [zRow, LimitValues.m] using hl.covariates.cross g (Sum.inl ())
    have h2 : Tendsto (fun n ↦ ∑ k, θ k * zbar (S.z n) k) atTop (𝓝 (∑ k, θ k * l.mu k)) :=
      tendsto_finsetSum _ fun k _ ↦ (hl.mean_z k).const_mul _
    refine (h1.add h2).congr fun n ↦ ?_
    rw [fpMean_add]
    congr 1
    simp only [dotProduct, mul_comm (S.z _ _ _)]
    rw [fpMean_finset_sum]
    exact Finset.sum_congr rfl fun k _ ↦ (fpMean_const_mul _ _).symm
  have hsq : ∃ v, Tendsto (fun n ↦ fpMean fun i ↦ (S.y g n i + S.z n i ⬝ᵥ θ) ^ 2) atTop
      (𝓝 v) := by
    refine ⟨_, (hcov.add (hm.mul hm)).congr fun n ↦ ?_⟩
    rw [popCov_resid, popCov_eq]
    simp only [dotProduct_neg, sub_neg_eq_add, sq]
    ring
  obtain ⟨v, hv⟩ := hsq
  rw [hv.limUnder_eq]
  refine h.tendsto_armMean g (K := K) (fun n ↦ ?_) hv
  refine le_of_eq_of_le ?_ (hK n)
  congr 1
  ext i
  ring

section Residuals

/-- The residuals of the regression of `Y` on `T`, `1 - T`, and `z - z̄` (which is `z` under
Condition 4). -/
noncomputable def residAdj {ι : Type*} [Fintype ι] (T : ι → Bool) (Y : ι → ℝ) (z : ι → κ → ℝ) :
    ι → ℝ :=
  multipleOlsResidual (centeredDesign T z) Y

/-- The coefficients on `(1, z)` that the pooled regression implies for group `g`. -/
noncomputable def groupCoef {ι : Type*} [Fintype ι] (T : ι → Bool) (Y : ι → ℝ) (z : ι → κ → ℝ)
    (g : Bool) : Unit ⊕ κ → ℝ :=
  (adjCoef g)ᵀ *ᵥ multipleOlsEstimate (adjDesign T z) Y

omit [DecidableEq κ] in
lemma zRow_dotProduct {ι : Type*} (z : ι → κ → ℝ) (i : ι) (v : Unit ⊕ κ → ℝ) :
    zRow z i ⬝ᵥ v = v (Sum.inl ()) + z i ⬝ᵥ fun k ↦ v (Sum.inr k) := by
  simp [zRow, dotProduct, Fintype.sum_sum_type]

lemma residAdj_eq (n : ℕ) (T : Fin n → Bool) (i : Fin n) :
    residAdj T (S.Y n T) (S.z n) i = S.y (T i) n i -
      zRow (S.z n) i ⬝ᵥ groupCoef T (S.Y n T) (S.z n) (T i) := by
  rw [residAdj, centeredDesign_eq, multipleOlsResidual_mul_right _ (isUnit_det_toDummies _),
    multipleOlsResidual_apply]
  congr 1
  · simp only [Populations.Y, observed, Populations.y]
    cases T i <;> simp
  · set β := multipleOlsEstimate (adjDesign T (S.z n)) (S.Y n T) with hβ
    change adjDesign T (S.z n) i ⬝ᵥ β = _
    conv_lhs => rw [sum_elim_coef β]
    rw [adjDesign_dotProduct, groupCoef, ← hβ, adjCoef_transpose_mulVec, zRow_dotProduct]
    simp

lemma Conditions.tendsto_groupCoef (h : Conditions S p) {l : LimitValues κ} (hl : IsLimit S l)
    (g : Bool) :
    TendstoInProbability S.law (fun n T ↦ groupCoef T (S.Y n T) (S.z n) g) atTop
      (Sum.elim (fun _ ↦ l.intercept g (S.Q p)) (S.Q p)) := by
  have h1 := h.tendsto_scaledCoef hl (c := fun _ _ ↦ 1) (fun _ ↦ tendsto_const_nhds)
    (fun _ ↦ one_ne_zero) hl.balance_adj
  simp only [scaledCoef_one] at h1
  have h2 := h1.continuousAt_comp (g := fun v ↦ (adjCoef (κ := κ) g)ᵀ *ᵥ v)
    (continuous_const.matrix_mulVec continuous_id).continuousAt
  rwa [adjCoef_transpose_mulVec_adjLimit] at h2

/-- **Lemma 9**, first part: the mean squared residuals of the pooled regression within each group
converge in probability to the limiting variances of the prediction errors `a**` and `b**`. -/
theorem Conditions.tendsto_armMean_residual (h : Conditions S p) (g : Bool) :
    TendstoInProbability S.law
      (fun n T ↦ armMean T (fun i ↦ residAdj T (S.Y n T) (S.z n) i ^ 2) g) atTop
      (limVar fun n ↦ resid (S.y g n) (S.z n) (S.Q p)) := by
  obtain ⟨l, hl⟩ := h.exists_isLimit
  obtain ⟨hyy, hyz, hzz⟩ := h.groupMeans g
  -- The mean of `(y - w v)²` as a function of the means of `y²`, `y w`, `w w'` and of `v`.
  let F : (ℝ × ((Unit ⊕ κ) → ℝ)) × (((Unit ⊕ κ) → (Unit ⊕ κ) → ℝ) × ((Unit ⊕ κ) → ℝ)) → ℝ :=
    fun x ↦ x.1.1 - 2 * ∑ j, x.2.2 j * x.1.2 j + ∑ j, x.2.2 j * ∑ k, x.2.2 k * x.2.1 j k
  have hF : Continuous F := by fun_prop
  have hexp : ∀ (n : ℕ) (i : Fin n) (v : Unit ⊕ κ → ℝ),
      (S.y g n i - zRow (S.z n) i ⬝ᵥ v) ^ 2 = S.y g n i * S.y g n i -
        2 * ∑ j, v j * (S.y g n i * zRow (S.z n) i j) +
        ∑ j, v j * ∑ k, v k * (zRow (S.z n) i j * zRow (S.z n) i k) := fun n i v ↦ by
    have e1 : ∑ j, v j * (S.y g n i * zRow (S.z n) i j) =
        S.y g n i * (zRow (S.z n) i ⬝ᵥ v) := by
      rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have e2 : ∑ j, v j * ∑ k, v k * (zRow (S.z n) i j * zRow (S.z n) i k) =
        (zRow (S.z n) i ⬝ᵥ v) * (zRow (S.z n) i ⬝ᵥ v) := by
      rw [dotProduct, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [e1, e2]
    ring
  have harm : ∀ (n : ℕ) (T : Fin n → Bool) (v : Unit ⊕ κ → ℝ),
      armMean T (fun i ↦ (S.y g n i - zRow (S.z n) i ⬝ᵥ v) ^ 2) g =
      F ((armMean T (fun i ↦ S.y g n i * S.y g n i) g,
        fun j ↦ armMean T (fun i ↦ S.y g n i * zRow (S.z n) i j) g),
        (fun j k ↦ armMean T (fun i ↦ zRow (S.z n) i j * zRow (S.z n) i k) g, v)) := by
    intro n T v
    simp only [hexp, F, armMean_def, Finset.sum_add_distrib, Finset.sum_sub_distrib, add_div,
      sub_div, ← Finset.mul_sum]
    congr 1
    · congr 1
      rw [mul_div_assoc, Finset.sum_comm, Finset.sum_div]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.mul_sum, mul_div_assoc]
    · rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.mul_sum, mul_div_assoc, Finset.sum_comm, Finset.sum_div]
      congr 1
      exact Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.mul_sum, mul_div_assoc]
  have hpop : ∀ (n : ℕ) (v : Unit ⊕ κ → ℝ),
      fpMean (fun i ↦ (S.y g n i - zRow (S.z n) i ⬝ᵥ v) ^ 2) =
      F ((fpMean fun i ↦ S.y g n i * S.y g n i,
        fun j ↦ fpMean fun i ↦ S.y g n i * zRow (S.z n) i j),
        (fun j k ↦ fpMean fun i ↦ zRow (S.z n) i j * zRow (S.z n) i k, v)) := by
    intro n v
    simp only [hexp, F]
    rw [fpMean_add, fpMean_sub, fpMean_const_mul, fpMean_finset_sum, fpMean_finset_sum]
    simp only [fpMean_const_mul, fpMean_finset_sum]
  set v₀ : Unit ⊕ κ → ℝ := Sum.elim (fun _ ↦ l.intercept g (S.Q p)) (S.Q p) with hv₀
  have hconv := (((hyy g g).prodMk (tendstoInProbability_pi_iff.2 fun j ↦ hyz g j)).prodMk
    ((tendstoInProbability_pi_iff.2 fun j ↦ tendstoInProbability_pi_iff.2 fun k ↦ hzz j k).prodMk
      (h.tendsto_groupCoef hl g))).continuousAt_comp (g := F) hF.continuousAt
  -- The limit is that of the population means at the limiting coefficients.
  have hyyl : Tendsto (fun n ↦ fpMean fun i ↦ S.y g n i * S.y g n i) atTop
      (𝓝 (limUnder atTop fun n ↦ fpMean fun i ↦ S.y g n i * S.y g n i)) := by
    have hm : Tendsto (fun n ↦ fpMean (S.y g n)) atTop (𝓝 (l.ybar g)) := by
      simpa [zRow, LimitValues.m] using hl.covariates.cross g (Sum.inl ())
    refine tendsto_nhds_limUnder ⟨_, ((hl.cov_yy g g).add (hm.mul hm)).congr fun n ↦ ?_⟩
    rw [popCov_eq]; ring
  have hyzl : ∀ j, Tendsto (fun n ↦ fpMean fun i ↦ S.y g n i * zRow (S.z n) i j) atTop
      (𝓝 (limUnder atTop fun n ↦ fpMean fun i ↦ S.y g n i * zRow (S.z n) i j)) := fun j ↦
    tendsto_nhds_limUnder ⟨_, (hl.covariates.cross g j).congr fun n ↦ by simp only [mul_comm]⟩
  have hzzl : ∀ j k, Tendsto (fun n ↦ fpMean fun i ↦ zRow (S.z n) i j * zRow (S.z n) i k) atTop
      (𝓝 (limUnder atTop fun n ↦ fpMean fun i ↦ zRow (S.z n) i j * zRow (S.z n) i k)) :=
    fun j k ↦ tendsto_nhds_limUnder ⟨_, hl.covariates.gram j k⟩
  have hdet := (hF.tendsto _).comp ((hyyl.prodMk_nhds (tendsto_pi_nhds.2 hyzl)).prodMk_nhds
    ((tendsto_pi_nhds.2 fun j ↦ tendsto_pi_nhds.2 fun k ↦ hzzl j k).prodMk_nhds
      (tendsto_const_nhds (x := v₀))))
  have hdet2 := hl.tendsto_sq_residual g (S.Q p) (α := fun _ ↦ l.intercept g (S.Q p))
    tendsto_const_nhds
  have heq := tendsto_nhds_unique (hdet.congr fun n ↦ (hpop n v₀).symm)
    (hdet2.congr fun n ↦ by simp only [zRow_dotProduct, hv₀, Sum.elim_inl, Sum.elim_inr])
  rw [heq] at hconv
  refine tendstoInProbability_congr hconv (.of_forall fun n T ↦ ?_)
  rw [← harm]
  exact armMean_congr fun i hi ↦ by rw [residAdj_eq, hi]

/-- **Lemma 9**, second part: the averages over a group, with divisor `n`, of the squared residuals
times products of regressors are bounded in probability. Taking `j` to be the intercept gives
`n⁻¹ ∑ ê² z`. -/
theorem Conditions.bounded_residual_moments (h : Conditions S p) (g : Bool) (j k : Unit ⊕ κ) :
    IsBoundedInProbabilityAlong S.law (fun n T ↦ (∑ i ∈ armSet T g,
      residAdj T (S.Y n T) (S.z n) i ^ 2 * (zRow (S.z n) i j * zRow (S.z n) i k)) / (n : ℝ))
      atTop := by
  obtain ⟨l, hl⟩ := h.exists_isLimit
  obtain ⟨K, hKz, hKy⟩ := hl.exists_bound_row
  set M : ℝ := ((Fintype.card (Unit ⊕ κ) : ℝ) + 1) ^ 3 * (K + Fintype.card (Unit ⊕ κ) * K) with hM
  have hrow : ∀ n, fpMean (fun i ↦ rowSize (zRow (S.z n)) (S.y g n) i ^ 4) ≤ M := fun n ↦ by
    refine (fpMean_mono fun i ↦ rowSize_pow_four_le (zRow (S.z n)) (S.y g n) i).trans ?_
    rw [fpMean_const_mul, fpMean_add, fpMean_finset_sum]
    have hz : ∑ j, fpMean (fun i ↦ zRow (S.z n) i j ^ 4) ≤ Fintype.card (Unit ⊕ κ) * K := by
      refine (Finset.sum_le_sum fun j _ ↦ hKz n j).trans ?_
      simp
    have := hKy g n
    rw [hM]
    gcongr
  have hb := ((h.tendsto_groupCoef hl g).continuousAt_comp
    (g := fun v : Unit ⊕ κ → ℝ ↦ (1 + ‖v‖) ^ 2 * M) (by fun_prop)).isBoundedInProbabilityAlong
  refine hb.mono (.of_forall fun n ↦ .of_forall fun T ↦ ?_)
  set v := groupCoef T (S.Y n T) (S.z n) g with hv
  have hM0 : 0 ≤ M := (fpMean_nonneg fun i ↦ by positivity).trans (hrow n)
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (1 + ‖v‖) ^ 2 * M), Real.norm_eq_abs, abs_div,
    Nat.abs_cast]
  have hpt : ∀ i ∈ armSet T g, |residAdj T (S.Y n T) (S.z n) i ^ 2 *
      (zRow (S.z n) i j * zRow (S.z n) i k)| ≤
      (1 + ‖v‖) ^ 2 * rowSize (zRow (S.z n)) (S.y g n) i ^ 4 := fun i hi ↦ by
    have hr0 := rowSize_nonneg (zRow (S.z n)) (S.y g n) i
    have h1 := abs_residual_le (zRow (S.z n)) (S.y g n) i v
    have h2 := abs_le_rowSize (zRow (S.z n)) (S.y g n) i j
    have h3 := abs_le_rowSize (zRow (S.z n)) (S.y g n) i k
    rw [residAdj_eq, mem_armSet.1 hi, ← hv, abs_mul, abs_mul, abs_pow]
    calc _ ≤ ((1 + ‖v‖) * rowSize (zRow (S.z n)) (S.y g n) i) ^ 2 *
          (rowSize (zRow (S.z n)) (S.y g n) i * rowSize (zRow (S.z n)) (S.y g n) i) := by gcongr
      _ = _ := by ring
  calc _ ≤ (∑ i, (1 + ‖v‖) ^ 2 * rowSize (zRow (S.z n)) (S.y g n) i ^ 4) / (n : ℝ) := by
        gcongr
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hpt).trans ?_)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun i _ _ ↦ by positivity
    _ = (1 + ‖v‖) ^ 2 * fpMean fun i ↦ rowSize (zRow (S.z n)) (S.y g n) i ^ 4 := by
        rw [← fpMean_const_mul, fpMean_def, Fintype.card_fin]
    _ ≤ _ := by gcongr; exact hrow n

end Residuals

end ExperimentLib.Lin2013
