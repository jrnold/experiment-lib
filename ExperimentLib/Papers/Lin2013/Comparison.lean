module

public import ExperimentLib.Papers.Lin2013.Asymptotics

/-!
# Lin (2013): comparisons of asymptotic variances

Corollaries 1.1 and 1.2 and their remarks: with `S` the limiting covariance matrix of the
covariates, the asymptotic variances of the three estimators differ by quadratic forms in the
limiting slopes.

## Main results

* `Conditions.avar_unadj_sub`, `Conditions.avar_adj_sub`: the two differences.
* `Conditions.avar_lt_unadj`, `Conditions.avar_lt_adj`: when they are positive.
* `Conditions.imbalance_or_covariance`: when the usual adjustment is worse than none.

## References

* [lin2013], [freedman2008a]
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory TauCeti
open ExperimentLib.Statistics.Regression ExperimentLib.Statistics.DesignBased
open scoped Matrix Topology Matrix.Norms.Elementwise

namespace ExperimentLib.Lin2013

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {S : Populations κ} {p : ℝ}

/-- The variable `(z i - z̄) q`. -/
noncomputable def linPart {ι : Type*} [Fintype ι] (z : ι → κ → ℝ) (q : κ → ℝ) : ι → ℝ :=
  fun i ↦ (z i - zbar z) ⬝ᵥ q

omit [DecidableEq κ] in
lemma IsLimit.tendsto_popVar_linPart {l : LimitValues κ} (hl : IsLimit S l) (q : κ → ℝ) :
    Tendsto (fun n ↦ popVar (linPart (S.z n) q)) atTop (𝓝 (q ⬝ᵥ (l.szz *ᵥ q))) := by
  have hlim : Tendsto (fun n ↦ ∑ j, q j * ∑ k, q k * popCov (fun i ↦ S.z n i j)
      fun i ↦ S.z n i k) atTop (𝓝 (∑ j, q j * ∑ k, q k * l.szz j k)) :=
    tendsto_finsetSum _ fun j _ ↦ (tendsto_finsetSum _ fun k _ ↦
      (hl.cov_zz j k).const_mul _).const_mul _
  have hval : ∑ j, q j * ∑ k, q k * l.szz j k = q ⬝ᵥ (l.szz *ᵥ q) := by
    simp only [dotProduct, Matrix.mulVec, mul_comm (q _) (l.szz _ _)]
  rw [hval] at hlim
  refine hlim.congr fun n ↦ ?_
  have h0 : ∀ x : Fin n → ℝ, popCov x (fun _ ↦ 0) = 0 := fun x ↦ by simp [popCov, fpMean_def]
  have h1 : linPart (S.z n) q = resid (fun _ ↦ 0) (S.z n) (-q) := by
    ext i; simp [linPart, resid, fpMean_def]
  rw [popVar, h1, popCov_resid, popCov_sub_dotProduct]
  simp [h0]

omit [DecidableEq κ] in
lemma IsLimit.limVar_linPart {l : LimitValues κ} (hl : IsLimit S l) (q : κ → ℝ) :
    limVar (fun n ↦ linPart (S.z n) q) = q ⬝ᵥ (l.szz *ᵥ q) :=
  (hl.tendsto_popVar_linPart q).limUnder_eq

omit [DecidableEq κ] in
lemma IsLimit.form_comm {l : LimitValues κ} (hl : IsLimit S l) (u v : κ → ℝ) :
    u ⬝ᵥ (l.szz *ᵥ v) = v ⬝ᵥ (l.szz *ᵥ u) := by
  have hs : l.szzᵀ = l.szz := by
    have := hl.posDef.isHermitian
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hs, dotProduct_comm]

/-- The asymptotic variance as a quadratic function of the slopes. -/
lemma IsLimit.avar_eq {l : LimitValues κ} (hl : IsLimit S l) (u v : κ → ℝ) :
    S.avar p u v =
      (1 - p) / p * (l.vyy true true - 2 * (u ⬝ᵥ (l.szz *ᵥ S.Qa)) + u ⬝ᵥ (l.szz *ᵥ u)) +
      p / (1 - p) * (l.vyy false false - 2 * (v ⬝ᵥ (l.szz *ᵥ S.Qb)) + v ⬝ᵥ (l.szz *ᵥ v)) +
      2 * (l.vyy true false - v ⬝ᵥ (l.szz *ᵥ S.Qa) - u ⬝ᵥ (l.szz *ᵥ S.Qb) +
        u ⬝ᵥ (l.szz *ᵥ v)) := by
  have h1 := hl.limCov_eq true true u u
  have h2 := hl.limCov_eq false false v v
  have h3 := hl.limCov_eq true false u v
  rw [hl.szz_mulVec_Qa, hl.szz_mulVec_Qb]
  change (1 - p) / p * limCov (fun n ↦ resid (S.y true n) (S.z n) u)
      (fun n ↦ resid (S.y true n) (S.z n) u) +
    p / (1 - p) * limCov (fun n ↦ resid (S.y false n) (S.z n) v)
      (fun n ↦ resid (S.y false n) (S.z n) v) +
    2 * limCov (fun n ↦ resid (S.y true n) (S.z n) u)
      (fun n ↦ resid (S.y false n) (S.z n) v) = _
  rw [h1, h2, h3]
  ring

/-- **Corollary 1.1**, the difference: the asymptotic variances of `ATÊ_unadj` and `ATÊ_interact`
differ by `lim σ²_E / (p_A (1 - p_A))`, where `E i = (z i - z̄) Q_E`. -/
theorem Conditions.avar_unadj_sub (h : Conditions S p) :
    S.avar p 0 0 - S.avar p S.Qa S.Qb =
      1 / (p * (1 - p)) * limVar fun n ↦ linPart (S.z n) (S.QE p) := by
  obtain ⟨l, hl⟩ := h.exists_isLimit
  have hp := h.share_pos.ne'
  have hp1 : 1 - p ≠ 0 := by linarith [h.share_lt_one]
  rw [hl.avar_eq, hl.avar_eq, hl.limVar_linPart, Populations.QE]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
    dotProduct_smul, smul_dotProduct, zero_dotProduct, smul_eq_mul, hl.form_comm S.Qb S.Qa]
  field_simp
  ring

/-- **Corollary 1.2**, the difference: the asymptotic variances of `ATÊ_adj` and `ATÊ_interact`
differ by `(2 p_A - 1)² lim σ²_D / (p_A (1 - p_A))`, where `D i = (z i - z̄) (Q_a - Q_b)`. -/
theorem Conditions.avar_adj_sub (h : Conditions S p) :
    S.avar p (S.Q p) (S.Q p) - S.avar p S.Qa S.Qb =
      (2 * p - 1) ^ 2 / (p * (1 - p)) * limVar fun n ↦ linPart (S.z n) (S.Qa - S.Qb) := by
  obtain ⟨l, hl⟩ := h.exists_isLimit
  have hp := h.share_pos.ne'
  have hp1 : 1 - p ≠ 0 := by linarith [h.share_lt_one]
  rw [hl.avar_eq, hl.avar_eq, hl.limVar_linPart, Populations.Q]
  simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_add,
    add_dotProduct, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, hl.form_comm S.Qb S.Qa]
  field_simp
  ring

/-- The limiting variance of `(z i - z̄) q` is positive unless `q = 0`. -/
lemma Conditions.limVar_linPart_pos (h : Conditions S p) {q : κ → ℝ} (hq : q ≠ 0) :
    0 < limVar fun n ↦ linPart (S.z n) q := by
  obtain ⟨l, hl⟩ := h.exists_isLimit
  rw [hl.limVar_linPart]
  simpa using hl.posDef.dotProduct_mulVec_pos hq

lemma Conditions.limVar_linPart_zero (h : Conditions S p) :
    limVar (fun n ↦ linPart (S.z n) (0 : κ → ℝ)) = 0 := by
  obtain ⟨l, hl⟩ := h.exists_isLimit
  rw [hl.limVar_linPart, zero_dotProduct]

/-- Interacted adjustment helps asymptotic precision if `Q_E ≠ 0`. -/
theorem Conditions.avar_lt_unadj (h : Conditions S p) (hq : S.QE p ≠ 0) :
    S.avar p S.Qa S.Qb < S.avar p 0 0 := by
  have h1 := h.avar_unadj_sub
  have h2 := h.limVar_linPart_pos hq
  have h3 : 0 < p * (1 - p) := mul_pos h.share_pos (by linarith [h.share_lt_one])
  have : 0 < 1 / (p * (1 - p)) * limVar fun n ↦ linPart (S.z n) (S.QE p) := by positivity
  linarith

/-- Interacted adjustment is neutral if `Q_E = 0`. -/
theorem Conditions.avar_eq_unadj (h : Conditions S p) (hq : S.QE p = 0) :
    S.avar p S.Qa S.Qb = S.avar p 0 0 := by
  have h1 := h.avar_unadj_sub
  rw [hq, h.limVar_linPart_zero, mul_zero] at h1
  linarith

/-- Interacted adjustment never hurts asymptotic precision. -/
theorem Conditions.avar_le_unadj (h : Conditions S p) :
    S.avar p S.Qa S.Qb ≤ S.avar p 0 0 := by
  by_cases hq : S.QE p = 0
  · exact (h.avar_eq_unadj hq).le
  · exact (h.avar_lt_unadj hq).le

/-- `ATÊ_adj` and `ATÊ_interact` have equal asymptotic precision if `p_A = 1/2` or `Q_a = Q_b`. -/
theorem Conditions.avar_eq_adj (h : Conditions S p) (hq : p = 1 / 2 ∨ S.Qa = S.Qb) :
    S.avar p S.Qa S.Qb = S.avar p (S.Q p) (S.Q p) := by
  have h1 := h.avar_adj_sub
  rcases hq with hq | hq
  · have h2 : (2 * p - 1) ^ 2 / (p * (1 - p)) = 0 := by rw [hq]; norm_num
    rw [h2, zero_mul] at h1
    linarith
  · have h2 : S.Qa - S.Qb = 0 := sub_eq_zero.2 hq
    rw [h2, h.limVar_linPart_zero, mul_zero] at h1
    linarith

/-- `ATÊ_interact` is asymptotically more efficient than `ATÊ_adj` in all other cases. -/
theorem Conditions.avar_lt_adj (h : Conditions S p) (hp : p ≠ 1 / 2) (hq : S.Qa ≠ S.Qb) :
    S.avar p S.Qa S.Qb < S.avar p (S.Q p) (S.Q p) := by
  have h1 := h.avar_adj_sub
  have h2 := h.limVar_linPart_pos (sub_ne_zero.2 hq)
  have h3 : 0 < p * (1 - p) := mul_pos h.share_pos (by linarith [h.share_lt_one])
  have h4 : 0 < (2 * p - 1) ^ 2 := by
    have : 2 * p - 1 ≠ 0 := fun h0 ↦ hp (by linarith)
    positivity
  have : 0 < (2 * p - 1) ^ 2 / (p * (1 - p)) *
      limVar fun n ↦ linPart (S.z n) (S.Qa - S.Qb) := by positivity
  linarith

/-- `ATÊ_adj` never has smaller asymptotic variance than `ATÊ_interact`. -/
theorem Conditions.avar_le_adj (h : Conditions S p) :
    S.avar p S.Qa S.Qb ≤ S.avar p (S.Q p) (S.Q p) := by
  by_cases hq : p = 1 / 2 ∨ S.Qa = S.Qb
  · exact (h.avar_eq_adj hq).le
  · push Not at hq
    exact (h.avar_lt_adj hq.1 hq.2).le

section Remarks

omit [Fintype κ] in
/-- The population slope is linear in the outcome. -/
lemma popSlope_add_smul {ι : Type*} [Fintype ι] [Fintype κ] (z : ι → κ → ℝ) (x y : ι → ℝ)
    (s t : ℝ) :
    popSlope z (fun i ↦ s * x i + t * y i) = s • popSlope z x + t • popSlope z y := by
  rw [popSlope, popSlope, popSlope, ← Matrix.mulVec_smul, ← Matrix.mulVec_smul,
    ← Matrix.mulVec_add]
  congr 1
  ext k
  simp only [fpMean_add, fpMean_const_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The slopes in the population regression of `s a + t b` on `z` tend to `s Q_a + t Q_b`. -/
theorem Conditions.tendsto_popSlope_comb (h : Conditions S p) (s t : ℝ) :
    Tendsto (fun n ↦ popSlope (S.z n) fun i ↦ s * S.a n i + t * S.b n i) atTop
      (𝓝 (s • S.Qa + t • S.Qb)) := by
  obtain ⟨l, hl⟩ := h.exists_isLimit
  have ha : Tendsto (fun n ↦ popSlope (S.z n) (S.a n)) atTop (𝓝 S.Qa) := by
    rw [hl.Qa_eq]; exact hl.tendsto_popSlope true
  have hb : Tendsto (fun n ↦ popSlope (S.z n) (S.b n)) atTop (𝓝 S.Qb) := by
    rw [hl.Qb_eq]; exact hl.tendsto_popSlope false
  exact ((ha.const_smul s).add (hb.const_smul t)).congr fun n ↦ (popSlope_add_smul _ _ _ s t).symm

/-- The limit of the covariances of covariate `k` with `s a + t b`. -/
lemma IsLimit.limCov_z_comb {l : LimitValues κ} (hl : IsLimit S l) (k : κ) (s t : ℝ) :
    limCov (fun n i ↦ S.z n i k) (fun n i ↦ s * S.a n i + t * S.b n i) =
      (l.szz *ᵥ (s • S.Qa + t • S.Qb)) k := by
  refine Tendsto.limUnder_eq ?_
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hl.szz_mulVec_Qa,
    hl.szz_mulVec_Qb]
  refine (((hl.cov_zy true k).const_mul s).add ((hl.cov_zy false k).const_mul t)).congr
    fun n ↦ ?_
  simp only [popCov, fpMean_add, fpMean_const_mul, Populations.y, ite_true, Bool.false_eq_true,
    ite_false]
  rw [← fpMean_const_mul, ← fpMean_const_mul, ← fpMean_add]
  congr 1
  ext i
  ring

/-- **Corollary 1.2, remark (v)**: with a single covariate, the usual adjustment has higher
asymptotic variance than no adjustment only if more than three quarters of the subjects are in one
group, or the covariate has a larger covariance, in absolute value, with the treatment effect
`a - b` than with the expected outcome `p_A a + (1 - p_A) b`. -/
theorem Conditions.imbalance_or_covariance [Unique κ] (h : Conditions S p)
    (hlt : S.avar p 0 0 < S.avar p (S.Q p) (S.Q p)) :
    (3 / 4 < p ∨ 3 / 4 < 1 - p) ∨
      |limCov (fun n i ↦ S.z n i default) fun n i ↦ p * S.a n i + (1 - p) * S.b n i| <
        |limCov (fun n i ↦ S.z n i default) fun n i ↦ S.a n i - S.b n i| := by
  obtain ⟨l, hl⟩ := h.exists_isLimit
  have h1 := h.avar_unadj_sub
  have h2 := h.avar_adj_sub
  have hp0 : 0 < p * (1 - p) := mul_pos h.share_pos (by linarith [h.share_lt_one])
  set σ := l.szz default default with hσ
  have hform : ∀ q : κ → ℝ, q ⬝ᵥ (l.szz *ᵥ q) = σ * q default ^ 2 := fun q ↦ by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_unique, hσ]; ring
  have hσ0 : 0 < σ := by
    have := hl.posDef.dotProduct_mulVec_pos (x := fun _ ↦ (1 : ℝ))
      fun h0 ↦ one_ne_zero (congrFun h0 default)
    rw [star_trivial, hform] at this
    simpa using this
  rw [hl.limVar_linPart, hform] at h1 h2
  have hc := hl.limCov_z_comb default p (1 - p)
  have hd := hl.limCov_z_comb default 1 (-1)
  have hd' : (fun (n : ℕ) (i : Fin n) ↦ 1 * S.a n i + -1 * S.b n i) =
      fun n i ↦ S.a n i - S.b n i := by ext n i; ring
  rw [hd'] at hd
  rw [hc, hd]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_unique, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, ← hσ, abs_mul, abs_of_pos hσ0]
  set x := S.Qa default with hx
  set y := S.Qb default with hy
  have hE : S.QE p default = (1 - p) * x + p * y := rfl
  have hD : (S.Qa - S.Qb) default = x - y := rfl
  rw [hE] at h1
  rw [hD] at h2
  have h3 : 0 < (2 * p - 1) ^ 2 / (p * (1 - p)) * (σ * (x - y) ^ 2) -
      1 / (p * (1 - p)) * (σ * ((1 - p) * x + p * y) ^ 2) := by linarith
  have h4 : (2 * p - 1) ^ 2 / (p * (1 - p)) * (σ * (x - y) ^ 2) -
      1 / (p * (1 - p)) * (σ * ((1 - p) * x + p * y) ^ 2) =
      σ / (p * (1 - p)) * ((p * x + (1 - p) * y) *
        (2 * (2 * p - 1) * (x - y) - (p * x + (1 - p) * y))) := by
    field_simp
    ring
  rw [h4] at h3
  have h5 := (mul_pos_iff_of_pos_left (by positivity)).1 h3
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨hp1, hp2⟩, hle⟩ := hcon
  have hle' : |x - y| ≤ |p * x + (1 - p) * y| := by
    have := le_of_mul_le_mul_left hle hσ0
    rwa [show 1 * x + -1 * y = x - y by ring] at this
  have h6 : |2 * (2 * p - 1)| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have h7 : 2 * (2 * p - 1) * (x - y) * (p * x + (1 - p) * y) ≤
      (p * x + (1 - p) * y) ^ 2 := by
    calc _ ≤ |2 * (2 * p - 1) * (x - y) * (p * x + (1 - p) * y)| := le_abs_self _
      _ = |2 * (2 * p - 1)| * |x - y| * |p * x + (1 - p) * y| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * |p * x + (1 - p) * y| * |p * x + (1 - p) * y| := by gcongr
      _ = _ := by rw [one_mul, ← sq, sq_abs]
  linarith

end Remarks

end ExperimentLib.Lin2013
