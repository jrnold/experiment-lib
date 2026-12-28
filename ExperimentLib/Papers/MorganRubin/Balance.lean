module

public import ExperimentLib.Papers.MorganRubin.Setup
public import ExperimentLib.Probability.TruncatedGaussian
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.ConditionalProbability

/-!
# Morgan and Rubin (2012), Theorem 3.1 and the appendix: the covariance of the difference in means

`X` is the difference in the covariate means, a centered normal vector with covariance matrix `S`
over the initial randomization, and `M` is its Mahalanobis distance. The results are stated first
for any positive semidefinite `S` and any generalized inverse `G` of it (`S G S = S`), such as the
pseudo-inverse, where the number of covariates is replaced by the rank of `S`.

## Main results

* `cov_linear`: given `M ≤ a` the covariances of linear functions of `X` shrink by the factor `v`.
* `cov_coordinates`: **Theorem 3.1**, with `mean_coordinates`; `chiSqRatio_eq_lowerIncompleteGamma`
  gives the two forms of `v_a`.
* `percent_reduction`: the percent reduction in variance of every linear combination.
* `reduction_acceptance`, `reduction_covariates`: it falls with the acceptance probability and with
  the number of covariates.
* `singular_law`, `singular_example`: with a singular covariance matrix the degrees of freedom are
  the rank, not the number of covariates.
* `mean_mahalanobis`, `cov_canonical`, `cov_sq_canonical`: the appendix.

## References

* [morgan2012rerandomization]
-/

@[expose] public section

open Matrix Module MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped RealInnerProductSpace

namespace ExperimentLib.MorganRubin

/-- `v_a` of the paper, for `k` covariates and the threshold `a`. -/
noncomputable abbrev varFactor (k : ℕ) (a : ℝ) : ℝ := chiSqRatio k a

/-- **Theorem 3.1, display (va)**: the two expressions for `v_a`. -/
theorem varFactor_eq {k : ℕ} (hk : 0 < k) (a : ℝ) :
    varFactor k a = 2 / k * (TauCeti.lowerIncompleteGamma (k / 2 + 1) (a / 2) /
        TauCeti.lowerIncompleteGamma (k / 2) (a / 2)) ∧
      varFactor k a = cdf (chiSquaredMeasure (k + 2)) a / cdf (chiSquaredMeasure k) a :=
  ⟨chiSqRatio_eq_lowerIncompleteGamma (by exact_mod_cast hk) a, rfl⟩

section Conditional

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Means given an event. -/
lemma integral_cond' {A : Set Ω} (f : Ω → ℝ) :
    ∫ ω, f ω ∂P[|A] = (∫ ω in A, f ω ∂P) / P.real A := by
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
    ← measureReal_def,
    div_eq_inv_mul]

end Conditional

section Normal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {S G : Matrix κ κ ℝ} {X : Ω → EuclideanSpace ℝ κ}

lemma setIntegral_comp_law (hX : HasLaw X (multivariateGaussian 0 S) P) (a : ℝ)
    {f : EuclideanSpace ℝ κ → ℝ} (hf : Measurable f) :
    ∫ ω in {ω | matrixQuadForm G (X ω) ≤ a}, f (X ω) ∂P =
      ∫ x in {x | matrixQuadForm G x ≤ a}, f x ∂multivariateGaussian 0 S := by
  rw [← hX.map_eq, setIntegral_map (measurableSet_matrixQuadForm_le G a) hf.aestronglyMeasurable
    hX.aemeasurable]
  rfl

lemma prob_accept (hX : HasLaw X (multivariateGaussian 0 S) P) (hS : S.PosSemidef)
    (hG : S * G * S = S) (hr : 0 < S.rank) (a : ℝ) :
    P.real {ω | matrixQuadForm G (X ω) ≤ a} = cdf (chiSquaredMeasure S.rank) a := by
  rw [← measureReal_mahalanobis_le hS hG hr, ← hX.map_eq,
    map_measureReal_apply_of_aemeasurable hX.aemeasurable (measurableSet_matrixQuadForm_le G a)]
  rfl

/-- Linear functions of the difference in means have mean zero given `M ≤ a`. -/
theorem mean_linear (hX : HasLaw X (multivariateGaussian 0 S) P) (hS : S.PosSemidef)
    (hG : S * G * S = S) (a : ℝ) (u : EuclideanSpace ℝ κ) :
    ∫ ω, ⟪u, X ω⟫ ∂P[|{ω | matrixQuadForm G (X ω) ≤ a}] = 0 := by
  rw [integral_cond', setIntegral_comp_law hX a (f := fun x ↦ ⟪u, x⟫) (by fun_prop),
    setIntegral_inner_mahalanobis hS hG, zero_div]

/-- The covariance of two linear functions before rerandomization. -/
lemma cov_linear_initial (hX : HasLaw X (multivariateGaussian 0 S) P) (hS : S.PosSemidef)
    (u v : EuclideanSpace ℝ κ) :
    cov[fun ω ↦ ⟪u, X ω⟫, fun ω ↦ ⟪v, X ω⟫; P] = u ⬝ᵥ S *ᵥ v := by
  rw [← covarianceBilin_multivariateGaussian (μ := 0) hS, covarianceBilin_apply_eq_cov
    IsGaussian.memLp_two_id, ← hX.map_eq,
    covariance_map (by fun_prop) (by fun_prop) hX.aemeasurable]
  rfl

/-- **Theorem 3.1 for linear functions**, with a covariance matrix that may be singular: given
`M ≤ a` all covariances are multiplied by `v`, with the rank of `S` as the degrees of freedom. -/
theorem cov_linear (hX : HasLaw X (multivariateGaussian 0 S) P) (hS : S.PosSemidef)
    (hG : S * G * S = S) (hr : 0 < S.rank) (a : ℝ) (u v : EuclideanSpace ℝ κ) :
    cov[fun ω ↦ ⟪u, X ω⟫, fun ω ↦ ⟪v, X ω⟫; P[|{ω | matrixQuadForm G (X ω) ≤ a}]] =
      varFactor S.rank a * cov[fun ω ↦ ⟪u, X ω⟫, fun ω ↦ ⟪v, X ω⟫; P] := by
  rw [cov_linear_initial hX hS, covariance]
  simp only [mean_linear hX hS hG, sub_zero]
  rw [integral_cond', setIntegral_comp_law hX a (f := fun x ↦ ⟪u, x⟫ * ⟪v, x⟫) (by fun_prop),
    setIntegral_inner_mul_inner_mahalanobis hS hG hr, prob_accept hX hS hG hr, varFactor,
    chiSqRatio]
  ring

omit [DecidableEq κ] in
lemma inner_single [DecidableEq κ] (j : κ) (x : EuclideanSpace ℝ κ) :
    ⟪EuclideanSpace.single j (1 : ℝ), x⟫ = x j := by
  simp [EuclideanSpace.inner_single_left]

lemma isUnit_det (hS : S.PosDef) : IsUnit S.det := hS.det_pos.ne'.isUnit

lemma inv_isGenInverse (hS : S.PosDef) : S * S⁻¹ * S = S := by
  rw [mul_nonsing_inv _ (isUnit_det hS), one_mul]

lemma rank_posDef (hS : S.PosDef) : S.rank = Fintype.card κ :=
  rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 (isUnit_det hS))

/-- **Theorem 3.1**: the means after rerandomization are zero. -/
theorem mean_coordinates (hX : HasLaw X (multivariateGaussian 0 S) P) (hS : S.PosDef) (a : ℝ)
    (i : κ) : ∫ ω, X ω i ∂P[|{ω | mahalanobisForm S (X ω) ≤ a}] = 0 := by
  have h := mean_linear hX hS.posSemidef (inv_isGenInverse hS) a (EuclideanSpace.single i 1)
  simp only [inner_single] at h
  exact h

/-- **Theorem 3.1**: given `M ≤ a` the covariance matrix of the difference in the covariate means is
`v_a` times the covariance matrix before rerandomization. -/
theorem cov_coordinates [Nonempty κ] (hX : HasLaw X (multivariateGaussian 0 S) P) (hS : S.PosDef)
    (a : ℝ) (i j : κ) :
    cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P[|{ω | mahalanobisForm S (X ω) ≤ a}]] =
      varFactor (Fintype.card κ) a * cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P] := by
  have h := cov_linear hX hS.posSemidef (inv_isGenInverse hS)
    (by rw [rank_posDef hS]; exact Fintype.card_pos) a (EuclideanSpace.single i 1)
    (EuclideanSpace.single j 1)
  simp only [inner_single, rank_posDef hS] at h
  exact h

/-- **Section 3**: under the initial randomization `M` has the chi-squared distribution with as many
degrees of freedom as covariates. -/
theorem law_mahalanobis (hX : HasLaw X (multivariateGaussian 0 S) P) (hS : S.PosDef) :
    HasLaw (fun ω ↦ mahalanobisForm S (X ω)) (chiSquaredMeasure (Fintype.card κ)) P :=
  hasLaw_mahalanobisForm_multivariateGaussian_zero hS hX

/-- **Section 3**: with a singular covariance matrix and a generalized inverse, such as the
pseudo-inverse, the degrees of freedom are the rank. -/
theorem singular_law (hX : HasLaw X (multivariateGaussian 0 S) P) (hS : S.PosSemidef)
    (hG : S * G * S = S) :
    HasLaw (fun ω ↦ matrixQuadForm G (X ω)) (chiSquaredMeasure S.rank) P :=
  (HasLaw.mk (measurable_matrixQuadForm G).aemeasurable
    (map_matrixQuadForm_multivariateGaussian hS hG)).fun_comp hX

/-- **Section 3.1**: the percent reduction in variance is `100 (1 - v_a)` for every linear
combination of the covariates whose variance is positive. -/
theorem percent_reduction [Nonempty κ] (hX : HasLaw X (multivariateGaussian 0 S) P)
    (hS : S.PosDef) (a : ℝ) (u : EuclideanSpace ℝ κ) (hu : 0 < Var[fun ω ↦ ⟪u, X ω⟫; P]) :
    100 * (Var[fun ω ↦ ⟪u, X ω⟫; P] -
        Var[fun ω ↦ ⟪u, X ω⟫; P[|{ω | mahalanobisForm S (X ω) ≤ a}]]) /
        Var[fun ω ↦ ⟪u, X ω⟫; P] = 100 * (1 - varFactor (Fintype.card κ) a) := by
  have hm : AEMeasurable (fun ω ↦ ⟪u, X ω⟫) P :=
    (by fun_prop : Measurable fun x : EuclideanSpace ℝ κ ↦ ⟪u, x⟫).comp_aemeasurable hX.aemeasurable
  have h := cov_linear hX hS.posSemidef (inv_isGenInverse hS)
    (by rw [rank_posDef hS]; exact Fintype.card_pos) a u u
  rw [rank_posDef hS, covariance_self hm,
    covariance_self (hm.mono_ac cond_absolutelyContinuous)] at h
  change _ * (_ - Var[fun ω ↦ ⟪u, X ω⟫; P[|{ω | matrixQuadForm S⁻¹ (X ω) ≤ a}]]) / _ = _
  rw [h]
  field_simp

end Normal

section Factor

/-- **Section 3.1**: `v_a` lies strictly between zero and one. -/
theorem varFactor_mem {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 0 < a) :
    varFactor k a ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨chiSqRatio_pos (by exact_mod_cast hk) ha, chiSqRatio_lt_one (by exact_mod_cast hk) ha⟩

/-- The threshold with acceptance probability `p` for `k` covariates. -/
noncomputable def threshold (k : ℕ) (p : ℝ) : ℝ := (chiSquaredMeasure k).quantile p

lemma threshold_pos {k : ℕ} (hk : 0 < k) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) : 0 < threshold k p := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  by_contra! h
  have h1 := cdf_quantile_chiSquared hk' hp
  have h2 : cdf (chiSquaredMeasure k) (threshold k p) = 0 := by
    rw [cdf_chiSquaredMeasure_eq hk']
    exact TauCeti.regularizedGamma_eq_zero_of_nonpos_right _ (by linarith)
  rw [threshold] at h2
  rw [h2] at h1
  exact hp.1.ne h1

/-- **Figure 2**: with the threshold that accepts the share `p` of the randomizations, the
probability of `M ≤ a` is `p`. -/
theorem prob_threshold {Ω κ : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype κ]
    [DecidableEq κ] [Nonempty κ] {S : Matrix κ κ ℝ} {X : Ω → EuclideanSpace ℝ κ}
    (hX : HasLaw X (multivariateGaussian 0 S) P) (hS : S.PosDef) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    P.real {ω | mahalanobisForm S (X ω) ≤ threshold (Fintype.card κ) p} = p := by
  have hr : 0 < S.rank := by rw [rank_posDef hS]; exact Fintype.card_pos
  have h := prob_accept hX hS.posSemidef (inv_isGenInverse hS) hr (threshold (Fintype.card κ) p)
  rw [rank_posDef hS] at h
  exact h.trans (cdf_quantile_chiSquared (by exact_mod_cast Fintype.card_pos) hp)

/-- **Section 3.1**: the lower the acceptance probability, the larger the reduction. -/
theorem reduction_acceptance {k : ℕ} (hk : 0 < k) {p q : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hq : q ∈ Set.Ioo 0 1) (hpq : p < q) :
    100 * (1 - varFactor k (threshold k q)) < 100 * (1 - varFactor k (threshold k p)) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : threshold k p < threshold k q := by
    by_contra! h
    have h2 := monotone_cdf (chiSquaredMeasure k) h
    rw [threshold, threshold, cdf_quantile_chiSquared hk' hp, cdf_quantile_chiSquared hk' hq] at h2
    linarith
  have h3 := chiSqRatio_strictMonoOn hk' (threshold_pos hk hp) (threshold_pos hk hq) h1
  simp only [varFactor]
  linarith

/-- **Section 3.1**: for the same acceptance probability, the fewer the covariates, the larger the
reduction. -/
theorem reduction_covariates {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk : k₁ < k₂) {p : ℝ}
    (hp : p ∈ Set.Ioo 0 1) :
    100 * (1 - varFactor k₂ (threshold k₂ p)) < 100 * (1 - varFactor k₁ (threshold k₁ p)) := by
  have h := chiSqRatio_quantile_lt (by exact_mod_cast hk₁ : (0 : ℝ) < k₁)
    (by exact_mod_cast hk : (k₁ : ℝ) < k₂) hp
  simp only [varFactor, threshold]
  linarith

end Factor

section Singular

/-- The covariance matrix of three copies of one covariate. -/
def copies : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun _ _ ↦ 1

lemma copies_eq : copies = vecMulVec 1 (star 1) := by
  ext i j
  simp [copies, vecMulVec_apply]

lemma copies_posSemidef : copies.PosSemidef := by
  rw [copies_eq]
  exact posSemidef_vecMulVec_self_star _

lemma copies_rank : copies.rank = 1 := by
  refine le_antisymm (copies_eq ▸ rank_vecMulVec_le _ _) ?_
  have h1 : finrank ℝ (covRange copies) ≠ 0 := by
    rw [Submodule.finrank_eq_zero.ne]
    intro h
    have h2 := sqrtCLM_sqrtCLM copies_posSemidef (EuclideanSpace.single 0 1)
    have h3 : sqrtCLM copies (sqrtCLM copies (EuclideanSpace.single 0 1)) = 0 :=
      (Submodule.mem_bot ℝ).1 (h ▸ LinearMap.mem_range_self _ _)
    rw [h3] at h2
    have h4 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) h2
    simp [copies, mulVec, dotProduct] at h4
  rw [finrank_covRange copies_posSemidef] at h1
  omega

/-- The pseudo-inverse of `copies` is `copies / 9`: the four Penrose equations. -/
theorem copies_pinv : copies * ((1 / 9 : ℝ) • copies) * copies = copies ∧
    ((1 / 9 : ℝ) • copies) * copies * ((1 / 9 : ℝ) • copies) = (1 / 9 : ℝ) • copies ∧
    (copies * ((1 / 9 : ℝ) • copies)).IsHermitian ∧
    (((1 / 9 : ℝ) • copies) * copies).IsHermitian := by
  have h : copies * copies = (3 : ℝ) • copies := by
    ext i j
    rw [Matrix.mul_apply]
    simp [copies]
  have hH : copies.IsHermitian := copies_posSemidef.1
  have h1 : copies * ((1 / 9 : ℝ) • copies) = (1 / 3 : ℝ) • copies := by
    rw [Matrix.mul_smul, h, smul_smul]
    norm_num
  have h2 : ((1 / 9 : ℝ) • copies) * copies = (1 / 3 : ℝ) • copies := by
    rw [Matrix.smul_mul, h, smul_smul]
    norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1, Matrix.smul_mul, h, smul_smul]
    norm_num
  · rw [h2, Matrix.smul_mul, h1, smul_smul]
    norm_num
  · rw [h1]
    exact hH.smul (IsSelfAdjoint.all _)
  · rw [h2]
    exact hH.smul (IsSelfAdjoint.all _)

/-- **Section 3, singular covariance matrix**: with three copies of one covariate and the
pseudo-inverse, the variance shrinks by `v_a` for one covariate, which differs from `v_a` for three
at every threshold. -/
theorem singular_example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin 3)} (hX : HasLaw X (multivariateGaussian 0 copies) P) {a : ℝ}
    (ha : 0 < a) (i j : Fin 3) :
    cov[fun ω ↦ X ω i, fun ω ↦ X ω j;
        P[|{ω | matrixQuadForm ((1 / 9 : ℝ) • copies) (X ω) ≤ a}]] =
      varFactor 1 a * cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P] ∧
    cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P] = 1 ∧ varFactor 3 a < varFactor 1 a := by
  have h := cov_linear hX copies_posSemidef copies_pinv.1 (by rw [copies_rank]; norm_num) a
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  have h2 := cov_linear_initial hX copies_posSemidef (EuclideanSpace.single i 1)
    (EuclideanSpace.single j 1)
  simp only [inner_single, copies_rank] at h h2
  refine ⟨h, h2.trans ?_, ?_⟩
  · simp [copies, mulVec, dotProduct]
  · have h3 := cdf_mul_cdf_lt_sq (k := 1) one_pos ha
    have h4 := cdf_chiSquared_pos (k := 1) one_pos ha
    have h5 := cdf_chiSquared_pos (k := 3) (by norm_num) ha
    rw [show (1 : ℝ) + 4 = 5 by norm_num, show (1 : ℝ) + 2 = 3 by norm_num] at h3
    have h6 : chiSqRatio 3 a < chiSqRatio 1 a := by
      rw [chiSqRatio, chiSqRatio, show (3 : ℝ) + 2 = 5 by norm_num,
        show (1 : ℝ) + 2 = 3 by norm_num, div_lt_div_iff₀ h5 h4]
      linarith
    simpa only [varFactor, Nat.cast_ofNat, Nat.cast_one] using h6

end Singular

section Appendix

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {κ : Type*} [Fintype κ] [DecidableEq κ]
  [Nonempty κ]

/-- **Appendix**: `E(M | M ≤ a) = k v_a = 2 γ(k/2 + 1, a/2) / γ(k/2, a/2)`. -/
theorem mean_mahalanobis {S : Matrix κ κ ℝ} {X : Ω → EuclideanSpace ℝ κ}
    (hX : HasLaw X (multivariateGaussian 0 S) P) (hS : S.PosDef) (a : ℝ) :
    ∫ ω, mahalanobisForm S (X ω) ∂P[|{ω | mahalanobisForm S (X ω) ≤ a}] =
        Fintype.card κ * varFactor (Fintype.card κ) a ∧
      ∫ ω, mahalanobisForm S (X ω) ∂P[|{ω | mahalanobisForm S (X ω) ≤ a}] =
        2 * (TauCeti.lowerIncompleteGamma (Fintype.card κ / 2 + 1) (a / 2) /
          TauCeti.lowerIncompleteGamma (Fintype.card κ / 2) (a / 2)) := by
  have hk : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have hM := law_mahalanobis hX hS
  have h1 : ∫ ω, mahalanobisForm S (X ω) ∂P[|{ω | mahalanobisForm S (X ω) ≤ a}] =
      Fintype.card κ * varFactor (Fintype.card κ) a := by
    rw [integral_cond', varFactor, ← setIntegral_Iic_id_div_cdf hk, cdf_chiSquared_eq_real hk,
      ← hM.map_eq, setIntegral_map measurableSet_Iic (by fun_prop) hM.aemeasurable,
      map_measureReal_apply_of_aemeasurable hM.aemeasurable measurableSet_Iic]
    rfl
  refine ⟨h1, h1.trans ?_⟩
  rw [varFactor, chiSqRatio_eq_lowerIncompleteGamma hk]
  field_simp

/-- **Appendix**: the covariance matrix of the canonical vector `Z` after rerandomization is
`v_a I`. -/
theorem cov_canonical {Z : Ω → EuclideanSpace ℝ κ}
    (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ κ)) P) (a : ℝ) (i j : κ) :
    cov[fun ω ↦ Z ω i, fun ω ↦ Z ω j; P[|{ω | ‖Z ω‖ ^ 2 ≤ a}]] =
      varFactor (Fintype.card κ) a * (1 : Matrix κ κ ℝ) i j := by
  rw [← multivariateGaussian_zero_one] at hZ
  have h := cov_coordinates hZ PosDef.one a i j
  have h1 := cov_linear_initial hZ PosSemidef.one (EuclideanSpace.single i 1)
    (EuclideanSpace.single j 1)
  simp only [inner_single] at h1
  have h2 : ∀ x : EuclideanSpace ℝ κ, mahalanobisForm (1 : Matrix κ κ ℝ) x = ‖x‖ ^ 2 := fun x ↦ by
    rw [mahalanobisForm_def, inv_one, ← real_inner_self_eq_norm_sq]
    simp
  simp only [h2] at h
  rw [h, h1]
  simp [Matrix.one_apply]

/-- **Appendix**: after rerandomization the squares of two coordinates of `Z` are negatively
correlated, so the coordinates are no longer independent. -/
theorem cov_sq_canonical {Z : Ω → EuclideanSpace ℝ κ}
    (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ κ)) P) {a : ℝ} (ha : 0 < a) {i j : κ}
    (hij : i ≠ j) :
    cov[fun ω ↦ Z ω i ^ 2, fun ω ↦ Z ω j ^ 2; P[|{ω | ‖Z ω‖ ^ 2 ≤ a}]] < 0 := by
  have hk : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have hF := cdf_chiSquared_pos hk ha
  have hd : finrank ℝ (EuclideanSpace ℝ κ) = Fintype.card κ := finrank_euclideanSpace
  have hball : MeasurableSet {x : EuclideanSpace ℝ κ | ‖x‖ ^ 2 ≤ a} :=
    measurableSet_le (by fun_prop) measurable_const
  have hset : ∀ f : EuclideanSpace ℝ κ → ℝ, Measurable f →
      ∫ ω in {ω | ‖Z ω‖ ^ 2 ≤ a}, f (Z ω) ∂P =
        ∫ x in {x | ‖x‖ ^ 2 ≤ a}, f x ∂stdGaussian (EuclideanSpace ℝ κ) := fun f hf ↦ by
    rw [← hZ.map_eq, setIntegral_map hball hf.aestronglyMeasurable hZ.aemeasurable]
    rfl
  have hP : P.real {ω | ‖Z ω‖ ^ 2 ≤ a} = cdf (chiSquaredMeasure (Fintype.card κ)) a := by
    rw [cdf_chiSquared_eq_real hk, ← hd, ← stdGaussian_map_norm_sq, map_measureReal_apply
      (by fun_prop) measurableSet_Iic, ← hZ.map_eq,
      map_measureReal_apply_of_aemeasurable hZ.aemeasurable (measurableSet_Iic.preimage
        (by fun_prop))]
    rfl
  have hn : ∀ l : κ, ‖EuclideanSpace.single l (1 : ℝ)‖ = 1 := fun l ↦ by simp
  have h2 : ∀ l, ∫ ω, Z ω l ^ 2 ∂P[|{ω | ‖Z ω‖ ^ 2 ≤ a}] =
      cdf (chiSquaredMeasure (Fintype.card κ + 2)) a /
        cdf (chiSquaredMeasure (Fintype.card κ)) a := fun l ↦ by
    have h := setIntegral_ball_inner_mul_inner (EuclideanSpace ℝ κ) a
      (EuclideanSpace.single l 1) (EuclideanSpace.single l 1)
    rw [real_inner_self_eq_norm_sq, hn, hd] at h
    simp only [inner_single, ← sq] at h
    rw [integral_cond', hset (fun x ↦ x l ^ 2) (by fun_prop), h, hP]
    ring
  have h4 : ∫ ω, Z ω i ^ 2 * Z ω j ^ 2 ∂P[|{ω | ‖Z ω‖ ^ 2 ≤ a}] =
      cdf (chiSquaredMeasure (Fintype.card κ + 4)) a /
        cdf (chiSquaredMeasure (Fintype.card κ)) a := by
    have h := setIntegral_ball_sq_mul_sq (EuclideanSpace ℝ κ) a (hn i) (hn j)
      (by rw [inner_single]; simp [hij])
    rw [hd] at h
    simp only [inner_single] at h
    rw [integral_cond', hset (fun x ↦ x i ^ 2 * x j ^ 2) (by fun_prop), h, hP]
  have hP0 : P {ω | ‖Z ω‖ ^ 2 ≤ a} ≠ 0 := fun h0 ↦ by
    rw [measureReal_def, h0, ENNReal.toReal_zero] at hP
    exact hF.ne hP
  have := hZ.isProbabilityMeasure
  have hprob := cond_isProbabilityMeasure hP0
  have hmem : ∀ l, MemLp (fun ω ↦ Z ω l ^ 2) 2 P[|{ω | ‖Z ω‖ ^ 2 ≤ a}] := fun l ↦ by
    have hm : AEMeasurable (fun ω ↦ Z ω l ^ 2) P :=
      (by fun_prop : Measurable fun x : EuclideanSpace ℝ κ ↦ x l ^ 2).comp_aemeasurable
        hZ.aemeasurable
    refine MemLp.of_bound (hm.mono_ac cond_absolutelyContinuous).aestronglyMeasurable a ?_
    have hA : NullMeasurableSet {ω | ‖Z ω‖ ^ 2 ≤ a} P :=
      hZ.aemeasurable.nullMeasurableSet_preimage hball
    filter_upwards [ae_cond_mem₀ hA] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    refine le_trans ?_ hω
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (f := fun l ↦ Z ω l ^ 2) (fun l _ ↦ sq_nonneg _) (Finset.mem_univ l)
  rw [covariance_eq_sub (hmem i) (hmem j)]
  simp only [Pi.mul_apply]
  rw [h4, h2, h2, sub_neg, div_mul_div_comm, div_lt_div_iff₀ hF (by positivity)]
  have h5 := mul_lt_mul_of_pos_right (cdf_mul_cdf_lt_sq hk ha) hF
  linarith

end Appendix

end ExperimentLib.MorganRubin
