module

public import ExperimentLib.Papers.Lin2013.Remarks
public import ExperimentLib.Papers.Lin2013.Sandwich
public import ExperimentLib.Papers.Lin2013.Joint
public import ExperimentLib.Papers.Lin2013.SampleSlope
public import ExperimentLib.Papers.Lin2013.MultiArm

/-!
# Lin (2013): the asymptotic results applied to one sequence of populations

The covariate alternates between `1` and `-1`, `a = 10 z`, `b = 2 z`, and `⌊9 n / 10⌋` subjects are
in group `A`, so that `Q_a = 10`, `Q_b = 2`, and `Q = 9.2` as in the second case of Corollary 1.2,
remark (ii).

## References

* [lin2013]
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory TauCeti
open ExperimentLib.Statistics.Regression ExperimentLib.Statistics.DesignBased
open scoped Matrix Topology Matrix.Norms.Elementwise

namespace ExperimentLib.Lin2013.Witness

/-- The example. -/
noncomputable def ex : Populations Unit := lineS 10 2 (9 / 10) (by norm_num)

theorem ex_conditions : Conditions ex (9 / 10) := lineS_conditions 10 2 (by norm_num) (by norm_num)

/-- Conditions 1-3 in the example: a bound on the fourth moments of `a`, the limits of `n⁻¹ Z'Z` and
of the mean of `a`, and the limiting share. -/
theorem conditions :
    (∃ L, ∀ n, fpMean (fun i ↦ ex.a n i ^ 4) < L) ∧
      (∃ H : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ, IsUnit H.det ∧
        Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • gramMatrix (zMatrix (ex.z n))) atTop (𝓝 H)) ∧
      (∃ l, Tendsto (fun n ↦ fpMean (ex.a n)) atTop (𝓝 l)) ∧
      Tendsto (fun n ↦ (ex.nA n : ℝ) / n) atTop (𝓝 (9 / 10)) :=
  ⟨ex_conditions.fourth.imp fun _ h n ↦ (h n).1, ex_conditions.gram, ex_conditions.moments.1,
    ex_conditions.share⟩

theorem ex_Qa : ex.Qa = fun _ ↦ 10 := lineS_Qa 10 2 _

theorem ex_Qb : ex.Qb = fun _ ↦ 2 := lineS_Qb 10 2 _

theorem ex_Q : ex.Q (9 / 10) = fun _ ↦ 92 / 10 := by
  ext
  simp only [Populations.Q, ex_Qa, ex_Qb, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  norm_num

/-- The slope estimators converge to `9.2`, `10`, and `2`. -/
theorem slopes :
    TendstoInProbability ex.law (fun n T ↦ slopeAdj T (ex.Y n T) (ex.z n)) atTop
        (fun _ ↦ 92 / 10) ∧
      TendstoInProbability ex.law (fun n T ↦ slopeArm T (ex.Y n T) (ex.z n) true) atTop
        (fun _ ↦ 10) ∧
      TendstoInProbability ex.law (fun n T ↦ slopeArm T (ex.Y n T) (ex.z n) false) atTop
        (fun _ ↦ 2) := by
  have h1 := ex_conditions.tendsto_slopeAdj
  have h2 := ex_conditions.tendsto_slopeArm true
  have h3 := ex_conditions.tendsto_slopeArm false
  rw [ex_Q] at h1
  simp only [ite_true, Bool.false_eq_true, ite_false, ex_Qa, ex_Qb] at h2 h3
  exact ⟨h1, h2, h3⟩

/-- Theorem 1 and the limits for the other two estimators, with the strict ordering of the first
and last of the three asymptotic variances and of the first and second. -/
theorem limits :
    TendstoInDistribution (fun (n : ℕ) T ↦ √(n : ℝ) *
        (ateInteract T (ex.Y n T) (ex.z n) - ex.ATE n)) atTop (id : ℝ → ℝ) ex.law
        (gaussianReal 0 (ex.avar (9 / 10) ex.Qa ex.Qb).toNNReal) ∧
      0 ≤ ex.avar (9 / 10) ex.Qa ex.Qb ∧
      ex.avar (9 / 10) ex.Qa ex.Qb < ex.avar (9 / 10) 0 0 ∧
      ex.avar (9 / 10) ex.Qa ex.Qb <
        ex.avar (9 / 10) (ex.Q (9 / 10)) (ex.Q (9 / 10)) := by
  refine ⟨ex_conditions.clt_interact.2, ex_conditions.clt_interact.1,
    ex_conditions.avar_lt_unadj fun h ↦ ?_, ex_conditions.avar_lt_adj (by norm_num) fun h ↦ ?_⟩
  · have := congrFun h ()
    simp only [Populations.QE, ex_Qa, ex_Qb, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at this
    norm_num at this
  · have := congrFun h ()
    rw [ex_Qa, ex_Qb] at this
    norm_num at this

/-- Consistency of the three estimators. -/
theorem consistent :
    TendstoInProbability ex.law (fun n T ↦ ateUnadj T (ex.Y n T) - ex.ATE n) atTop 0 ∧
      TendstoInProbability ex.law (fun n T ↦ ateAdj T (ex.Y n T) (ex.z n) - ex.ATE n) atTop 0 ∧
      TendstoInProbability ex.law (fun n T ↦ ateInteract T (ex.Y n T) (ex.z n) - ex.ATE n)
        atTop 0 :=
  ex_conditions.consistent

/-- Remarks (i) after the two corollaries: the slope of `0.1 a + 0.9 b` tends to `2.8`, that of
`a - b` to `8`. -/
theorem combinations :
    Tendsto (fun n ↦ popSlope (ex.z n) fun i ↦ (1 / 10) * ex.a n i + (9 / 10) * ex.b n i) atTop
        (𝓝 fun _ ↦ 28 / 10) ∧
      Tendsto (fun n ↦ popSlope (ex.z n) fun i ↦ 1 * ex.a n i + (-1) * ex.b n i) atTop
        (𝓝 fun _ ↦ 8) := by
  constructor
  · convert ex_conditions.tendsto_popSlope_comb (1 / 10) (9 / 10) using 2
    ext
    simp only [ex_Qa, ex_Qb, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    norm_num
  · convert ex_conditions.tendsto_popSlope_comb 1 (-1) using 2
    ext
    simp only [ex_Qa, ex_Qb, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    norm_num

/-- Corollary 1.1, remark (iii), for `a = z`, `b = -z`, and a balanced design. -/
theorem cancel :
    ∃ (S : Populations Unit) (p : ℝ), Conditions S p ∧ S.Qa ≠ 0 ∧
      S.avar p S.Qa S.Qb = S.avar p 0 0 := by
  have h := lineS_conditions 1 (-1) (p := 1 / 2) (by norm_num) (by norm_num)
  have ha := lineS_Qa 1 (-1) (p := 1 / 2) (by norm_num)
  have hb := lineS_Qb 1 (-1) (p := 1 / 2) (by norm_num)
  refine ⟨_, _, h, fun h0 ↦ ?_, (h.cancel ?_).1⟩
  · rw [ha] at h0
    have := congrFun h0 ()
    norm_num at this
  · rw [ha, hb]
    ext
    simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    norm_num

/-- Corollary 1.1, remark (iv), with shares `1 / 3` and `1 / 3`. -/
theorem multi :
    ex.avarMulti (1 / 3) (1 / 3) ex.Qa ex.Qb < ex.avarMulti (1 / 3) (1 / 3) 0 0 := by
  refine ex_conditions.avarMulti_lt (by norm_num) (by norm_num) (by norm_num) (.inl fun h ↦ ?_)
  rw [ex_Qa] at h
  have := congrFun h ()
  norm_num at this

/-- Corollary 1.2, remark (ii): the pooled slope tends to `9.2`. -/
theorem pooled :
    TendstoInProbability ex.law (fun n T ↦ slopeAdj T (ex.Y n T) (ex.z n) ()) atTop (92 / 10) :=
  (ex_conditions.pooled_slope_values (by rw [ex_Qa]) (by rw [ex_Qb])).2 rfl

/-- Corollary 1.2, remark (iii). -/
theorem tyranny :
    TendstoInProbability ex.law (fun (n : ℕ) T ↦ √(n : ℝ) *
      (ateTyranny ((ex.nA n : ℝ) / n) T (ex.Y n T) (ex.z n) -
        ateInteract T (ex.Y n T) (ex.z n))) atTop 0 :=
  ex_conditions.tendsto_tyranny_sub_interact

/-- Corollary 1.2, remark (v), on populations for which adjustment raises the variance. -/
theorem harmful :
    ∃ (S : Populations Unit) (p : ℝ), Conditions S p ∧
      S.avar p 0 0 < S.avar p (S.Q p) (S.Q p) ∧
      ((3 / 4 < p ∨ 3 / 4 < 1 - p) ∨
        |limCov (fun n i ↦ S.z n i default) fun n i ↦ p * S.a n i + (1 - p) * S.b n i| <
          |limCov (fun n i ↦ S.z n i default) fun n i ↦ S.a n i - S.b n i|) := by
  obtain ⟨S, p, h, -, -, -, hlt⟩ := signed_covariance_false
  exact ⟨S, p, h, hlt, h.imbalance_or_covariance hlt⟩

/-- Theorem 2: the limit of the sandwich estimator, and that it is at least the asymptotic
variance. -/
theorem sandwich :
    TendstoInProbability ex.law (fun (n : ℕ) T ↦ (n : ℝ) * vInteract T (ex.Y n T) (ex.z n)) atTop
        (1 / (9 / 10) * limVar (fun n ↦ resid (ex.a n) (ex.z n) ex.Qa) +
          1 / (1 - 9 / 10) * limVar fun n ↦ resid (ex.b n) (ex.z n) ex.Qb) ∧
      ex.avar (9 / 10) ex.Qa ex.Qb ≤
        1 / (9 / 10) * limVar (fun n ↦ resid (ex.a n) (ex.z n) ex.Qa) +
          1 / (1 - 9 / 10) * limVar fun n ↦ resid (ex.b n) (ex.z n) ex.Qb :=
  ⟨ex_conditions.tendsto_vInteract, ex_conditions.avar_le_sandwich.2⟩

/-- Section 4.1: the slope error is `O_p(1 / √n)`. -/
theorem slope_error :
    IsBoundedInProbabilityAlong ex.law (fun (n : ℕ) T ↦ √(n : ℝ) *
      (sampleSlope T (ex.a n) (fun i ↦ ex.z n i ()) -
        plsSlope (ex.a n) fun i ↦ ex.z n i ())) atTop :=
  ex_conditions.bounded_slope_error

/-- Lemma 6. -/
theorem joint :
    TendstoInDistribution
      (fun (n : ℕ) T ↦ √(n : ℝ) • (betaAdj T (ex.Y n T) (ex.z n) - ex.beta n)) atTop
      (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) ex.law
      (multivariateGaussian 0 (ex.jointCov (9 / 10))) :=
  ex_conditions.clt_betaAdj.2

/-- Lemmas 1, 7, and 9 for group `A`. -/
theorem groupMeans :
    TendstoInProbability ex.law (fun n T ↦ armMean T (fun i ↦ ex.y true n i * ex.y true n i) true)
        atTop (limUnder atTop fun n ↦ fpMean fun i ↦ ex.y true n i * ex.y true n i) ∧
      TendstoInProbability ex.law
        (fun n T ↦ armMean T (fun i ↦ (ex.y true n i + ex.z n i ⬝ᵥ fun _ ↦ 1) ^ 2) true)
        atTop (limUnder atTop fun n ↦ fpMean fun i ↦ (ex.y true n i + ex.z n i ⬝ᵥ fun _ ↦ 1) ^ 2) ∧
      TendstoInProbability ex.law
        (fun n T ↦ armMean T (fun i ↦ residAdj T (ex.Y n T) (ex.z n) i ^ 2) true) atTop
        (limVar fun n ↦ resid (ex.y true n) (ex.z n) (ex.Q (9 / 10))) :=
  ⟨(ex_conditions.groupMeans true).1 true true, ex_conditions.tendsto_armMean_sq true _,
    ex_conditions.tendsto_armMean_residual true⟩

end ExperimentLib.Lin2013.Witness
