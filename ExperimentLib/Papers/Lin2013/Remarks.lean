module

public import ExperimentLib.Papers.Lin2013.Tyranny
public import ExperimentLib.Papers.Lin2013.GroupMeans
public import ExperimentLib.Papers.Lin2013.Comparison
public import ExperimentLib.Papers.Lin2013.Examples

/-!
# Lin (2013): consistency and the remarks after Corollaries 1.1 and 1.2

## Main results

* `Conditions.consistent`: the three estimators are consistent.
* `Conditions.cancel`: Corollary 1.1, remark (iii).
* `Conditions.pooled_slope_values`, `pooled_example`: Corollary 1.2, remark (ii).
* `imbalance_not_sufficient`, `signed_covariance_false`: Corollary 1.2, remark (v).
* `Conditions.bounded_residual_moments_total`: the last claim of Lemma 9.

## References

* [lin2013]
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory TauCeti
open ExperimentLib.Statistics.Regression ExperimentLib.Statistics.DesignBased
open scoped Matrix Topology Matrix.Norms.Elementwise

namespace ExperimentLib.Lin2013

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {S : Populations κ} {p : ℝ}

/-- **Section 4.2, claim (1)**: the three estimators are consistent. -/
theorem Conditions.consistent (h : Conditions S p) :
    TendstoInProbability S.law (fun n T ↦ ateUnadj T (S.Y n T) - S.ATE n) atTop 0 ∧
      TendstoInProbability S.law (fun n T ↦ ateAdj T (S.Y n T) (S.z n) - S.ATE n) atTop 0 ∧
      TendstoInProbability S.law (fun n T ↦ ateInteract T (S.Y n T) (S.z n) - S.ATE n) atTop 0 :=
  ⟨tendstoInProbability_of_clt h.clt_unadj.2, tendstoInProbability_of_clt h.clt_adj.2,
    tendstoInProbability_of_clt h.clt_interact.2⟩

/-- **Corollary 1.1, remark (iii)**: if `(1 - p_A) Q_a = -p_A Q_b`, adjustment with `ATÊ_interact`
has no effect on the asymptotic variance, and the limits of the adjustments to the two group means,
whose weights are `1 - p_A` and `p_A` by remark (ii), cancel. -/
theorem Conditions.cancel (h : Conditions S p) (hq : (1 - p) • S.Qa = -(p • S.Qb)) :
    S.avar p S.Qa S.Qb = S.avar p 0 0 ∧
      ∀ d : κ → ℝ, (1 - p) • d ⬝ᵥ S.Qa - -(p • d) ⬝ᵥ S.Qb = 0 := by
  have h0 : S.QE p = 0 := by rw [Populations.QE, hq, neg_add_cancel]
  refine ⟨h.avar_eq_unadj h0, fun d ↦ ?_⟩
  have h1 : d ⬝ᵥ S.QE p = 0 := by rw [h0, dotProduct_zero]
  rw [Populations.QE, dotProduct_add, dotProduct_smul, dotProduct_smul] at h1
  rw [neg_dotProduct, smul_dotProduct, smul_dotProduct, sub_neg_eq_add]
  exact h1

/-- **Corollary 1.2, remark (ii)**: with `Q_a = 10` and `Q_b = 2` the pooled slope converges in
probability to `6` in a balanced design and to `9.2` when group `A` has nine-tenths of the
subjects. -/
theorem Conditions.pooled_slope_values {S : Populations Unit} (h : Conditions S p)
    (ha : S.Qa () = 10) (hb : S.Qb () = 2) :
    (p = 1 / 2 → TendstoInProbability S.law
      (fun n T ↦ slopeAdj T (S.Y n T) (S.z n) ()) atTop 6) ∧
    (p = 9 / 10 → TendstoInProbability S.law
      (fun n T ↦ slopeAdj T (S.Y n T) (S.z n) ()) atTop (92 / 10)) := by
  have h1 : TendstoInProbability S.law (fun n T ↦ slopeAdj T (S.Y n T) (S.z n) ()) atTop
      (S.Q p ()) := tendstoInProbability_pi_iff.1 h.tendsto_slopeAdj ()
  have h2 : S.Q p () = p * 10 + (1 - p) * 2 := by
    simp [Populations.Q, ha, hb]
  rw [h2] at h1
  constructor
  · rintro rfl
    convert h1 using 1; norm_num
  · rintro rfl
    convert h1 using 1; norm_num

omit [Fintype κ] [DecidableEq κ] in
/-- **Corollary 1.2, remark (ii)**: if group `A` is `r` times as large as group `B`, then
`z̄ - z̄_B = -r (z̄ - z̄_A)`. -/
theorem zbar_sub_ratio {ι : Type*} [Fintype ι] {T : ι → Bool} {r : ℝ}
    (hB : (armSet T false).Nonempty)
    (hr : ((armSet T true).card : ℝ) = r * (armSet T false).card) (z : ι → κ → ℝ) :
    zbar z - zbarArm T z false = -r • (zbar z - zbarArm T z true) := by
  have hB' : ((armSet T false).card : ℝ) ≠ 0 := by exact_mod_cast hB.card_pos.ne'
  obtain ⟨i, -⟩ := hB
  ext k
  have h1 := card_mul_fpMean T fun i ↦ z i k
  have h2 := card_mul_fpMean T fun _ ↦ (1 : ℝ)
  have : Nonempty ι := ⟨i⟩
  have hm : ∀ g, ((armSet T g).card : ℝ) * armMean T (fun _ ↦ (1 : ℝ)) g = (armSet T g).card := by
    intro g
    rcases (armSet T g).eq_empty_or_nonempty with h0 | h0
    · simp [h0]
    · have : ((armSet T g).card : ℝ) ≠ 0 := by exact_mod_cast h0.card_pos.ne'
      rw [armMean_def]
      simp [this]
  rw [fpMean_const, hm, hm, mul_one] at h2
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, zbar, zbarArm]
  rw [h2, hr] at h1
  have h3 : (armSet T false).card * ((r + 1) * (fpMean fun i ↦ z i k)) =
      (armSet T false).card * (r * armMean T (fun i ↦ z i k) true +
        armMean T (fun i ↦ z i k) false) := by linarith
  have h4 := mul_left_cancel₀ hB' h3
  linarith

/-- **Corollary 1.2, remark (ii)**: the adjustments added to `ā_A - b̄_B` when `z̄ - z̄_A = 1` and
group `A` is `r` times as large as group `B`, with slopes `10` and `2` and with a pooled slope. -/
theorem pooled_example :
    let adjustment := fun r qa qb : ℝ ↦ 1 * qa - -r * qb
    adjustment 1 10 2 = 12 ∧ adjustment 1 6 6 = 12 ∧
      adjustment 9 10 2 = 28 ∧ adjustment 9 (92 / 10) (92 / 10) = 92 := by
  norm_num

/-- **Corollary 1.2, remark (v)**: the condition is not sufficient. Here nine-tenths of the subjects
are in group `A`, and adjustment lowers the asymptotic variance. -/
theorem imbalance_not_sufficient :
    ∃ (S : Populations Unit) (p : ℝ), Conditions S p ∧ 3 / 4 < p ∧
      S.avar p (S.Q p) (S.Q p) < S.avar p 0 0 := by
  have h := lineS_conditions 1 1 (p := 9 / 10) (by norm_num) (by norm_num)
  refine ⟨_, _, h, by norm_num, ?_⟩
  have ha := lineS_Qa 1 1 (p := 9 / 10) (by norm_num)
  have hb := lineS_Qb 1 1 (p := 9 / 10) (by norm_num)
  rw [← h.avar_eq_adj (.inr (ha.trans hb.symm))]
  refine h.avar_lt_unadj fun h0 ↦ ?_
  have h1 := congrFun h0 ()
  rw [Populations.QE, ha, hb] at h1
  norm_num at h1

/-- **Corollary 1.2, remark (v)**: the covariances have to be compared in absolute value. Here the
design is not imbalanced, the covariance of `z` with `a - b` is below that with the expected
outcome, and the usual adjustment raises the asymptotic variance. -/
theorem signed_covariance_false :
    ∃ (S : Populations Unit) (p : ℝ), Conditions S p ∧ p ≤ 3 / 4 ∧ 1 - p ≤ 3 / 4 ∧
      limCov (fun n i ↦ S.z n i ()) (fun n i ↦ S.a n i - S.b n i) <
        limCov (fun n i ↦ S.z n i ()) (fun n i ↦ p * S.a n i + (1 - p) * S.b n i) ∧
      S.avar p 0 0 < S.avar p (S.Q p) (S.Q p) := by
  have h := lineS_conditions (-5) 5 (p := 2 / 5) (by norm_num) (by norm_num)
  refine ⟨_, _, h, by norm_num, by norm_num, ?_⟩
  have ha := lineS_Qa (-5) 5 (p := 2 / 5) (by norm_num)
  have hb := lineS_Qb (-5) 5 (p := 2 / 5) (by norm_num)
  obtain ⟨l, hl⟩ := h.exists_isLimit
  have hpos : 0 < l.szz () () := hl.posDef.diag_pos
  have hform : ∀ q : Unit → ℝ, q ⬝ᵥ (l.szz *ᵥ q) = q () ^ 2 * l.szz () () := fun q ↦ by
    simp [Matrix.mulVec, dotProduct]; ring
  constructor
  · have h1 := hl.limCov_z_comb () 1 (-1)
    have h2 := hl.limCov_z_comb () (2 / 5) (1 - 2 / 5)
    rw [ha, hb] at h1 h2
    simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at h1
    rw [h1, h2]
    simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Finset.sum_singleton, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    change l.szz () () * _ < l.szz () () * _
    nlinarith
  · have h1 := h.avar_unadj_sub
    have h2 := h.avar_adj_sub
    rw [hl.limVar_linPart, hform, Populations.QE] at h1
    rw [hl.limVar_linPart, hform] at h2
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ha, hb] at h1 h2
    norm_num at h1 h2
    linarith

/-- **Lemma 9**, last claim: `n⁻¹ ∑ ê² z' z` over all subjects is bounded in probability. -/
theorem Conditions.bounded_residual_moments_total (h : Conditions S p) (j k : Unit ⊕ κ) :
    IsBoundedInProbabilityAlong S.law (fun n T ↦ (∑ i,
      residAdj T (S.Y n T) (S.z n) i ^ 2 * (zRow (S.z n) i j * zRow (S.z n) i k)) / (n : ℝ))
      atTop := by
  have h1 := (h.bounded_residual_moments true j k).add (h.bounded_residual_moments false j k)
  refine h1.mono (.of_forall fun n ↦ .of_forall fun T ↦ le_of_eq (congrArg _ ?_))
  rw [sum_eq_sum_armSet T, add_div]

/-- **Condition 4** of the supplement: the population means of the potential outcomes and the
covariates are zero. -/
def Populations.MeanZero (S : Populations κ) : Prop :=
  ∀ n, fpMean (S.a n) = 0 ∧ fpMean (S.b n) = 0 ∧ zbar (S.z n) = 0

omit [Fintype κ] [DecidableEq κ] in
/-- Under Condition 4 the regressors `T`, `1 - T`, `z - z̄` that define `residAdj` are the
regressors `T`, `1 - T`, `z` of Lemma 9. -/
theorem Populations.MeanZero.centeredDesign_eq (hS : S.MeanZero) (n : ℕ) (T : Fin n → Bool) :
    centeredDesign T (S.z n) =
      Matrix.of fun i ↦ Sum.elim ![if T i then 1 else 0, if T i then 0 else 1] (S.z n i) := by
  simp only [centeredDesign, (hS n).2.2, sub_zero]

end ExperimentLib.Lin2013
