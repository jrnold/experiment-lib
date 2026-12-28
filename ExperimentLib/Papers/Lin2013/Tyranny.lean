module

public import ExperimentLib.Papers.Lin2013.Asymptotics

/-!
# Lin (2013): the "tyranny of the minority" estimator

Corollary 1.2, remark (iii): weighted least squares of `Y` on `T` and `z`, with weights that favor
the smaller group, is asymptotically equivalent to the interacted estimator.

## Main definitions

* `tyrannyWeight`, `ateTyranny`.

## Main results

* `ateTyranny_minimizes`: the estimator is a weighted least squares coefficient.
* `Conditions.tendsto_tyranny_sub_interact`: the asymptotic equivalence.
* `ateTyranny_half`: equality with the usual adjustment in a balanced design.
* `zbar_sub_zbarArm`: the group means of the covariates mirror each other (Corollary 1.1,
  remark (ii)).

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

/-- The weight of an observation: `(1 - p̃) / p̃` in group `A` and `p̃ / (1 - p̃)` in group `B`. -/
noncomputable def tyrannyWeight (pt : ℝ) (g : Bool) : ℝ :=
  if g then (1 - pt) / pt else pt / (1 - pt)

lemma tyrannyWeight_nonneg {pt : ℝ} (h0 : 0 ≤ pt) (h1 : pt ≤ 1) (g : Bool) :
    0 ≤ tyrannyWeight pt g := by
  have : 0 ≤ 1 - pt := by linarith
  cases g <;> simp only [tyrannyWeight, ite_true, Bool.false_eq_true, ite_false] <;> positivity

/-- The coefficients in the weighted least squares regression of `Y` on `T` and `z`. -/
noncomputable def tyrannyCoef (pt : ℝ) (T : ι → Bool) (Y : ι → ℝ) (z : ι → κ → ℝ) :
    Fin 2 ⊕ κ → ℝ :=
  scaledCoef (fun g ↦ √(tyrannyWeight pt g)) T Y z

open Classical in
/-- The tyranny estimator: the coefficient on `T` in the weighted regression, or the difference in
means if it cannot be computed. -/
noncomputable def ateTyranny (pt : ℝ) (T : ι → Bool) (Y : ι → ℝ) (z : ι → κ → ℝ) : ℝ :=
  if IsUnit (gramMatrix (scaledDesign (fun g ↦ √(tyrannyWeight pt g)) T z)).det then
    tyrannyCoef pt T Y z (Sum.inl 1) else ateUnadj T Y

/-- `tyrannyCoef` minimizes the weighted sum of squared residuals. -/
theorem tyrannyCoef_minimizes {pt : ℝ} (h0 : 0 ≤ pt) (h1 : pt ≤ 1) {T : ι → Bool}
    {z : ι → κ → ℝ}
    (hX : IsUnit (gramMatrix (scaledDesign (fun g ↦ √(tyrannyWeight pt g)) T z)).det)
    (Y : ι → ℝ) (v : Fin 2 ⊕ κ → ℝ) :
    ∑ i, tyrannyWeight pt (T i) * (Y i - adjDesign T z i ⬝ᵥ tyrannyCoef pt T Y z) ^ 2 ≤
      ∑ i, tyrannyWeight pt (T i) * (Y i - adjDesign T z i ⬝ᵥ v) ^ 2 := by
  have key : ∀ v : Fin 2 ⊕ κ → ℝ,
      olsObjective (scaledDesign (fun g ↦ √(tyrannyWeight pt g)) T z)
        (scaledOutcome (fun g ↦ √(tyrannyWeight pt g)) T Y) v =
      ∑ i, tyrannyWeight pt (T i) * (Y i - adjDesign T z i ⬝ᵥ v) ^ 2 := fun v ↦ by
    rw [olsObjective_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h2 : (scaledDesign (fun g ↦ √(tyrannyWeight pt g)) T z *ᵥ v) i =
        √(tyrannyWeight pt (T i)) * (adjDesign T z i ⬝ᵥ v) := by
      simp only [Matrix.mulVec, dotProduct, scaledDesign, Matrix.of_apply, Finset.mul_sum,
        mul_assoc]
    rw [h2, scaledOutcome, ← mul_sub, mul_pow, Real.sq_sqrt (tyrannyWeight_nonneg h0 h1 _)]
  rw [← key, ← key]
  exact olsObjective_multipleOlsEstimate_le hX _ _

/-- In a balanced design the tyranny estimator is the usual adjusted estimator. -/
theorem ateTyranny_half (T : ι → Bool) (Y : ι → ℝ) (z : ι → κ → ℝ) :
    ateTyranny (1 / 2) T Y z = ateAdj T Y z := by
  have h1 : (fun g ↦ √(tyrannyWeight (1 / 2) g)) = fun _ ↦ 1 := by
    ext g; cases g <;> norm_num [tyrannyWeight]
  rw [ateTyranny, ateAdj, tyrannyCoef, h1, scaledDesign_one, scaledCoef_one]

omit [Fintype κ] [DecidableEq κ] in
lemma sum_eq_sum_armSet (T : ι → Bool) (q : ι → ℝ) :
    ∑ i, q i = ∑ i ∈ armSet T true, q i + ∑ i ∈ armSet T false, q i := by
  rw [sum_armSet_eq_ite, sum_armSet_eq_ite, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by cases T i <;> simp

omit [Fintype κ] [DecidableEq κ] in
/-- The population mean is the weighted average of the group means. -/
lemma card_mul_fpMean (T : ι → Bool) (q : ι → ℝ) :
    (Fintype.card ι : ℝ) * fpMean q =
      (armSet T true).card * armMean T q true + (armSet T false).card * armMean T q false := by
  have h : ∀ g, ((armSet T g).card : ℝ) * armMean T q g = ∑ i ∈ armSet T g, q i := fun g ↦ by
    rw [armMean_def]
    rcases (armSet T g).eq_empty_or_nonempty with h0 | h0
    · simp [h0]
    · exact mul_div_cancel₀ _ (by exact_mod_cast h0.card_pos.ne')
  rw [h, h, ← sum_eq_sum_armSet, fpMean_def]
  rcases isEmpty_or_nonempty ι with h0 | h0
  · simp
  · exact mul_div_cancel₀ _ (by positivity)

omit [Fintype κ] [DecidableEq κ] in
/-- **Corollary 1.1, remark (ii)**: the covariate mean of each group differs from the population
mean in proportion to the size of the other group. -/
theorem zbar_sub_zbarArm [Nonempty ι] {T : ι → Bool} {nA : ℕ} (hT : (armSet T true).card = nA)
    (z : ι → κ → ℝ) :
    zbar z - zbarArm T z true = (((Fintype.card ι : ℝ) - nA) / Fintype.card ι) •
        (zbarArm T z false - zbarArm T z true) ∧
      zbar z - zbarArm T z false = -((nA : ℝ) / Fintype.card ι) •
        (zbarArm T z false - zbarArm T z true) := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  have hcard : ((armSet T false).card : ℝ) = (Fintype.card ι : ℝ) - nA := by
    have := sum_eq_sum_armSet T fun _ ↦ (1 : ℝ)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, hT] at this
    linarith
  have h : ∀ k, (Fintype.card ι : ℝ) * zbar z k =
      nA * zbarArm T z true k + ((Fintype.card ι : ℝ) - nA) * zbarArm T z false k := fun k ↦ by
    rw [← hcard, ← hT]
    exact card_mul_fpMean T fun i ↦ z i k
  constructor <;>
  · ext k
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have := h k
    field_simp
    linarith

end Finite

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {S : Populations κ} {p : ℝ}

omit [Fintype κ] [DecidableEq κ] in
/-- Convergence in probability to zero is not affected by events of vanishing probability. -/
lemma tendstoInProbability_zero_congr_off {X Y : ∀ n, (Fin n → Bool) → ℝ}
    (hX : TendstoInProbability S.law X atTop 0)
    (h : Tendsto (fun n ↦ S.law n {T | Y n T ≠ X n T}) atTop (𝓝 0)) :
    TendstoInProbability S.law Y atTop 0 := by
  refine tendstoInProbability_iff_dist.2 fun ε hε ↦ ?_
  have h2 := h.add (tendstoInProbability_iff_dist.1 hX ε hε)
  rw [add_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ ↦ bot_le)
    fun n ↦ (measure_mono fun T hT ↦ ?_).trans (measure_union_le _ _)
  by_cases heq : Y n T = X n T
  · right; simpa only [Set.mem_ofPred_eq, heq] using hT
  · left; exact heq

lemma Conditions.tendsto_tyrannyScale (h : Conditions S p) (g : Bool) :
    Tendsto (fun n ↦ √(tyrannyWeight ((S.nA n : ℝ) / n) g)) atTop (𝓝 √(tyrannyWeight p g)) := by
  have hp1 : 1 - p ≠ 0 := by linarith [h.share_lt_one]
  refine (Real.continuous_sqrt.tendsto _).comp ?_
  cases g
  · exact h.share.div (tendsto_const_nhds.sub h.share) hp1
  · exact (tendsto_const_nhds.sub h.share).div h.share h.share_pos.ne'

lemma Conditions.tyrannyWeight_pos (h : Conditions S p) (g : Bool) : 0 < tyrannyWeight p g := by
  have h1 : 0 < 1 - p := by linarith [h.share_lt_one]
  have h0 := h.share_pos
  cases g <;> simp only [tyrannyWeight, ite_true, Bool.false_eq_true, ite_false] <;> positivity

lemma Conditions.balance_tyranny (h : Conditions S p) {l : LimitValues κ} (hl : IsLimit S l) :
    ∑ g, (boolShare p g * √(tyrannyWeight p g) ^ 2) • (l.s g - l.szz *ᵥ S.QE p) = 0 := by
  have hp0 := h.share_pos.ne'
  have hp1 : 1 - p ≠ 0 := by linarith [h.share_lt_one]
  have := hl.balance (w := fun g ↦ if g then 1 - p else p) (by simp)
  have hw : ∀ g, boolShare p g * √(tyrannyWeight p g) ^ 2 = if g then 1 - p else p := fun g ↦ by
    rw [Real.sq_sqrt (h.tyrannyWeight_pos g).le]
    cases g <;> simp only [boolShare, tyrannyWeight, ite_true, Bool.false_eq_true, ite_false] <;>
      field_simp
  simp only [hw]
  simpa [Populations.QE] using this

/-- **Corollary 1.2, remark (iii)**: the tyranny estimator is asymptotically equivalent to
`ATÊ_interact`. -/
theorem Conditions.tendsto_tyranny_sub_interact (h : Conditions S p) :
    TendstoInProbability S.law (fun (n : ℕ) T ↦ √(n : ℝ) *
      (ateTyranny ((S.nA n : ℝ) / n) T (S.Y n T) (S.z n) - ateInteract T (S.Y n T) (S.z n)))
      atTop 0 := by
  obtain ⟨l, hl⟩ := h.exists_isLimit
  have hp0 := h.share_pos
  have hp1 : 0 < 1 - p := by linarith [h.share_lt_one]
  have hc0 : ∀ g, √(tyrannyWeight p g) ≠ 0 := fun g ↦ (Real.sqrt_pos.2 (h.tyrannyWeight_pos g)).ne'
  have hcoef := h.tendsto_scaledCoef hl h.tendsto_tyrannyScale hc0 (h.balance_tyranny hl)
  have hunit := h.tendsto_scaled_not_isUnit hl h.tendsto_tyrannyScale hc0 (h.balance_tyranny hl)
  set qt : ∀ n, (Fin n → Bool) → κ → ℝ := fun n T k ↦
    tyrannyCoef ((S.nA n : ℝ) / n) T (S.Y n T) (S.z n) (Sum.inr k) with hqt
  set qi : Bool → ∀ n, (Fin n → Bool) → κ → ℝ := fun g n T ↦ slopeInteract T (S.Y n T) (S.z n) g
    with hqi
  have hratio : Tendsto (fun n ↦ (S.nA n : ℝ) / (n - S.nA n)) atTop (𝓝 (p / (1 - p))) := by
    refine (h.share.div (tendsto_const_nhds.sub h.share) hp1.ne').congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := by positivity
    simp only [Pi.div_apply]
    rw [one_sub_div hn', div_div_div_cancel_right₀ hn']
  -- The error in the slopes, combined with the weights of the two groups, vanishes.
  let δ : ∀ n, (Fin n → Bool) → κ → ℝ := fun n T k ↦
    (qt n T k - qi true n T k) + (S.nA n : ℝ) / (n - S.nA n) * (qt n T k - qi false n T k)
  have hδ : ∀ k, TendstoInProbability S.law (fun n T ↦ δ n T k) atTop 0 := fun k ↦ by
    have h1 : TendstoInProbability S.law (fun n T ↦ qt n T k) atTop (S.QE p k) :=
      tendstoInProbability_pi_iff.1 hcoef (Sum.inr k)
    have h2 := tendstoInProbability_pi_iff.1 (h.tendsto_slopeInteract true) k
    have h3 := tendstoInProbability_pi_iff.1 (h.tendsto_slopeInteract false) k
    have h4 : TendstoInProbability S.law (fun n _ ↦ (S.nA n : ℝ) / (n - S.nA n)) atTop
        (p / (1 - p)) := tendstoInProbability_of_tendsto hratio
    have h5 := ((h1.prodMk h2).prodMk (h3.prodMk h4)).continuousAt_comp
      (g := fun x : (ℝ × ℝ) × (ℝ × ℝ) ↦ (x.1.1 - x.1.2) + x.2.2 * (x.1.1 - x.2.1)) (by fun_prop)
    have h6 : (S.QE p k - S.Qa k) + p / (1 - p) * (S.QE p k - S.Qb k) = 0 := by
      simp only [Populations.QE, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
    simp only [ite_true, Bool.false_eq_true, ite_false, h6] at h5
    exact h5
  have hN : Tendsto (fun n ↦ Fintype.card (Fin n)) atTop atTop := by
    simp only [Fintype.card_fin]; exact Filter.tendsto_id
  obtain ⟨L, hL⟩ := h.fourth
  have hU : ∀ k, IsBoundedInProbabilityAlong S.law (fun n T ↦ √(Fintype.card (Fin n)) *
      (armMean T (fun i ↦ S.z n i k) true - fpMean fun i ↦ S.z n i k)) atTop := fun k ↦
    isBoundedInProbabilityAlong_armMean hN (by simpa using S.nA_le) (by simpa using h.share)
      h.share_pos h.share_lt_one (fun n ↦ ((hL n).2.2 k).le) (hl.cov_zz k k) true
  have hsum := tendstoInProbability_finset_sum (P := S.law) (c := fun _ : κ ↦ (0 : ℝ))
    fun k ↦ (hU k).smul_tendstoInProbability_zero (hδ k)
  rw [Finset.sum_const_zero] at hsum
  have hneg := hsum.continuousAt_comp (g := fun x : ℝ ↦ -x) (by fun_prop)
  rw [neg_zero] at hneg
  refine tendstoInProbability_zero_congr_off hneg ?_
  -- Outside collinear assignments the two estimators differ by the sum above.
  have hbad := hunit.add h.tendsto_interact_not_isUnit
  rw [add_zero] at hbad
  have hev : ∀ᶠ n in atTop, 0 < S.nA n ∧ S.nA n < n := by
    have h1 := (tendsto_order.1 h.share).1 0 hp0
    have h2 := (tendsto_order.1 h.share).2 1 h.share_lt_one
    filter_upwards [h1, h2, eventually_gt_atTop 0] with n h1 h2 hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    refine ⟨?_, ?_⟩
    · by_contra h0
      simp [Nat.eq_zero_of_not_pos h0] at h1
    · rw [div_lt_one hn'] at h2
      exact_mod_cast h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbad
    (.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hev, eventually_gt_atTop 0] with n hn hn0
  refine le_trans (measure_mono_ae ?_) (measure_union_le _ _)
  have hcard : ∀ᵐ T ∂S.law n, (armSet T true).card = S.nA n :=
    ae_card_true_creSubsetMeasure (Fin n) (S.nA n)
  filter_upwards [hcard] with T hT hmem
  by_contra hcon
  simp only [Set.mem_union, not_or] at hcon
  obtain ⟨hu1, hu2⟩ := hcon
  have hu1' : IsUnit (gramMatrix (scaledDesign
      (fun g ↦ √(tyrannyWeight ((S.nA n : ℝ) / n) g)) T (S.z n))).det := not_not.1 hu1
  have hu2' : IsUnit (gramMatrix (interactDesign T (S.z n))).det := not_not.1 hu2
  refine hmem ?_
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  have hnA : (0 : ℝ) < S.nA n := by exact_mod_cast hn.1
  have hnB : (0 : ℝ) < (n : ℝ) - S.nA n := by
    have : (S.nA n : ℝ) < n := by exact_mod_cast hn.2
    linarith
  have hnn : (0 : ℝ) < n := by exact_mod_cast hn0
  have hwn : ∀ g, √(tyrannyWeight ((S.nA n : ℝ) / n) g) ≠ 0 := fun g ↦ by
    have h1 : 0 < 1 - (S.nA n : ℝ) / n := by
      rw [one_sub_div hnn.ne']; positivity
    refine (Real.sqrt_pos.2 ?_).ne'
    cases g <;> simp only [tyrannyWeight, ite_true, Bool.false_eq_true, ite_false] <;> positivity
  have e1 : ateTyranny ((S.nA n : ℝ) / n) T (S.Y n T) (S.z n) =
      adjMean T (S.Y n T) (S.z n) true (qt n T) - adjMean T (S.Y n T) (S.z n) false (qt n T) := by
    rw [ateTyranny, ite_eq_left hu1']
    exact (scaledCoef_treatment hwn hu1' _).2
  rw [e1, ateInteract_eq' hu2']
  obtain ⟨z1, z2⟩ := zbar_sub_zbarArm hT (S.z n)
  rw [Fintype.card_fin] at z1 z2
  have hz : ∀ k, zbarArm T (S.z n) false k - zbar (S.z n) k = -((S.nA n : ℝ) / (n - S.nA n)) *
      (zbarArm T (S.z n) true k - zbar (S.z n) k) := fun k ↦ by
    have h1 := congrFun z1 k
    have h2 := congrFun z2 k
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 h2
    have h3 : zbarArm T (S.z n) true k - zbar (S.z n) k = -(((n : ℝ) - S.nA n) / n *
        (zbarArm T (S.z n) false k - zbarArm T (S.z n) true k)) := by linarith
    have h4 : zbarArm T (S.z n) false k - zbar (S.z n) k = (S.nA n : ℝ) / n *
        (zbarArm T (S.z n) false k - zbarArm T (S.z n) true k) := by linarith
    rw [h3, h4]
    field_simp
  have hsum2 : ∑ k, (√(Fintype.card (Fin n)) * (armMean T (fun i ↦ S.z n i k) true -
      fpMean fun i ↦ S.z n i k)) • δ n T k =
      √(n : ℝ) * (∑ k, (zbarArm T (S.z n) true k - zbar (S.z n) k) * (qt n T k - qi true n T k) -
        ∑ k, (zbarArm T (S.z n) false k - zbar (S.z n) k) * (qt n T k - qi false n T k)) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hz k, Fintype.card_fin, smul_eq_mul]
    simp only [δ, zbarArm, zbar]
    ring
  rw [hsum2]
  have hdot : ∀ g (u v : κ → ℝ), ∑ k, (zbarArm T (S.z n) g k - zbar (S.z n) k) * (u k - v k) =
      (zbarArm T (S.z n) g - zbar (S.z n)) ⬝ᵥ u - (zbarArm T (S.z n) g - zbar (S.z n)) ⬝ᵥ v :=
    fun g u v ↦ by
      rw [← dotProduct_sub]; rfl
  rw [hdot, hdot]
  simp only [adjMean, hqi]
  ring

end ExperimentLib.Lin2013
