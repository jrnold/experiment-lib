module

public import ExperimentLib.Papers.Lin2013.Slopes

/-!
# Lin (2013): limiting distributions of the estimators

Theorem 1 of Lin (arXiv:1208.2301), the limiting laws of the unadjusted and the pooled-slope
estimators, and the joint law of the adjusted arm means (supplement, Lemma 6).

## Main definitions

* `Populations.avar S p qa qb`: the variance in Theorem 1 with the prediction errors taken about
  the slopes `qa` and `qb`.

## Main results

* `Conditions.tendsto_adjMeans`: the central limit theorem for adjusted arm means whose slopes
  converge in probability.
* `Conditions.clt_interact`, `Conditions.clt_adj`, `Conditions.clt_unadj`.

## References

* [lin2013], [freedman2008b]
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory TauCeti
open ExperimentLib.Statistics.Regression ExperimentLib.Statistics.DesignBased
open scoped Matrix Topology Matrix.Norms.Elementwise

namespace ExperimentLib.Lin2013

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The asymptotic variance of `√n (ATÊ - ATE)` for an estimator that adjusts the mean of group `A`
with a slope that converges to `qa` and the mean of group `B` with one that converges to `qb`. -/
noncomputable def Populations.avar (S : Populations κ) (p : ℝ) (qa qb : κ → ℝ) : ℝ :=
  (1 - p) / p * limVar (fun n ↦ resid (S.a n) (S.z n) qa) +
    p / (1 - p) * limVar (fun n ↦ resid (S.b n) (S.z n) qb) +
    2 * limCov (fun n ↦ resid (S.a n) (S.z n) qa) (fun n ↦ resid (S.b n) (S.z n) qb)

variable {S : Populations κ} {p : ℝ}

omit [DecidableEq κ] in
lemma IsLimit.tendsto_limCov {l : LimitValues κ} (hl : IsLimit S l) (g h : Bool) (u v : κ → ℝ) :
    Tendsto (fun n ↦ popCov (resid (S.y g n) (S.z n) u) (resid (S.y h n) (S.z n) v)) atTop
      (𝓝 (limCov (fun n ↦ resid (S.y g n) (S.z n) u) fun n ↦ resid (S.y h n) (S.z n) v)) := by
  have := hl.tendsto_popCov_resid g h u v
  rwa [limCov, this.limUnder_eq]

omit [DecidableEq κ] in
/-- The population covariances of the prediction errors converge. -/
lemma IsLimit.limCov_eq {l : LimitValues κ} (hl : IsLimit S l) (g h : Bool) (u v : κ → ℝ) :
    limCov (fun n ↦ resid (S.y g n) (S.z n) u) (fun n ↦ resid (S.y h n) (S.z n) v) =
      l.vyy g h - v ⬝ᵥ l.s g - u ⬝ᵥ l.s h + u ⬝ᵥ (l.szz *ᵥ v) :=
  (hl.tendsto_popCov_resid g h u v).limUnder_eq

/-- Fourth moments of linearly adjusted outcomes stay bounded. -/
lemma Conditions.exists_bound_adjusted (h : Conditions S p) (g : Bool) (q : κ → ℝ) :
    ∃ K, ∀ n, fpMean (fun i ↦ (S.y g n i - S.z n i ⬝ᵥ q) ^ 4) ≤ K := by
  obtain ⟨L, hL⟩ := h.fourth
  refine ⟨(1 + ‖q‖) ^ 4 * (((Fintype.card κ : ℝ) + 1) ^ 3 * (|L| + Fintype.card κ * |L|)),
    fun n ↦ ?_⟩
  have hpt : ∀ i, (S.y g n i - S.z n i ⬝ᵥ q) ^ 4 ≤ (1 + ‖q‖) ^ 4 *
      (((Fintype.card κ : ℝ) + 1) ^ 3 * (S.y g n i ^ 4 + ∑ k, S.z n i k ^ 4)) := fun i ↦ by
    calc _ = |S.y g n i - S.z n i ⬝ᵥ q| ^ 4 := (Even.pow_abs (by decide) _).symm
      _ ≤ ((1 + ‖q‖) * rowSize (S.z n) (S.y g n) i) ^ 4 :=
          pow_le_pow_left₀ (abs_nonneg _) (abs_residual_le (S.z n) (S.y g n) i q) 4
      _ = (1 + ‖q‖) ^ 4 * rowSize (S.z n) (S.y g n) i ^ 4 := by ring
      _ ≤ _ := by gcongr; exact rowSize_pow_four_le (S.z n) (S.y g n) i
  refine (fpMean_mono hpt).trans ?_
  rw [fpMean_const_mul, fpMean_const_mul, fpMean_add, fpMean_finset_sum]
  have hy : fpMean (fun i ↦ S.y g n i ^ 4) ≤ |L| := by
    cases g
    · exact (hL n).2.1.le.trans (le_abs_self _)
    · exact (hL n).1.le.trans (le_abs_self _)
  have hz : ∑ k, fpMean (fun i ↦ S.z n i k ^ 4) ≤ Fintype.card κ * |L| := by
    refine (Finset.sum_le_sum fun k _ ↦ ((hL n).2.2 k).le.trans (le_abs_self L)).trans ?_
    simp
  gcongr

omit [Fintype κ] [DecidableEq κ] in
lemma armMean_Y (S : Populations κ) (n : ℕ) (T : Fin n → Bool) (g : Bool) :
    armMean T (S.Y n T) g = armMean T (S.y g n) g :=
  armMean_congr fun i hi ↦ by cases g <;> simp [Populations.Y, Populations.y, observed, hi]

omit [DecidableEq κ] in
/-- An adjusted arm mean is the mean of the adjusted outcomes, plus a term for the error in the
slope. -/
lemma adjMean_sub_eq (S : Populations κ) (n : ℕ) (T : Fin n → Bool) (g : Bool) (c : ℝ)
    (q r : κ → ℝ) :
    c * (adjMean T (S.Y n T) (S.z n) g r - fpMean (S.y g n)) =
      (armMean T (fun i ↦ c * (S.y g n i - S.z n i ⬝ᵥ q)) g -
        fpMean fun i ↦ c * (S.y g n i - S.z n i ⬝ᵥ q)) +
      ∑ k, (armMean T (fun i ↦ S.z n i k) g - fpMean fun i ↦ S.z n i k) * (c * (q k - r k)) := by
  have h1 : armMean T (fun i ↦ c * (S.y g n i - S.z n i ⬝ᵥ q)) g =
      c * (armMean T (S.y g n) g - ∑ k, armMean T (fun i ↦ S.z n i k) g * q k) := by
    simp only [armMean_def, dotProduct]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_comm, mul_div_assoc, sub_div]
    congr 2
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_mul, div_mul_eq_mul_div]
  have h2 : fpMean (fun i ↦ c * (S.y g n i - S.z n i ⬝ᵥ q)) =
      c * (fpMean (S.y g n) - ∑ k, (fpMean fun i ↦ S.z n i k) * q k) := by
    simp only [fpMean_def, dotProduct]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_comm, mul_div_assoc, sub_div]
    congr 2
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_mul, div_mul_eq_mul_div]
  rw [h1, h2, adjMean, armMean_Y]
  simp only [dotProduct, zbarArm, zbar, Pi.sub_apply]
  have h3 : ∑ k, (armMean T (fun i ↦ S.z n i k) g - fpMean fun i ↦ S.z n i k) *
      (c * (q k - r k)) = c * (∑ k, armMean T (fun i ↦ S.z n i k) g * q k -
        ∑ k, (fpMean fun i ↦ S.z n i k) * q k -
        ∑ k, (armMean T (fun i ↦ S.z n i k) g - fpMean fun i ↦ S.z n i k) * r k) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [h3]
  ring

/-- **Central limit theorem for adjusted arm means.** Let `r g` be slopes that converge in
probability to `q g`, and let `R` equal the combination `s (Ŷ_A - ā) + t (Ŷ_B - b̄)` of the adjusted
arm means outside an event of vanishing probability. Then `√n R` is asymptotically normal. -/
theorem Conditions.tendsto_adjMeans (h : Conditions S p) {l : LimitValues κ} (hl : IsLimit S l)
    {r : Bool → ∀ n, (Fin n → Bool) → κ → ℝ} {q : Bool → κ → ℝ}
    (hr : ∀ g, TendstoInProbability S.law (r g) atTop (q g)) (s t : ℝ)
    {R : ∀ n, (Fin n → Bool) → ℝ}
    (hR : Tendsto (fun n ↦ S.law n {T | R n T ≠
      s * (adjMean T (S.Y n T) (S.z n) true (r true n T) - fpMean (S.a n)) +
      t * (adjMean T (S.Y n T) (S.z n) false (r false n T) - fpMean (S.b n))}) atTop (𝓝 0))
    {v : ℝ} (hv : v = (1 - p) / p * (s ^ 2 * limVar fun n ↦ resid (S.a n) (S.z n) (q true)) +
      p / (1 - p) * (t ^ 2 * limVar fun n ↦ resid (S.b n) (S.z n) (q false)) -
      2 * (s * t) * limCov (fun n ↦ resid (S.a n) (S.z n) (q true))
        fun n ↦ resid (S.b n) (S.z n) (q false)) :
    0 ≤ v ∧ TendstoInDistribution (fun (n : ℕ) T ↦ √(n : ℝ) * R n T) atTop (id : ℝ → ℝ) S.law
      (gaussianReal 0 v.toNNReal) := by
  have hN : Tendsto (fun n ↦ Fintype.card (Fin n)) atTop atTop := by
    simp only [Fintype.card_fin]; exact Filter.tendsto_id
  have hle : ∀ n, S.nA n ≤ Fintype.card (Fin n) := by simpa using S.nA_le
  have hp : Tendsto (fun n ↦ (S.nA n : ℝ) / Fintype.card (Fin n)) atTop (𝓝 p) := by
    simpa using h.share
  let c : Bool → ℝ := fun g ↦ if g then s else -t
  let x : Bool → ∀ n, Fin n → ℝ := fun g n i ↦ c g * (S.y g n i - S.z n i ⬝ᵥ q g)
  have hbd : ∀ g, ∃ K, ∀ n, fpMean (fun i ↦ x g n i ^ 4) ≤ K := fun g ↦ by
    obtain ⟨K, hK⟩ := h.exists_bound_adjusted g (q g)
    refine ⟨c g ^ 4 * K, fun n ↦ ?_⟩
    simp only [x, mul_pow, fpMean_const_mul]
    exact mul_le_mul_of_nonneg_left (hK n) (by positivity)
  obtain ⟨K₁, hK₁⟩ := hbd true
  obtain ⟨K₀, hK₀⟩ := hbd false
  have hcov : ∀ g g', Tendsto (fun n ↦ popCov (x g n) (x g' n)) atTop
      (𝓝 (c g * c g' * limCov (fun n ↦ resid (S.y g n) (S.z n) (q g))
        fun n ↦ resid (S.y g' n) (S.z n) (q g'))) := fun g g' ↦ by
    refine ((hl.tendsto_limCov g g' (q g) (q g')).const_mul _).congr fun n ↦ ?_
    rw [popCov_resid]
    simp only [x, popCov, fpMean_const_mul]
    rw [← fpMean_const_mul]
    congr 1
    ext i
    ring
  have hclt := tendstoInDistribution_diffInMeans_of_fourth_moment hN hle hp h.share_pos
    h.share_lt_one (fun n ↦ (hK₁ n).trans (le_max_left K₁ K₀))
    (fun n ↦ (hK₀ n).trans (le_max_right K₁ K₀)) (hcov true true) (hcov false false)
    (hcov true false)
  have hveq : (1 - p) / p * (c true * c true * limCov (fun n ↦ resid (S.y true n) (S.z n) (q true))
        fun n ↦ resid (S.y true n) (S.z n) (q true)) +
      p / (1 - p) * (c false * c false * limCov (fun n ↦ resid (S.y false n) (S.z n) (q false))
        fun n ↦ resid (S.y false n) (S.z n) (q false)) +
      2 * (c true * c false * limCov (fun n ↦ resid (S.y true n) (S.z n) (q true))
        fun n ↦ resid (S.y false n) (S.z n) (q false)) = v := by
    rw [hv]
    simp only [c, ite_true, Bool.false_eq_true, ite_false, Populations.y]
    have e : ∀ x : ∀ n, Fin n → ℝ, limVar x = limCov x x := fun _ ↦ rfl
    rw [e, e]
    ring
  rw [hveq] at hclt
  refine ⟨hclt.1, ?_⟩
  obtain ⟨L, hL⟩ := h.fourth
  refine tendstoInDistribution_of_adjustment (κ := Bool × κ) (P := S.law)
    (U := fun n T gk ↦ √(Fintype.card (Fin n)) *
      (armMean T (fun i ↦ S.z n i gk.2) gk.1 - fpMean fun i ↦ S.z n i gk.2))
    (δ := fun n T gk ↦ (if gk.1 then s else t) * (q gk.1 gk.2 - r gk.1 n T gk.2)) hclt.2
    (fun n ↦ (measurable_of_finite _).aemeasurable) (fun gk ↦ ?_) (fun gk ↦ ?_) ?_
  · exact isBoundedInProbabilityAlong_armMean hN hle hp h.share_pos h.share_lt_one
      (fun n ↦ ((hL n).2.2 gk.2).le) (hl.cov_zz gk.2 gk.2) gk.1
  · have h1 := (tendstoInProbability_pi_iff.1 (hr gk.1) gk.2).continuousAt_comp
      (g := fun u : ℝ ↦ (if gk.1 then s else t) * (q gk.1 gk.2 - u)) (by fun_prop)
    simpa using h1
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hR (fun _ ↦ bot_le)
      fun n ↦ measure_mono fun T hT ↦ ?_
    simp only [Set.mem_ofPred_eq] at hT ⊢
    refine fun heq ↦ hT ?_
    rw [heq]
    have ha := adjMean_sub_eq S n T true s (q true) (r true n T)
    have hb := adjMean_sub_eq S n T false t (q false) (r false n T)
    have hneg : armMean T (fun i ↦ -t * (S.y false n i - S.z n i ⬝ᵥ q false)) false -
        fpMean (fun i ↦ -t * (S.y false n i - S.z n i ⬝ᵥ q false)) =
        -(armMean T (fun i ↦ t * (S.y false n i - S.z n i ⬝ᵥ q false)) false -
        fpMean fun i ↦ t * (S.y false n i - S.z n i ⬝ᵥ q false)) := by
      simp only [armMean_def, fpMean_def, neg_mul, Finset.sum_neg_distrib, neg_div]
      ring
    have ha' : S.y true n = S.a n := rfl
    have hb' : S.y false n = S.b n := rfl
    rw [ha'] at ha
    rw [hb'] at hb hneg
    rw [ha, hb, fpDiffInMeans_def, Fintype.sum_prod_type, Fintype.sum_bool]
    have hs : ∀ (g : Bool) (c' : ℝ), ∑ k, √(n : ℝ) *
        (armMean T (fun i ↦ S.z n i k) g - fpMean fun i ↦ S.z n i k) *
          (c' * (q g k - r g n T k)) = √(n : ℝ) * ∑ k,
        (armMean T (fun i ↦ S.z n i k) g - fpMean fun i ↦ S.z n i k) *
          (c' * (q g k - r g n T k)) := fun g c' ↦ by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    simp only [x, c, ite_true, Bool.false_eq_true, ite_false, ha', hb', Fintype.card_fin]
    rw [hs, hs]
    linear_combination √(n : ℝ) * hneg

/-- The limit law of an estimator that is a difference of adjusted arm means, up to an event of
vanishing probability. -/
theorem Conditions.clt_of_adjMean (h : Conditions S p)
    {r : Bool → ∀ n, (Fin n → Bool) → κ → ℝ} {q : Bool → κ → ℝ}
    (hr : ∀ g, TendstoInProbability S.law (r g) atTop (q g)) {E : ∀ n, (Fin n → Bool) → ℝ}
    (hE : Tendsto (fun n ↦ S.law n {T | E n T ≠ adjMean T (S.Y n T) (S.z n) true (r true n T) -
      adjMean T (S.Y n T) (S.z n) false (r false n T)}) atTop (𝓝 0)) :
    0 ≤ S.avar p (q true) (q false) ∧
    TendstoInDistribution (fun (n : ℕ) T ↦ √(n : ℝ) * (E n T - S.ATE n)) atTop (id : ℝ → ℝ) S.law
      (gaussianReal 0 (S.avar p (q true) (q false)).toNNReal) := by
  obtain ⟨l, hl⟩ := h.exists_isLimit
  refine h.tendsto_adjMeans hl hr 1 (-1) ?_ (by rw [Populations.avar]; ring)
  refine hE.congr fun n ↦ ?_
  congr 1
  ext T
  simp only [Set.mem_ofPred_eq, Populations.ATE, ate, ne_eq, not_iff_not]
  constructor <;> intro h1 <;> linarith

omit [Fintype κ] [DecidableEq κ] in
lemma tendsto_law_of_subset {A B : ∀ n, Set (Fin n → Bool)}
    (hB : Tendsto (fun n ↦ S.law n (B n)) atTop (𝓝 0)) (h : ∀ n, A n ⊆ B n) :
    Tendsto (fun n ↦ S.law n (A n)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB (fun _ ↦ bot_le)
    fun n ↦ measure_mono (h n)

/-- **Theorem 1**: the limit law of the interacted estimator. -/
theorem Conditions.clt_interact (h : Conditions S p) :
    0 ≤ S.avar p S.Qa S.Qb ∧
    TendstoInDistribution (fun (n : ℕ) T ↦ √(n : ℝ) *
        (ateInteract T (S.Y n T) (S.z n) - S.ATE n)) atTop (id : ℝ → ℝ) S.law
       (gaussianReal 0 (S.avar p S.Qa S.Qb).toNNReal) := by
  refine h.clt_of_adjMean (r := fun g n T ↦ slopeInteract T (S.Y n T) (S.z n) g)
    (q := fun g ↦ if g then S.Qa else S.Qb) h.tendsto_slopeInteract ?_
  exact tendsto_law_of_subset h.tendsto_interact_not_isUnit fun n T hT hX ↦
    hT (ateInteract_eq' hX _)

/-- The limit law of the usual adjusted estimator (Freedman 2008b; supplement, Lemma 6). -/
theorem Conditions.clt_adj (h : Conditions S p) :
    0 ≤ S.avar p (S.Q p) (S.Q p) ∧
    TendstoInDistribution (fun (n : ℕ) T ↦ √(n : ℝ) * (ateAdj T (S.Y n T) (S.z n) - S.ATE n)) atTop
      (id : ℝ → ℝ) S.law (gaussianReal 0 (S.avar p (S.Q p) (S.Q p)).toNNReal) := by
  refine h.clt_of_adjMean (r := fun _ n T ↦ slopeAdj T (S.Y n T) (S.z n))
    (q := fun _ ↦ S.Q p) (fun _ ↦ h.tendsto_slopeAdj) ?_
  exact tendsto_law_of_subset h.tendsto_adj_not_isUnit fun n T hT hX ↦ hT (ateAdj_eq hX _)

/-- The limit law of the difference in means. -/
theorem Conditions.clt_unadj (h : Conditions S p) :
    0 ≤ S.avar p 0 0 ∧
    TendstoInDistribution (fun (n : ℕ) T ↦ √(n : ℝ) * (ateUnadj T (S.Y n T) - S.ATE n)) atTop
      (id : ℝ → ℝ) S.law (gaussianReal 0 (S.avar p 0 0).toNNReal) := by
  refine h.clt_of_adjMean (r := fun _ _ _ ↦ 0) (q := fun _ ↦ 0)
    (fun _ ↦ tendstoInProbability_of_tendsto tendsto_const_nhds) ?_
  refine tendsto_const_nhds.congr fun n ↦ ?_
  simp [adjMean, ateUnadj]

omit [Fintype κ] [DecidableEq κ] in
/-- An estimator with a `√n` limit law is consistent. -/
lemma tendstoInProbability_of_clt {E : ∀ n, (Fin n → Bool) → ℝ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν]
    (hE : TendstoInDistribution (fun (n : ℕ) T ↦ √(n : ℝ) * (E n T - S.ATE n)) atTop
      (id : ℝ → ℝ) S.law ν) :
    TendstoInProbability S.law (fun n T ↦ E n T - S.ATE n) atTop 0 := by
  have h1 := hE.isBoundedInProbabilityAlong
  have h0 : Tendsto (fun n : ℕ ↦ (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have h2 := h1.smul_tendstoInProbability_zero (tendstoInProbability_of_tendsto (P := S.law) h0)
  refine tendstoInProbability_congr h2 ?_
  filter_upwards [eventually_gt_atTop 0] with n hn T
  have : √(n : ℝ) ≠ 0 := by positivity
  rw [smul_eq_mul]
  field_simp

end ExperimentLib.Lin2013
