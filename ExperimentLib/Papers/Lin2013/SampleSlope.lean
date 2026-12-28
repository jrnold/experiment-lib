module

public import ExperimentLib.Papers.Lin2013.GroupMeans
public import ExperimentLib.Papers.Lin2013.FiniteSample
public import ExperimentLib.Papers.Lin2013.Bias

/-!
# Lin (2013): the OLS regression estimator of a population mean

Section 4.1 of Lin (arXiv:1208.2301), and Lemma 5 of the supplement. The sample is group `A`, the
variable of interest is `a`, and there is one covariate.

## Main definitions

* `sampleSlope T y z`: the slope from the regression of `y` on `z` in the sample.

## Main results

* `Conditions.tendsto_slopeArm`: Lemma 5.
* `Conditions.bounded_armMean`: sample means are within `O_p(1 / √n)` of population means.
* `Conditions.bounded_slope_error`: the slope error is `O_p(1 / √n)`.
* `Conditions.bounded_ols_sub_pls`: the two regression estimators differ by `O_p(1 / n)`.

## References

* [lin2013]
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory TauCeti
open ExperimentLib.Statistics.Regression ExperimentLib.Statistics.DesignBased
open scoped Matrix Topology Matrix.Norms.Elementwise

namespace ExperimentLib.Lin2013

/-- The slope from the regression of `y` on `z` in the sample `{i | T i = true}`. -/
noncomputable def sampleSlope {ι : Type*} [Fintype ι] (T : ι → Bool) (y z : ι → ℝ) : ℝ :=
  sumProd T z y true / sumSq T z true

section Slopes

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {S : Populations κ} {p : ℝ}

/-- **Lemma 5**: the slopes within the groups converge in probability to `Q_a` and `Q_b`. -/
theorem Conditions.tendsto_slopeArm (h : Conditions S p) (g : Bool) :
    TendstoInProbability S.law (fun n T ↦ slopeArm T (S.Y n T) (S.z n) g) atTop
      (if g then S.Qa else S.Qb) := by
  refine tendstoInProbability_iff_dist.2 fun ε hε ↦ ?_
  have h2 := h.tendsto_interact_not_isUnit.add
    (tendstoInProbability_iff_dist.1 (h.tendsto_slopeInteract g) ε hε)
  rw [add_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ ↦ bot_le)
    fun n ↦ (measure_mono fun T hT ↦ ?_).trans (measure_union_le _ _)
  by_cases hX : IsUnit (gramMatrix (interactDesign T (S.z n))).det
  · right; simpa only [Set.mem_ofPred_eq, slopeInteract_eq hX] using hT
  · left; exact hX

/-- Sample means of a sequence of variables with bounded variance are within `O_p(1 / √n)` of the
population means. -/
theorem Conditions.bounded_armMean (h : Conditions S p) {q : ∀ n, Fin n → ℝ} {K : ℝ}
    (hK : ∀ n, popVar (q n) ≤ K) :
    IsBoundedInProbabilityAlong S.law
      (fun (n : ℕ) T ↦ √(n : ℝ) * (armMean T (q n) true - fpMean (q n))) atTop := by
  have hp := h.share_pos
  have hK0 : 0 ≤ K := (popCov_self_nonneg _).trans (hK 0)
  rw [isBoundedInProbabilityAlong_iff]
  intro ε hε
  set M : ℝ := 4 / p * K + 1 with hM
  have hMpos : 0 < M := by positivity
  refine ⟨√(M / ε), Real.sqrt_pos.2 (by positivity), ?_⟩
  have hshare := (tendsto_order.1 h.share).1 (p / 2) (by linarith)
  filter_upwards [hshare, eventually_ge_atTop 2] with n hn hn2
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hnA : p / 2 * n < S.nA n := (lt_div_iff₀ (by linarith)).1 hn
  have hnA0 : 0 < S.nA n := by
    have : (0 : ℝ) < S.nA n := lt_trans (by positivity) hnA
    exact_mod_cast this
  have hvar : ∫ T, (√(n : ℝ) * (armMean T (q n) true - fpMean (q n))) ^ 2 ∂S.law n ≤ M := by
    have h1 := integral_sq_sub_armMean_true hnA0 (by simpa using S.nA_le n) (q n)
    simp only [mul_pow, Real.sq_sqrt (by linarith : (0 : ℝ) ≤ n)]
    rw [integral_const_mul]
    change (n : ℝ) * ∫ T, _ ∂creSubsetMeasure (Fin n) (S.nA n) ≤ M
    rw [h1, fpVar_def, fpCov_eq_popCov, Fintype.card_fin]
    have h2 : (0 : ℝ) ≤ popCov (q n) (q n) := popCov_self_nonneg _
    have h3 : (n : ℝ) / ((n : ℝ) - 1) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have h4 : (0 : ℝ) ≤ (n : ℝ) / ((n : ℝ) - 1) := div_nonneg (by linarith) (by linarith)
    have hnA' : (0 : ℝ) < S.nA n := by exact_mod_cast hnA0
    have h5 : (n : ℝ) * (1 / S.nA n - 1 / n) ≤ 2 / p := by
      have h6 : (n : ℝ) * (1 / S.nA n - 1 / n) = n / S.nA n - 1 := by field_simp
      have h7 : (n : ℝ) / S.nA n ≤ 2 / p := by
        rw [div_le_div_iff₀ hnA' hp]; linarith
      linarith
    calc (n : ℝ) * ((1 / S.nA n - 1 / n) * (popCov (q n) (q n) * (n / ((n : ℝ) - 1))))
        = ((n : ℝ) * (1 / S.nA n - 1 / n)) * (popCov (q n) (q n) * (n / ((n : ℝ) - 1))) := by ring
      _ ≤ 2 / p * (K * 2) := by
          have h8 : popCov (q n) (q n) * (n / ((n : ℝ) - 1)) ≤ K * 2 :=
            mul_le_mul (hK n) h3 h4 hK0
          exact mul_le_mul h5 h8 (mul_nonneg h2 h4) (by positivity)
      _ ≤ M := by rw [hM]; ring_nf; linarith
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := S.law n)
    (f := fun T ↦ (√(n : ℝ) * (armMean T (q n) true - fpMean (q n))) ^ 2)
    (.of_forall fun T ↦ sq_nonneg _) (integrable_creSubsetMeasure _ _) (M / ε)
  have hsub : {T | √(M / ε) < ‖√(n : ℝ) * (armMean T (q n) true - fpMean (q n))‖} ⊆
      {T | M / ε ≤ (√(n : ℝ) * (armMean T (q n) true - fpMean (q n))) ^ 2} := by
    intro T hT
    rw [Set.mem_ofPred_eq, Real.norm_eq_abs, Real.sqrt_lt' (by
      exact lt_of_le_of_lt (Real.sqrt_nonneg _) hT), sq_abs] at hT
    exact hT.le
  refine (measureReal_mono hsub).trans ?_
  have h9 := hmarkov.trans hvar
  rw [div_mul_eq_mul_div, div_le_iff₀ hε] at h9
  exact le_of_mul_le_mul_left h9 hMpos

end Slopes

section BoundedProducts

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]

/-- Products of real sequences that are bounded in probability are bounded in probability. -/
lemma _root_.TauCeti.IsBoundedInProbabilityAlong.mul_real {X Y : ∀ n, Ω n → ℝ}
    (hX : IsBoundedInProbabilityAlong μ X atTop) (hY : IsBoundedInProbabilityAlong μ Y atTop) :
    IsBoundedInProbabilityAlong μ (fun n ω ↦ X n ω * Y n ω) atTop := by
  rw [isBoundedInProbabilityAlong_iff] at hX hY ⊢
  intro ε hε
  obtain ⟨C₁, hC₁, h₁⟩ := hX (ε / 2) (half_pos hε)
  obtain ⟨C₂, hC₂, h₂⟩ := hY (ε / 2) (half_pos hε)
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, ?_⟩
  filter_upwards [h₁, h₂] with n h₁ h₂
  have hsub : {ω | C₁ * C₂ < ‖X n ω * Y n ω‖} ⊆ {ω | C₁ < ‖X n ω‖} ∪ {ω | C₂ < ‖Y n ω‖} := by
    intro ω hω
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hcon
    have : ‖X n ω * Y n ω‖ ≤ C₁ * C₂ := by
      rw [norm_mul]; exact mul_le_mul hcon.1 hcon.2 (norm_nonneg _) hC₁.le
    exact absurd hω (not_lt.2 this)
  calc _ ≤ _ := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ ε := by linarith

end BoundedProducts

section OneCovariate

variable {S : Populations Unit} {p : ℝ}

/-- The error in the sample slope, in terms of the prediction errors `e` of the population
regression. -/
lemma sampleSlope_sub {ι : Type*} [Fintype ι] {T : ι → Bool} (y z : ι → ℝ) (q : ℝ)
    (hS : sumSq T z true ≠ 0) :
    sampleSlope T y z - q = (armMean T (fun i ↦ (z i - fpMean z) *
        ((y i - fpMean y) - q * (z i - fpMean z))) true -
      (armMean T z true - fpMean z) *
        armMean T (fun i ↦ (y i - fpMean y) - q * (z i - fpMean z)) true) /
      (sumSq T z true / (armSet T true).card) := by
  have hne : (armSet T true).Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    exact hS (by simp [sumSq, h0])
  have hc : ((armSet T true).card : ℝ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
  have h1 : sumProd T z y true - q * sumSq T z true =
      ∑ i ∈ armSet T true, (z i - armMean T z true) *
        ((y i - fpMean y) - q * (z i - fpMean z)) := by
    rw [← sum_dev_mul_residual T z y true (fpMean y - q * fpMean z) q]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 : ∑ i ∈ armSet T true, (z i - armMean T z true) *
        ((y i - fpMean y) - q * (z i - fpMean z)) =
      ∑ i ∈ armSet T true, (z i - fpMean z) * ((y i - fpMean y) - q * (z i - fpMean z)) -
        (armMean T z true - fpMean z) *
          ∑ i ∈ armSet T true, ((y i - fpMean y) - q * (z i - fpMean z)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [sampleSlope, div_sub' hS, mul_comm (sumSq T z true) q, h1, h2,
    armMean_def _ (fun i ↦ (z i - _) * _), armMean_def _ (fun i ↦ (y i - _) - _)]
  rw [← mul_div_assoc, div_sub_div_same, div_div_div_cancel_right₀ hc]

/-- The population slope with one covariate. -/
lemma popSlope_unit {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ) (z : Fin n → Unit → ℝ) :
    popSlope z y () = plsSlope y fun i ↦ z i () := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hn' : (n : ℝ) ≠ 0 := by positivity
  let G : Matrix Unit Unit ℝ := Matrix.of fun j k ↦ popCov (fun i ↦ z i j) fun i ↦ z i k
  have hG : G⁻¹ () () = (popCov (fun i ↦ z i ()) fun i ↦ z i ())⁻¹ := by
    rw [Matrix.inv_def, Matrix.det_unique, Matrix.adjugate_subsingleton]
    simp [G]
  rw [popSlope_eq]
  change (G⁻¹ *ᵥ _) () = _
  simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Finset.sum_singleton]
  change G⁻¹ () () * _ = _
  rw [hG, plsSlope, popCov, popCov, fpMean_def fun i ↦ (z i () - _) * (y i - _),
    fpMean_def fun i ↦ (z i () - _) * (z i () - _), Fintype.card_fin]
  simp only [sq]
  field_simp

/-- The sample variance of the covariate converges in probability to a positive limit. -/
lemma Conditions.tendsto_sumSq (h : Conditions S p) :
    ∃ v > 0, TendstoInProbability S.law
      (fun n T ↦ sumSq T (fun i ↦ S.z n i ()) true / (armSet T true).card) atTop v := by
  obtain ⟨l, hl⟩ := h.exists_isLimit
  obtain ⟨K, hKz, -⟩ := hl.exists_bound_row
  have hpos : 0 < l.szz () () := hl.posDef.diag_pos
  have hzz : Tendsto (fun n ↦ fpMean fun i ↦ S.z n i () * S.z n i ()) atTop
      (𝓝 (l.szz () () + l.mu () * l.mu ())) := by
    refine ((hl.cov_zz () ()).add ((hl.mean_z ()).mul (hl.mean_z ()))).congr fun n ↦ ?_
    rw [popCov_eq]; simp only [zbar]; ring
  have hK4 : ∀ n, fpMean (fun i ↦ S.z n i () ^ 4) ≤ K := fun n ↦ by
    simpa [zRow] using hKz n (Sum.inr ())
  have h1 := h.tendsto_armMean true (K := K + K)
    (fun n ↦ (fpMean_sq_mul_le _ _).trans (add_le_add (hK4 n) (hK4 n))) hzz
  have h2 := h.tendsto_armMean true (q := fun n i ↦ S.z n i ()) (K := K + K) (fun n ↦ by
    have := fpMean_sq_mul_le (fun i ↦ S.z n i ()) fun _ ↦ (1 : ℝ)
    simp only [mul_one, one_pow] at this
    refine this.trans (add_le_add (hK4 n) ?_)
    simpa [zRow] using hKz n (Sum.inl ())) (hl.mean_z ())
  have h3 := (h1.prodMk h2).continuousAt_comp (g := fun x : ℝ × ℝ ↦ x.1 - x.2 * x.2) (by fun_prop)
  simp only [add_sub_cancel_right] at h3
  refine ⟨_, hpos, tendstoInProbability_congr h3 (.of_forall fun n T ↦ ?_)⟩
  rcases (armSet T true).eq_empty_or_nonempty with h0 | h0
  · simp [sumSq, armMean_def, h0]
  · have hc : ((armSet T true).card : ℝ) ≠ 0 := by exact_mod_cast h0.card_pos.ne'
    set m := armMean T (fun i ↦ S.z n i ()) true with hm
    have h4 : ∑ i ∈ armSet T true, S.z n i () = (armSet T true).card * m := by
      rw [hm, armMean_def, mul_div_cancel₀ _ hc]
    have h5 : sumSq T (fun i ↦ S.z n i ()) true =
        ∑ i ∈ armSet T true, S.z n i () * S.z n i () - (armSet T true).card * (m * m) := by
      have h6 : ∀ i, (S.z n i () - m) ^ 2 = S.z n i () * S.z n i () - 2 * m * S.z n i () +
        m * m := fun i ↦ by ring
      rw [sumSq, ← hm]
      simp only [h6, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h4,
        Finset.sum_const, nsmul_eq_mul]
      ring
    rw [h5, armMean_def]
    field_simp

/-- **Section 4.1**: the estimation error in the OLS slope is of order `1 / √n` in probability. -/
theorem Conditions.bounded_slope_error (h : Conditions S p) :
    IsBoundedInProbabilityAlong S.law (fun (n : ℕ) T ↦ √(n : ℝ) *
      (sampleSlope T (S.a n) (fun i ↦ S.z n i ()) -
        plsSlope (S.a n) fun i ↦ S.z n i ())) atTop := by
  obtain ⟨l, hl⟩ := h.exists_isLimit
  obtain ⟨L, hL⟩ := h.fourth
  obtain ⟨v, hv, hSS⟩ := h.tendsto_sumSq
  let z : ∀ n, Fin n → ℝ := fun n i ↦ S.z n i ()
  let q : ℕ → ℝ := fun n ↦ popSlope (S.z n) (S.a n) ()
  let e : ∀ n, Fin n → ℝ := fun n i ↦ (S.a n i - fpMean (S.a n)) - q n * (z n i - fpMean (z n))
  have hL0 : 0 ≤ L := (fpMean_nonneg fun i ↦ by positivity).trans (hL 0).1.le
  -- The population slopes are bounded.
  obtain ⟨Kq, hKq⟩ : ∃ Kq, ∀ n, |q n| ≤ Kq := by
    have hq : Tendsto q atTop (𝓝 ((l.szz⁻¹ *ᵥ l.s true) ())) :=
      tendsto_pi_nhds.1 (hl.tendsto_popSlope true) ()
    obtain ⟨Kq, hKq⟩ := (Metric.isBounded_range_of_tendsto _ hq).exists_norm_le
    exact ⟨Kq, fun n ↦ hKq _ ⟨n, rfl⟩⟩
  have hKq0 : 0 ≤ Kq := (abs_nonneg _).trans (hKq 0)
  have hz4 : ∀ n, fpMean (fun i ↦ (z n i - fpMean (z n)) ^ 4) ≤ 16 * L := fun n ↦
    (fpMean_centered_pow_four_le _).trans (by gcongr; exact ((hL n).2.2 ()).le)
  have ha4 : ∀ n, fpMean (fun i ↦ (S.a n i - fpMean (S.a n)) ^ 4) ≤ 16 * L := fun n ↦
    (fpMean_centered_pow_four_le _).trans (by gcongr; exact (hL n).1.le)
  have he4 : ∀ n, fpMean (fun i ↦ e n i ^ 4) ≤ 8 * (16 * L) + 8 * Kq ^ 4 * (16 * L) := fun n ↦ by
    have hpt : ∀ i, e n i ^ 4 ≤ 8 * (S.a n i - fpMean (S.a n)) ^ 4 +
        8 * Kq ^ 4 * (z n i - fpMean (z n)) ^ 4 := fun i ↦ by
      have h1 : ∀ u w : ℝ, (u - w) ^ 4 ≤ 8 * u ^ 4 + 8 * w ^ 4 := fun u w ↦ by
        nlinarith [sq_nonneg (u + w), sq_nonneg (u - w), sq_nonneg (u ^ 2 - w ^ 2),
          sq_nonneg ((u + w) ^ 2), mul_nonneg (sq_nonneg (u + w)) (sq_nonneg (u - w)),
          mul_nonneg (sq_nonneg (u + w)) (add_nonneg (sq_nonneg u) (sq_nonneg w))]
      refine (h1 _ _).trans ?_
      have h2 : q n ^ 4 ≤ Kq ^ 4 := by
        rw [← Even.pow_abs (by decide : Even 4)]
        gcongr
        exact hKq n
      have h3 : (0 : ℝ) ≤ (z n i - fpMean (z n)) ^ 4 := by positivity
      rw [mul_pow]
      nlinarith [mul_le_mul_of_nonneg_right h2 h3]
    refine (fpMean_mono hpt).trans ?_
    rw [fpMean_add, fpMean_const_mul, fpMean_const_mul]
    have := hz4 n
    have := ha4 n
    gcongr
  have hvar : ∀ (x : ∀ n, Fin n → ℝ) (K : ℝ), (∀ n, fpMean (fun i ↦ x n i ^ 2) ≤ K) →
      ∀ n, popVar (x n) ≤ K := fun x K hx n ↦ by
    have h1 : popVar (x n) = fpMean (fun i ↦ x n i * x n i) - fpMean (x n) * fpMean (x n) :=
      popCov_eq _ _
    have h2 := hx n
    simp only [sq] at h2
    have := mul_self_nonneg (fpMean (x n))
    linarith
  have hsq4 : ∀ (x : ∀ n, Fin n → ℝ) (K : ℝ), (∀ n, fpMean (fun i ↦ x n i ^ 4) ≤ K) →
      ∀ n, fpMean (fun i ↦ x n i ^ 2) ≤ 1 + K := fun x K hx n ↦ by
    refine (fpMean_mono (r := fun i ↦ 1 + x n i ^ 4) fun i ↦ ?_).trans ?_
    · nlinarith [sq_nonneg (x n i ^ 2 - 1), sq_nonneg (x n i)]
    · rw [fpMean_add]
      have h1 : fpMean (fun _ : Fin n ↦ (1 : ℝ)) ≤ 1 := by
        rw [fpMean_def]; simp [div_self_le_one]
      exact add_le_add h1 (hx n)
  -- Three sample means that are within `O_p(1 / √n)` of population means.
  have b1 := h.bounded_armMean (q := fun n i ↦ (z n i - fpMean (z n)) * e n i)
    (hvar _ _ fun n ↦ (fpMean_sq_mul_le _ _).trans (add_le_add (hz4 n) (he4 n)))
  have b2 := h.bounded_armMean (q := z)
    (hvar _ _ (hsq4 _ L fun n ↦ ((hL n).2.2 ()).le))
  have b3 := h.bounded_armMean (q := e) (hvar _ _ (hsq4 _ _ he4))
  -- The factor that is not divided by `√n` in `b3` is bounded too.
  have b4 : IsBoundedInProbabilityAlong S.law (fun n T ↦ armMean T (e n) true) atTop := by
    refine b3.mono ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine .of_forall fun T ↦ ?_
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h0 : fpMean (e n) = 0 := by
      have h1 := sum_sub_fpMean (S.a n)
      have h2 := sum_sub_fpMean (z n)
      simp only [e]
      rw [fpMean_def, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2, mul_zero, sub_zero,
        zero_div]
    rw [h0, sub_zero, norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_sqrt.2 hn')
  have binv := (hSS.continuousAt_comp (g := fun x : ℝ ↦ x⁻¹)
    (continuousAt_inv₀ hv.ne')).isBoundedInProbabilityAlong
  have bnum := (b1.add ((b2.mul_real b4).const_smul (-1 : ℝ))).mul_real binv
  -- The event that the covariate is constant in the sample has vanishing probability.
  have hzero : Tendsto (fun n ↦ S.law n {T | sumSq T (z n) true = 0}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendstoInProbability_iff_dist.1 hSS v hv) (fun _ ↦ bot_le) fun n ↦ measure_mono fun T hT ↦ ?_
    have hT' : sumSq T (fun i ↦ S.z n i ()) true = 0 := hT
    simp [hT', abs_of_pos hv]
  rw [isBoundedInProbabilityAlong_iff] at bnum ⊢
  intro ε hε
  obtain ⟨C, hC, hCev⟩ := bnum (ε / 2) (half_pos hε)
  refine ⟨C, hC, ?_⟩
  have hz' := (ENNReal.tendsto_nhds_zero.1 hzero) (ENNReal.ofReal (ε / 2))
    (ENNReal.ofReal_pos.2 (half_pos hε))
  filter_upwards [hCev, hz', eventually_gt_atTop 0] with n h1 h2 hn
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hq : q n = plsSlope (S.a n) (z n) := popSlope_unit hn _ _
  -- The prediction errors are orthogonal to the covariate in the population.
  have horth : fpMean (fun i ↦ (z n i - fpMean (z n)) * e n i) = 0 := by
    have h3 : ∑ i, (z n i - fpMean (z n)) * e n i =
        ∑ i, (z n i - fpMean (z n)) * (S.a n i - fpMean (S.a n)) -
          q n * ∑ i, (z n i - fpMean (z n)) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by simp only [e]; ring
    rw [fpMean_def, h3, hq, plsSlope]
    by_cases h4 : ∑ i, (z n i - fpMean (z n)) ^ 2 = 0
    · have h5 : ∀ i, z n i - fpMean (z n) = 0 := fun i ↦ by
        have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).1 h4 i (Finset.mem_univ i)
        exact pow_eq_zero_iff two_ne_zero |>.1 this
      simp [h5]
    · rw [div_mul_cancel₀ _ h4, sub_self, zero_div]
  have hsub : {T | C < ‖√(n : ℝ) * (sampleSlope T (S.a n) (fun i ↦ S.z n i ()) -
      plsSlope (S.a n) fun i ↦ S.z n i ())‖} ⊆ {T | sumSq T (z n) true = 0} ∪
      {T | C < ‖(√(n : ℝ) * (armMean T (fun i ↦ (z n i - fpMean (z n)) * e n i) true -
        fpMean fun i ↦ (z n i - fpMean (z n)) * e n i) + (-1 : ℝ) •
        (√(n : ℝ) * (armMean T (z n) true - fpMean (z n)) * armMean T (e n) true)) *
        (sumSq T (fun i ↦ S.z n i ()) true / (armSet T true).card)⁻¹‖} := by
    intro T hT
    by_cases h0 : sumSq T (z n) true = 0
    · left; exact h0
    · right
      have h3 := sampleSlope_sub (S.a n) (z n) (q n) h0
      rw [Set.mem_ofPred_eq] at hT ⊢
      refine lt_of_lt_of_eq hT (congrArg _ ?_)
      change √(n : ℝ) * (sampleSlope T (S.a n) (z n) - plsSlope (S.a n) (z n)) = _
      rw [← hq, h3, horth, smul_eq_mul, div_eq_mul_inv]
      change √(n : ℝ) * ((armMean T (fun i ↦ (z n i - fpMean (z n)) * e n i) true -
        (armMean T (z n) true - fpMean (z n)) * armMean T (e n) true) * _) = _
      ring
  calc _ ≤ _ := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add
        (ENNReal.toReal_le_of_le_ofReal (half_pos hε).le h2) h1
    _ = ε := add_halves ε

/-- **Section 4.1**: the difference between the OLS estimator and the one that uses the population
slope is of order `1 / n` in probability; the errors of the sample mean of the covariate and of the
latter estimator are of order `1 / √n`. -/
theorem Conditions.bounded_ols_sub_pls (h : Conditions S p) :
    IsBoundedInProbabilityAlong S.law
        (fun (n : ℕ) T ↦ √(n : ℝ) * (armMean T (fun i ↦ S.z n i ()) true -
          fpMean fun i ↦ S.z n i ())) atTop ∧
      IsBoundedInProbabilityAlong S.law
        (fun (n : ℕ) T ↦ √(n : ℝ) * (regMean T (S.a n) (fun i ↦ S.z n i ())
          (plsSlope (S.a n) fun i ↦ S.z n i ()) - fpMean (S.a n))) atTop ∧
      IsBoundedInProbabilityAlong S.law
        (fun (n : ℕ) T ↦ (n : ℝ) * (regMean T (S.a n) (fun i ↦ S.z n i ())
            (sampleSlope T (S.a n) fun i ↦ S.z n i ()) -
          regMean T (S.a n) (fun i ↦ S.z n i ())
            (plsSlope (S.a n) fun i ↦ S.z n i ()))) atTop := by
  obtain ⟨l, hl⟩ := h.exists_isLimit
  have hvarz : ∃ K, ∀ n, popVar (fun i ↦ S.z n i ()) ≤ K := by
    obtain ⟨K, hK⟩ := (Metric.isBounded_range_of_tendsto _ (hl.cov_zz () ())).exists_norm_le
    exact ⟨K, fun n ↦ (le_abs_self _).trans (hK _ ⟨n, rfl⟩)⟩
  have hvara : ∃ K, ∀ n, popVar (S.a n) ≤ K := by
    obtain ⟨K, hK⟩ := (Metric.isBounded_range_of_tendsto _ (hl.cov_yy true true)).exists_norm_le
    exact ⟨K, fun n ↦ (le_abs_self _).trans (hK _ ⟨n, rfl⟩)⟩
  obtain ⟨Kz, hKz⟩ := hvarz
  obtain ⟨Ka, hKa⟩ := hvara
  have bz := h.bounded_armMean hKz
  have ba := h.bounded_armMean hKa
  have hq : Tendsto (fun n ↦ plsSlope (S.a n) fun i ↦ S.z n i ()) atTop
      (𝓝 ((l.szz⁻¹ *ᵥ l.s true) ())) := by
    refine (tendsto_pi_nhds.1 (hl.tendsto_popSlope true) ()).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact popSlope_unit hn _ _
  have bq := (tendstoInProbability_of_tendsto (P := S.law) hq).isBoundedInProbabilityAlong
  refine ⟨bz, ?_, ?_⟩
  · refine (ba.add ((bq.mul_real bz).const_smul (-1 : ℝ))).mono (.of_forall fun n ↦
      .of_forall fun T ↦ le_of_eq (congrArg _ ?_))
    simp only [regMean, smul_eq_mul]
    ring
  · refine ((h.bounded_slope_error.mul_real bz).const_smul (-1 : ℝ)).mono (.of_forall fun n ↦
      .of_forall fun T ↦ le_of_eq (congrArg _ ?_))
    rw [regMean_sub, smul_eq_mul]
    have : (n : ℝ) = √(n : ℝ) * √(n : ℝ) := (Real.mul_self_sqrt (Nat.cast_nonneg n)).symm
    conv_lhs => rw [this]
    ring

/-- **Section 4.1**: the difference between the two estimators is negligible compared to
`1 / √n`. -/
theorem Conditions.tendsto_ols_sub_pls (h : Conditions S p) :
    TendstoInProbability S.law (fun (n : ℕ) T ↦ √(n : ℝ) *
      (regMean T (S.a n) (fun i ↦ S.z n i ()) (sampleSlope T (S.a n) fun i ↦ S.z n i ()) -
        regMean T (S.a n) (fun i ↦ S.z n i ()) (plsSlope (S.a n) fun i ↦ S.z n i ()))) atTop 0 := by
  have h1 : Tendsto (fun n : ℕ ↦ (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have h2 := h.bounded_ols_sub_pls.2.2.smul_tendstoInProbability_zero
    (tendstoInProbability_of_tendsto (P := S.law) h1)
  refine tendstoInProbability_congr h2 ?_
  filter_upwards [eventually_gt_atTop 0] with n hn T
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [smul_eq_mul]
  have h3 : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 hn').ne'
  have h4 : (n : ℝ) = √(n : ℝ) * √(n : ℝ) := (Real.mul_self_sqrt hn'.le).symm
  field_simp
  rw [Real.sq_sqrt hn'.le, mul_comm]

end OneCovariate

end ExperimentLib.Lin2013
