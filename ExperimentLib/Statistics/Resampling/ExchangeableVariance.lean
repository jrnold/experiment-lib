module

public import ExperimentLib.Statistics.Asymptotics.InProbability
public import ExperimentLib.Statistics.Resampling.ConditionalSlutsky
public import ExperimentLib.Statistics.Resampling.ExchangeableCLT

/-!
# Second moments of exchangeable bootstrap sums

Given the data, the bootstrap sum `t^(-1/2) ∑ (W τ - 1) x τ` has a second moment of at most twice
the variance of a weight times the average of `x τ ^ 2`. So the sum vanishes in probability when
the average of the squares does. This replaces the bootstrap stochastic equicontinuity lemma of
Wellner and Zhan when the function to be averaged is fixed given the data.

## Main results

* `IsExchangeableWeights.integral_weightedSum_sq_le`: the second moment.
* `HasUniformWeightMoment.exists_integral_sq_le`: the variance of a weight is bounded.
* `IsExchangeableWeights.tendstoInMeasure_weightedSum`: sums of small terms vanish.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal

namespace ExperimentLib.Statistics.Resampling

variable {Q : ∀ t : ℕ, Measure (Fin t → ℝ)} {c p : ℝ}

/-- [Weights with a moment of an order above two](hyp:hp,hW) [are square integrable, and the second
moment of `W - 1` is bounded in terms of that moment](goal). -/
theorem integrable_sq_of_moment {t : ℕ} [IsProbabilityMeasure (Q t)] (hp : 2 < p) {C : ℝ}
    {τ : Fin t} (hW : ∫⁻ w, ENNReal.ofReal (|w τ| ^ p) ∂Q t ≤ ENNReal.ofReal C) :
    MemLp (fun w : Fin t → ℝ => w τ - 1) 2 (Q t) ∧ ∫ w, (w τ - 1) ^ 2 ∂Q t ≤ 4 + 2 * |C| := by
  have hm : Measurable fun w : Fin t → ℝ => w τ - 1 := (measurable_pi_apply τ).sub_const 1
  have habs₀ : Measurable fun w : Fin t → ℝ => |w τ| :=
    continuous_abs.measurable.comp (measurable_pi_apply τ)
  have habs : Measurable fun w : Fin t → ℝ => |w τ| ^ p := habs₀.pow_const p
  have h1 : Integrable (fun w : Fin t → ℝ => |w τ| ^ p) (Q t) := by
    refine ⟨habs.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun w => by positivity)]
    exact hW.trans_lt ENNReal.ofReal_lt_top
  have h2 : ∀ w : Fin t → ℝ, (w τ - 1) ^ 2 ≤ 4 + 2 * |w τ| ^ p := fun w => by
    have h3 : |w τ| ^ 2 ≤ 1 + |w τ| ^ p := by
      rcases le_total |w τ| 1 with h | h
      · have : 0 ≤ |w τ| ^ p := by positivity
        nlinarith [abs_nonneg (w τ)]
      · have := Real.rpow_le_rpow_of_exponent_le h hp.le
        rw [Real.rpow_two] at this
        linarith
    rw [sq_abs] at h3
    nlinarith [sq_nonneg (w τ + 1)]
  have h3 : Integrable (fun w : Fin t → ℝ => 4 + 2 * |w τ| ^ p) (Q t) :=
    (integrable_const _).add (h1.const_mul 2)
  have h4 : Integrable (fun w : Fin t → ℝ => (w τ - 1) ^ 2) (Q t) :=
    h3.mono' (hm.pow_const 2).aestronglyMeasurable (.of_forall fun w => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact h2 w)
  refine ⟨(memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr h4,
    (integral_mono h4 h3 h2).trans ?_⟩
  rw [integral_add (integrable_const _) (h1.const_mul 2), integral_const_mul]
  have h5 : ∫ w, |w τ| ^ p ∂Q t ≤ |C| := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun w => by positivity)
      habs.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (abs_nonneg C)
      (hW.trans (ENNReal.ofReal_le_ofReal (le_abs_self C)))
  simp only [integral_const, probReal_univ, one_smul]
  linarith

/-- **The conditional second moment.** Let [the weights be exchangeable](hyp:h) with [square
integrable coordinates](hyp:hL), and let [`v` bound the second moment of `W - 1`](hyp:hv). For fixed
data [the bootstrap sum is square integrable, with a second moment of at most `2 v` times the
average of `x τ ^ 2`](goal). -/
theorem IsExchangeableWeights.integral_weightedSum_sq_le (h : IsExchangeableWeights Q c) {t : ℕ}
    (hL : ∀ τ, MemLp (fun w : Fin t → ℝ => w τ - 1) 2 (Q t)) {v : ℝ}
    (hv : ∀ τ, ∫ w, (w τ - 1) ^ 2 ∂Q t ≤ v) (x : Fin t → ℝ) :
    Integrable (fun w => weightedSum w x ^ 2) (Q t) ∧
      ∫ w, weightedSum w x ^ 2 ∂Q t ≤ 2 * v * ((t : ℝ)⁻¹ * ∑ τ, x τ ^ 2) := by
  classical
  have := h.prob t
  have hi : ∀ i j, Integrable (fun w : Fin t → ℝ => (w i - 1) * (w j - 1)) (Q t) := fun i j =>
    (hL i).integrable_mul (hL j)
  set a : Fin t → Fin t → ℝ := fun i j => ∫ w, (w i - 1) * (w j - 1) ∂Q t with ha
  -- exchangeability
  have hsymm : ∀ (σ : Equiv.Perm (Fin t)) i j, a (σ i) (σ j) = a i j := fun σ i j => by
    have hσ : Measurable fun w : Fin t → ℝ => w ∘ σ := by unfold Function.comp; fun_prop
    simp only [ha]
    conv_rhs => rw [← h.exchangeable t σ]
    rw [integral_map hσ.aemeasurable (by fun_prop : Measurable fun w : Fin t → ℝ =>
      (w i - 1) * (w j - 1)).aestronglyMeasurable]
    rfl
  -- the rows sum to zero
  have hrow : ∀ i, ∑ j, a i j = 0 := fun i => by
    simp only [ha]
    rw [← integral_finsetSum _ fun j _ => hi i j]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h.sum_eq t] with w hw
    rw [← mul_sum, sum_sub_distrib, hw]
    simp
  have e1 : ∀ w : Fin t → ℝ, weightedSum w x ^ 2 =
      (t : ℝ)⁻¹ * ∑ i, ∑ j, x i * x j * ((w i - 1) * (w j - 1)) := fun w => by
    rw [weightedSum, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg t), pow_two, sum_mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have hint : Integrable (fun w : Fin t → ℝ => ∑ i, ∑ j, x i * x j * ((w i - 1) * (w j - 1)))
      (Q t) := integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (hi i j).const_mul _
  simp only [e1]
  refine ⟨hint.const_mul _, ?_⟩
  rw [integral_const_mul, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (hi i j).const_mul _]
  simp only [integral_finsetSum _ fun j _ => (hi _ j).const_mul _, integral_const_mul]
  change (t : ℝ)⁻¹ * ∑ i, ∑ j, x i * x j * a i j ≤ _
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases Nat.lt_or_ge t 2 with ht | ht
  · -- one observation: the weight is one
    have hsub : ∀ i j : Fin t, i = j := fun i j => Fin.ext (by omega)
    have h0 : ∀ i j, a i j = 0 := fun i j => by
      have := hrow i
      rwa [sum_eq_single j (fun k _ hk => absurd (hsub k j) hk) (by simp)] at this
    simp only [h0, mul_zero, sum_const_zero]
    by_cases ht0 : t = 0
    · subst ht0; simp
    · have : NeZero t := ⟨ht0⟩
      have hv0 : 0 ≤ v := (integral_nonneg fun w => sq_nonneg _).trans (hv (0 : Fin t))
      exact mul_nonneg (by linarith) (sum_nonneg fun _ _ => sq_nonneg _)
  · let i₀ : Fin t := ⟨0, by omega⟩
    let i₁ : Fin t := ⟨1, by omega⟩
    have h01 : i₀ ≠ i₁ := by simp [i₀, i₁]
    set d := a i₀ i₀ with hd
    set o := a i₀ i₁ with ho
    have hdiag : ∀ i, a i i = d := fun i => by
      have := hsymm (Equiv.swap i₀ i) i₀ i₀
      rwa [Equiv.swap_apply_left] at this
    have hoff : ∀ i j, i ≠ j → a i j = o := fun i j hij => by
      obtain ⟨σ, h1, h2⟩ : ∃ σ : Equiv.Perm (Fin t), σ i₀ = i ∧ σ i₁ = j := by
        refine ⟨(Equiv.swap i₀ i).trans (Equiv.swap (Equiv.swap i₀ i i₁) j), ?_, ?_⟩
        · rw [Equiv.trans_apply, Equiv.swap_apply_left]
          refine Equiv.swap_apply_of_ne_of_ne (fun h => h01 ?_) hij
          rw [← Equiv.swap_apply_left i₀ i] at h
          exact (Equiv.swap i₀ i).injective h
        · rw [Equiv.trans_apply, Equiv.swap_apply_left]
      rw [← h1, ← h2, hsymm]
    have hd0 : 0 ≤ d := integral_nonneg fun w => mul_self_nonneg _
    have hdv : d ≤ v := by
      refine le_trans (le_of_eq ?_) (hv i₀)
      exact integral_congr_ae (.of_forall fun w => (pow_two _).symm)
    have hsum : d + ((t : ℝ) - 1) * o = 0 := by
      have h1 := hrow i₀
      rw [← add_sum_erase _ _ (mem_univ i₀), sum_congr rfl fun j hj =>
        hoff i₀ j (ne_of_mem_erase hj).symm, sum_const, card_erase_of_mem (mem_univ _), card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one] at h1
      exact h1
    have ht' : (2 : ℝ) ≤ t := by exact_mod_cast ht
    have ho0 : o ≤ 0 := by
      by_contra hpos
      nlinarith [not_le.mp hpos]
    have hod : -o ≤ d := by nlinarith
    have e2 : ∑ i, ∑ j, x i * x j * a i j = (d - o) * ∑ i, x i ^ 2 + o * (∑ i, x i) ^ 2 := by
      have e3 : ∀ i j, x i * x j * a i j =
          x i * x j * o + if i = j then x i ^ 2 * (d - o) else 0 := fun i j => by
        split_ifs with hij
        · rw [← hij, hdiag]; ring
        · rw [hoff i j hij, add_zero]
      simp only [e3, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, ← sum_mul]
      rw [pow_two (∑ i, x i), sum_mul_sum]
      ring
    rw [e2]
    have e4 : 0 ≤ ∑ i, x i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    nlinarith [sq_nonneg (∑ i, x i), mul_nonneg (neg_nonneg.mpr ho0) (sq_nonneg (∑ i, x i)),
      mul_le_mul_of_nonneg_right (by linarith : d - o ≤ 2 * v) e4]

/-- For [exchangeable weights](hyp:h) with [moments of an order above two bounded over the sample
size](hyp:hQ,hp), [the conditional second moments of all bootstrap sums are bounded by one constant
times the average of the squared data](goal). -/
theorem IsExchangeableWeights.exists_integral_sq_le (h : IsExchangeableWeights Q c)
    (hQ : HasUniformWeightMoment Q p) (hp : 2 < p) : ∃ K, 0 < K ∧ ∀ t (x : Fin t → ℝ),
      Integrable (fun w => weightedSum w x ^ 2) (Q t) ∧
        ∫ w, weightedSum w x ^ 2 ∂Q t ≤ K * ((t : ℝ)⁻¹ * ∑ τ, x τ ^ 2) := by
  obtain ⟨C, hC⟩ := hQ
  refine ⟨2 * (4 + 2 * |C|), by positivity, fun t x => ?_⟩
  have := h.prob t
  exact h.integral_weightedSum_sq_le (fun τ => (integrable_sq_of_moment hp (hC t τ)).1)
    (fun τ => (integrable_sq_of_moment hp (hC t τ)).2) x

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem measurable_weightedSum_uncurry (t : ℕ) :
    Measurable fun q : (Fin t → ℝ) × (Fin t → ℝ) => weightedSum q.2 q.1 := by
  unfold weightedSum; fun_prop

/-- **Bootstrap sums of small terms vanish.** Let [the weights be exchangeable](hyp:h) with [moments
of an order above two bounded over the sample size](hyp:hQ,hp), and let [`x t` be functions of the
data](hyp:hx) with [averages of squares that tend to zero in probability](hyp:hsq). Then
[`t^(-1/2) ∑ (W τ - 1) x τ` tends to zero in probability under the joint law of data and
weights](goal). -/
theorem IsExchangeableWeights.tendstoInMeasure_weightedSum [IsProbabilityMeasure P]
    (h : IsExchangeableWeights Q c) (hQ : HasUniformWeightMoment Q p) (hp : 2 < p)
    {x : ∀ t, Ω → Fin t → ℝ} (hx : ∀ᶠ t in atTop, AEMeasurable (x t) P)
    (hsq : TendstoInMeasure P (fun (t : ℕ) ω => (t : ℝ)⁻¹ * ∑ τ, x t ω τ ^ 2) atTop fun _ => 0) :
    have := h.prob
    TendstoInMeasure (jointLaw P Q) (fun t q => weightedSum (q.2 t) (x t q.1)) atTop
      fun _ => 0 := by
  intro _
  obtain ⟨K, hK, hK'⟩ := h.exists_integral_sq_le hQ hp
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  have hr : TendstoInMeasure P (fun (t : ℕ) ω => K / ε ^ 2 * ((t : ℝ)⁻¹ * ∑ τ, x t ω τ ^ 2)) atTop
      fun _ => 0 := Asymptotics.tendstoInMeasure_const_mul_zero hsq _
  refine tendsto_jointLaw_of_slice (A := fun t => {q | ε ≤ dist (weightedSum q.2 (x t q.1)) 0})
    ?_ hr ?_
  · filter_upwards [hx] with t ht
    refine nullMeasurableSet_le aemeasurable_const (AEMeasurable.dist ?_ aemeasurable_const)
    exact (measurable_weightedSum_uncurry t).comp_aemeasurable
      (ht.comp_fst.prodMk measurable_snd.aemeasurable)
  · intro t ω
    obtain ⟨k1, k2⟩ := hK' t (x t ω)
    have k3 := mul_meas_ge_le_integral_of_nonneg (.of_forall fun w => sq_nonneg _) k1 (ε ^ 2)
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    refine (measureReal_mono (s₂ := {w | ε ^ 2 ≤ weightedSum w (x t ω) ^ 2})
      fun w hw => ?_).trans ?_
    · simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero] at hw ⊢
      rw [← sq_abs (weightedSum w _)]
      exact pow_le_pow_left₀ hε.le hw 2
    · rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
      exact k3.trans k2

end ExperimentLib.Statistics.Resampling
