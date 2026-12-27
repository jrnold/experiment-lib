module

public import ExperimentLib.Papers.AtheyEcklesImbens.PairsLimits
public import TauCeti.Analysis.SpecialFunctions.Erf.Series
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import PaperLib.Statistics.LinearModel.StudentTCritical
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Athey, Eckles, and Imbens (2015): how often the test of Bond et al. rejects

## Main results

* `tendsto_rejection`: in the example of Appendix A the test at level `α` rejects with probability
  tending to `P(|Z| > z / √2)`, where `P(|Z| > z) = α`.
* `rejection_bounds`: at `z = 1.96` this is between `0.165` and `0.167`, not `0.157`;
  `rejection_limit_bounds`: the same bounds with the exact critical value at level `0.05`.
* `bondPval_two`: with two pairs the p-value is always `1 / 3`.
* `bondPval_eq_one`: with effects of different signs it can be `1` at every assignment.

## References

* [athey2018exact]
-/

@[expose] public section

open Finset Filter MeasureTheory ProbabilityTheory
open Causalean.Experimentation.DesignBased Causalean.Experimentation.TwoStageInterference
open ExperimentLib.Statistics.Testing ExperimentLib.Statistics.DesignBased
open scoped Topology

namespace ExperimentLib.AtheyEcklesImbens

/-- The two-sided tail probability `P(|Z| > t)` of a standard normal variable, for `t ≥ 0`. -/
noncomputable def twoTail (t : ℝ) : ℝ := 2 * (1 - stdNormalCDF t)

lemma strictAnti_twoTail : StrictAnti twoTail := fun a b h ↦ by
  have := strictMono_stdNormalCDF h
  unfold twoTail
  linarith

lemma continuous_twoTail : Continuous twoTail :=
  continuous_const.mul (continuous_const.sub continuous_stdNormalCDF)

lemma measureReal_abs_ge {v : NNReal} (hv : v ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    (gaussianReal 0 v).real {x | t ≤ |x|} = twoTail (t / √v) := by
  have h : {x : ℝ | t ≤ |x|} = (Set.Ioo (-t) t)ᶜ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_Ioo, ← abs_lt, not_lt]
  rw [h, probReal_compl_eq_one_sub measurableSet_Ioo,
    measureReal_gaussianReal_eq_stdNormalCDF_sub 0 hv (by linarith) subset_rfl
      Set.Ioo_subset_Icc_self, twoTail, sub_zero, sub_zero, neg_div, stdNormalCDF_neg]
  ring

/-- Two-sided tail probabilities converge uniformly in the threshold. -/
theorem tendsto_tail_sub {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {X : ∀ n, Ω n → ℝ} {v : NNReal} (hv : v ≠ 0)
    (h : TendstoInDistribution X atTop (id : ℝ → ℝ) P (gaussianReal 0 v)) {t : ℕ → ℝ}
    (ht : ∀ n, 0 ≤ t n) :
    Tendsto (fun n ↦ (P n).real {ω | t n ≤ |X n ω|} - twoTail (t n / √v)) atTop (𝓝 0) := by
  have h1 := h.continuous_comp (g := fun x : ℝ ↦ -|x|) (by fun_prop)
  have hmeas : Measurable fun x : ℝ ↦ -|x| := by fun_prop
  have hna : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal hv
  have hnull : NullSingletonClass ((gaussianReal 0 v).map ((fun x : ℝ ↦ -|x|) ∘ id)) := by
    refine ⟨fun y ↦ ?_⟩
    rw [Measure.map_apply (by fun_prop) (measurableSet_singleton y)]
    refine measure_mono_null (t := {-y, y}) (fun x hx ↦ ?_) ?_
    · simp only [Function.comp_apply, id, Set.mem_preimage, Set.mem_singleton_iff] at hx
      rcases abs_choice x with h' | h' <;> rw [h'] at hx
      · exact Or.inl (by linarith)
      · exact Or.inr (by simpa using hx)
    · exact (Set.toFinite _).measure_zero _
  have h2 := (tendstoInDistribution_iff_tendsto_sSup_abs_measureReal_le_sub
    h1.forall_aemeasurable h1.aemeasurable_limit).1 h1
  refine squeeze_zero_norm (fun n ↦ ?_) h2
  have e1 : {ω | t n ≤ |X n ω|} = {ω | ((fun x : ℝ ↦ -|x|) ∘ X n) ω ≤ -t n} := by
    ext ω
    simp
  have e2 : {x : ℝ | t n ≤ |x|} = {x | ((fun x : ℝ ↦ -|x|) ∘ id) x ≤ -t n} := by
    ext x
    simp
  rw [← measureReal_abs_ge hv (ht n), e1, e2, Real.norm_eq_abs]
  exact le_csSup (bddAbove_range_abs_measureReal_le_sub _ _ _ _) ⟨-t n, rfl⟩

/-- The number of assignments with half of the units treated is positive. -/
lemma exists_half (n : ℕ) : ∃ w : Fin n × Bool → Bool, treated w = n := by
  refine ⟨fun i ↦ i.2, ?_⟩
  have h := treated_eq (κ := Fin n) fun i ↦ i.2
  simpa [both, mixed] using h

lemma pr_eq_real {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (D : FiniteDesign Ω) (A : Ω → Prop) [DecidablePred A] : D.Pr A = D.toMeasure.real {w | A w} :=
  (D.toMeasure_real_setOf A).symm

/-- The critical value of the two-sided test at level `α`. -/
lemma twoTail_normalCritical {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    twoTail (normalCritical α) = α := by
  have h := measureReal_normalCritical_lt_abs hα
  have h' : (gaussianReal 0 1).real {x | normalCritical α < |x|} =
      (gaussianReal 0 1).real {x | normalCritical α ≤ |x|} := by
    have hna : NullSingletonClass (gaussianReal 0 1) :=
      nullSingletonClass_gaussianReal one_ne_zero
    refine measureReal_congr ?_
    have h0 : ∀ᵐ x ∂gaussianReal 0 1, x ∉ ({-normalCritical α, normalCritical α} : Set ℝ) :=
      measure_eq_zero_iff_ae_notMem.1 ((Set.toFinite _).measure_zero _)
    filter_upwards [h0] with x hx
    refine ⟨fun h ↦ h.le, fun h ↦ lt_of_le_of_ne h fun h' ↦ hx ?_⟩
    rcases abs_choice x with h'' | h'' <;> rw [h''] at h'
    · exact Or.inr h'.symm
    · exact Or.inl (by linarith)
  rw [h', measureReal_abs_ge one_ne_zero (normalCritical_pos hα).le] at h
  simpa using h

/-- **Appendix A**: the probability that the test of Bond et al. at level `α` rejects, though there
are no spillovers, tends to `P(|Z| > z / √2)`, where `z` is the critical value,
`P(|Z| > z) = α`. -/
theorem tendsto_rejection {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n ↦ (pairDesign (Fin n)).toMeasure.real
      {w | bondPval (Fin n) w (exOutcome w) ≤ α}) atTop (𝓝 (twoTail (normalCritical α / √2))) := by
  classical
  have hz := normalCritical_pos hα
  have hzα := twoTail_normalCritical hα
  have hs2 : (0 : ℝ) < √2 := by positivity
  let S : ∀ n : ℕ, (Fin n × Bool → Bool) → ℝ :=
    fun n w ↦ |√(n : ℝ) * bond (pairGraph (Fin n)) w (exOutcome w)|
  let p : ∀ n : ℕ, (Fin n × Bool → Bool) → ℝ := fun n w ↦ bondPval (Fin n) w (exOutcome w)
  have hv2 : (1 / 2 : NNReal) ≠ 0 := by norm_num
  have hroot : ∀ t : ℝ, t / √((1 / 2 : NNReal) : ℝ) = √2 * t := fun t ↦ by
    have : (((1 / 2 : NNReal) : NNReal) : ℝ) = 2⁻¹ := by norm_num
    rw [this, Real.sqrt_inv, div_inv_eq_mul, mul_comm]
  -- the p-value is uniformly close to a function of the statistic
  have hex : ∀ n, ∃ w : Fin n × Bool → Bool, treated w = n ∧ ∀ w', treated w' = n →
      |p n w' - twoTail (√2 * S n w')| ≤ |p n w - twoTail (√2 * S n w)| := by
    intro n
    obtain ⟨w₀, hw₀⟩ := exists_half n
    obtain ⟨w, hw, hmax⟩ := exists_max_image ({w | treated w = n} : Finset (Fin n × Bool → Bool))
      (fun w ↦ |p n w - twoTail (√2 * S n w)|) ⟨w₀, by simpa using hw₀⟩
    exact ⟨w, by simpa using hw, fun w' hw' ↦ hmax w' (by simpa using hw')⟩
  choose w hw hmax using hex
  have he : Tendsto (fun n ↦ |p n (w n) - twoTail (√2 * S n (w n))|) atTop (𝓝 0) := by
    have h := (tendsto_tail_sub hv2 (tendstoInDistribution_perm w hw)
      (t := fun n ↦ S n (w n)) fun n ↦ abs_nonneg _).abs
    rw [abs_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
    rw [hroot]
    congr 2
    change _ = (pairDesign (Fin n)).Pr _
    rw [pr_eq_real]
    congr 1
    ext w'
    simp only [S, abs_mul, abs_of_pos hs, Set.mem_ofPred_eq, mul_le_mul_iff_right₀ hs]
  -- tails of the statistic
  have hT : ∀ t : ℝ, 0 ≤ t → Tendsto (fun n ↦ (pairDesign (Fin n)).toMeasure.real
      {w | t ≤ S n w}) atTop (𝓝 (twoTail t)) := by
    intro t ht
    have h := tendsto_tail_sub one_ne_zero tendstoInDistribution_bond (t := fun _ ↦ t) fun _ ↦ ht
    simp only [NNReal.coe_one, Real.sqrt_one, div_one] at h
    have h' := h.add_const (twoTail t)
    simp only [sub_add_cancel, zero_add] at h'
    exact h'
  set t₀ : ℝ := normalCritical α / √2 with ht₀
  have ht₀pos : 0 < t₀ := by positivity
  have hαt : α = twoTail (√2 * t₀) := by
    rw [ht₀, mul_div_cancel₀ _ hs2.ne', hzα]
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · -- lower bound
    obtain ⟨t, ht, hta⟩ : ∃ t, t₀ < t ∧ a < twoTail t := by
      have h := (continuous_twoTail.tendsto t₀).eventually_const_lt ha
      obtain ⟨t, h1, h2⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin : Set.Ioi t₀ ∈ 𝓝[>] t₀)).exists
      exact ⟨t, h2, h1⟩
    have hlt : twoTail (√2 * t) < α := by
      rw [hαt]
      exact strictAnti_twoTail (mul_lt_mul_of_pos_left ht hs2)
    filter_upwards [(hT t (ht₀pos.trans ht).le).eventually_const_lt hta,
      he.eventually_lt_const (sub_pos.2 hlt)] with n h1 h2
    refine h1.trans_le (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
    filter_upwards [ae_toMeasure_pairDesign] with w' hw' (h3 : t ≤ S n w')
    rw [Fintype.card_fin] at hw'
    change p n w' ≤ α
    have h4 := (le_abs_self _).trans (hmax n w' hw')
    have h5 := strictAnti_twoTail.antitone (mul_le_mul_of_nonneg_left h3 hs2.le)
    linarith
  · -- upper bound
    obtain ⟨t, ht, ht', htb⟩ : ∃ t, t < t₀ ∧ 0 < t ∧ twoTail t < b := by
      have h := (continuous_twoTail.tendsto t₀).eventually_lt_const hb
      have h' := eventually_gt_nhds ht₀pos
      obtain ⟨t, h1, h2⟩ := (((h.and h').filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin : Set.Iio t₀ ∈ 𝓝[<] t₀)).exists
      exact ⟨t, h2, h1.2, h1.1⟩
    have hlt : α < twoTail (√2 * t) := by
      rw [hαt]
      exact strictAnti_twoTail (mul_lt_mul_of_pos_left ht hs2)
    filter_upwards [(hT t ht'.le).eventually_lt_const htb,
      he.eventually_lt_const (sub_pos.2 hlt)] with n h1 h2
    refine lt_of_le_of_lt (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) h1
    filter_upwards [ae_toMeasure_pairDesign] with w' hw' (h3 : p n w' ≤ α)
    rw [Fintype.card_fin] at hw'
    by_contra h6
    have h4 := (neg_abs_le _).trans' (neg_le_neg (hmax n w' hw'))
    have h5 := strictAnti_twoTail (mul_lt_mul_of_pos_left (not_le.1 h6) hs2)
    linarith

/-- The test rejects too often in the limit, at every level. -/
theorem lt_rejection_limit {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    α < twoTail (normalCritical α / √2) := by
  have hz := normalCritical_pos hα
  refine (twoTail_normalCritical hα).symm.trans_lt (strictAnti_twoTail ?_)
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [Real.one_lt_sqrt_two]

lemma twoTail_eq_erf (x : ℝ) : twoTail x = 1 - TauCeti.Real.erf (x / √2) := by
  have h := TauCeti.Probability.one_sub_cdf_gaussianReal_eq_erfc x
  rw [TauCeti.Real.erfc_def] at h
  unfold twoTail
  rw [stdNormalCDF_def]
  linarith

lemma twoTail_bounds {x : ℝ} (h1 : 1.385 < x) (h2 : x < 1.387) :
    0.165 < twoTail x ∧ twoTail x < 0.167 := by
  have hs : (2.5066 : ℝ) < √(2 * Real.pi) := by
    rw [Real.lt_sqrt (by norm_num)]
    nlinarith [Real.pi_gt_d20]
  have hs' : √(2 * Real.pi) < 2.5067 := by
    rw [Real.sqrt_lt' (by norm_num)]
    nlinarith [Real.pi_lt_d20]
  have hsq : ∀ x : ℝ, (x / √2) ^ 2 = x ^ 2 / 2 := fun x ↦ by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
  have hc : ∀ x : ℝ, 2 * (x / √2) / √Real.pi = 2 * x / √(2 * Real.pi) := fun x ↦ by
    rw [Real.sqrt_mul (by norm_num)]
    field_simp
  constructor
  · refine lt_trans ?_ (strictAnti_twoTail h2)
    have h := TauCeti.Real.erf_le_mul_sum_range_two_mul_add_one (x := 1.387 / √2) (by positivity)
      (by rw [hsq]; norm_num) 3
    rw [hsq, hc] at h
    have hd : 2 * 1.387 / √(2 * Real.pi) < 1.10668 := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    norm_num [sum_range_succ, Nat.factorial] at h hd
    rw [twoTail_eq_erf]
    norm_num
    linarith
  · refine lt_trans (strictAnti_twoTail h1) ?_
    have h := TauCeti.Real.mul_sum_range_two_mul_le_erf (x := 1.385 / √2) (by positivity)
      (by rw [hsq]; norm_num) 3
    rw [hsq, hc] at h
    have hd : 1.10503 < 2 * 1.385 / √(2 * Real.pi) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith
    norm_num [sum_range_succ, Nat.factorial] at h hd
    rw [twoTail_eq_erf]
    norm_num
    linarith

/-- `P(|Z| > 1.96 / √2)` is between `0.165` and `0.167`. The printed value is `0.157`. -/
theorem rejection_bounds : 0.165 < twoTail (1.96 / √2) ∧ twoTail (1.96 / √2) < 0.167 := by
  have h2 : (1.4142 : ℝ) < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2' : √2 < 1.4143 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  exact twoTail_bounds (by rw [lt_div_iff₀ (by positivity)]; linarith)
    (by rw [div_lt_iff₀ (by positivity)]; linarith)

/-- At level `0.05`, with the exact critical value, the limit is also between `0.165` and
`0.167`. -/
theorem rejection_limit_bounds :
    0.165 < twoTail (normalCritical (1 / 20) / √2) ∧
      twoTail (normalCritical (1 / 20) / √2) < 0.167 := by
  have h2 : (1.4142 : ℝ) < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2' : √2 < 1.4143 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  obtain ⟨a, b⟩ := normalCritical_one_twentieth_mem_Ioo
  exact twoTail_bounds (by rw [lt_div_iff₀ (by positivity)]; linarith)
    (by rw [div_lt_iff₀ (by positivity)]; linarith)

/-! ### Two pairs -/

lemma bond_two_eq {w w' : Fin 2 × Bool → Bool} (hw : treated w = 2) (hw' : treated w' = 2) :
    bond (pairGraph (Fin 2)) w' (exOutcome w) = #{i | alter w' i = true ∧ w i = true} - 1 := by
  rw [bond_eq_meanTreatedAlter (by simpa using hw') (sum_exOutcome (by simpa using hw)),
    meanTreatedAlter]
  have e : ∑ i, ind (alter w' i) * exOutcome w i = #{i | alter w' i = true ∧ w i = true} := by
    rw [card_eq_sum_ones, sum_filter, Nat.cast_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    cases h1 : alter w' i <;> cases h2 : w i <;> simp [ind, exOutcome, h2]
  rw [e, Fintype.card_fin]
  push_cast
  ring

/-- With two pairs the p-value of Bond et al. is `1 / 3` at every assignment, so the test at level
`1 / 3` always rejects, though there are no spillovers. -/
theorem bondPval_two {w : Fin 2 × Bool → Bool} (hw : treated w = 2) :
    bondPval (Fin 2) w (exOutcome w) = 1 / 3 := by
  classical
  have hcount : ∀ w : Fin 2 × Bool → Bool, treated w = 2 →
      #{w' : Fin 2 × Bool → Bool | treated w' = 2 ∧
        |(#{i | alter w i = true ∧ w i = true} : ℤ) - 1| ≤
          |(#{i | alter w' i = true ∧ w i = true} : ℤ) - 1|} = 2 := by
    decide +kernel
  have h := hcount w hw
  rw [bondPval, pval, FiniteDesign.Pr, FiniteDesign.E]
  have e : ∀ w' : Fin 2 × Bool → Bool, (pairDesign (Fin 2)).p w' * FiniteDesign.ind
      (fun w' ↦ |bond (pairGraph (Fin 2)) w (exOutcome w)| ≤
        |bond (pairGraph (Fin 2)) w' (exOutcome w)|) w' =
      if treated w' = 2 ∧ |(#{i | alter w i = true ∧ w i = true} : ℤ) - 1| ≤
          |(#{i | alter w' i = true ∧ w i = true} : ℤ) - 1| then 1 / 6 else 0 := by
    intro w'
    rw [pairDesign_p]
    by_cases hw' : treated w' = 2
    · have hc : ((Fintype.card (Fin 2 × Bool)).choose (Fintype.card (Fin 2)) : ℝ) = 6 := by
        simp [Nat.choose]
      have hiff : |bond (pairGraph (Fin 2)) w (exOutcome w)| ≤
          |bond (pairGraph (Fin 2)) w' (exOutcome w)| ↔
          |(#{i | alter w i = true ∧ w i = true} : ℤ) - 1| ≤
            |(#{i | alter w' i = true ∧ w i = true} : ℤ) - 1| := by
        rw [bond_two_eq hw hw, bond_two_eq hw hw', ← Int.cast_le (R := ℝ)]
        push_cast
        rfl
      rw [hc]
      simp only [FiniteDesign.ind, hiff, Fintype.card_fin, hw', true_and, ite_true]
      split_ifs <;> norm_num
    · simp [hw']
  refine (sum_congr rfl fun w' _ ↦ e w').trans ?_
  rw [← sum_filter, sum_const, h]
  norm_num

/-! ### P-values that are too large -/

/-- Own effects `-2` and `0` in the first pair, and `0` and `1` in the second. -/
def eff (i : Fin 2 × Bool) : ℤ := if i = (0, false) then -2 else if i = (1, true) then 1 else 0

/-- The outcome of a treated unit is its effect, that of a control unit is `0`. -/
def effOutcome (w : Fin 2 × Bool → Bool) (i : Fin 2 × Bool) : ℤ := if w i then eff i else 0

/-- Twice the statistic with two pairs. -/
def bondInt (w : Fin 2 × Bool → Bool) (y : Fin 2 × Bool → ℤ) : ℤ :=
  ∑ i, if w (i.1, !i.2) then y i else -y i

lemma bond_eq_bondInt {w : Fin 2 × Bool → Bool} (hw : treated w = 2) (y : Fin 2 × Bool → ℤ) :
    bond (pairGraph (Fin 2)) w (fun i ↦ (y i : ℝ)) = bondInt w y / 2 := by
  have h1 : ∀ w : Fin 2 × Bool → Bool, treated w = 2 →
      (∑ i : Fin 2 × Bool, if w (i.1, !i.2) then (1 : ℤ) else 0) = 2 ∧
      (∑ i : Fin 2 × Bool, if w (i.1, !i.2) then (0 : ℤ) else 1) = 2 := by decide +kernel
  obtain ⟨a, b⟩ := h1 w hw
  have a' : ∑ i : Fin 2 × Bool, ind (w (i.1, !i.2)) = 2 := by
    rw [← Int.cast_inj (α := ℝ)] at a
    push_cast at a
    simpa [ind] using a
  have b' : ∑ i : Fin 2 × Bool, (1 - ind (w (i.1, !i.2))) = 2 := by
    rw [← Int.cast_inj (α := ℝ)] at b
    push_cast at b
    rw [← b]
    refine sum_congr rfl fun i _ ↦ ?_
    cases w (i.1, !i.2) <;> simp
  simp only [bond, pairGraph, sum_singleton]
  rw [a', b', ← sub_div, ← sum_sub_distrib, bondInt]
  push_cast
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  cases w (i.1, !i.2) <;> simp

lemma pval_pairDesign_two {S : (Fin 2 × Bool → Bool) → ℝ} {w : Fin 2 × Bool → Bool}
    {q : (Fin 2 × Bool → Bool) → Prop} [DecidablePred q]
    (h : ∀ w', treated w' = 2 → (S w ≤ S w' ↔ q w')) :
    pval (pairDesign (Fin 2)) S w = #{w' | treated w' = 2 ∧ q w'} / 6 := by
  classical
  have hc : ((Fintype.card (Fin 2 × Bool)).choose (Fintype.card (Fin 2)) : ℝ) = 6 := by
    simp [Nat.choose]
  rw [pval, FiniteDesign.Pr, FiniteDesign.E, card_eq_sum_ones, sum_filter, Nat.cast_sum, sum_div]
  refine sum_congr rfl fun w' _ ↦ ?_
  rw [pairDesign_p, hc]
  by_cases hw' : treated w' = 2
  · simp only [FiniteDesign.ind, h w' hw', Fintype.card_fin, hw', true_and, ite_true]
    split_ifs <;> norm_num
  · simp [hw']

/-- **The p-values of Bond et al. can be too large.** With two pairs, no spillovers, and own
effects of different signs, the p-value is `1` at every assignment, while the exact p-value of the
statistic, computed from the true outcomes, is `1 / 3` at some assignment. -/
theorem bondPval_eq_one :
    (fun w i ↦ (effOutcome w i : ℝ)) ∈ noSpillovers (Fin 2 × Bool) ℝ ∧
      (∀ w, treated w = 2 → bondPval (Fin 2) w (fun i ↦ (effOutcome w i : ℝ)) = 1) ∧
      ∃ w, treated w = 2 ∧ pval (pairDesign (Fin 2))
        (fun w' ↦ |bond (pairGraph (Fin 2)) w' fun i ↦ (effOutcome w' i : ℝ)|) w = 1 / 3 := by
  have habs : ∀ a b : ℤ, |(a : ℝ) / 2| ≤ |(b : ℝ) / 2| ↔ |a| ≤ |b| := fun a b ↦ by
    rw [abs_div, abs_div, div_le_div_iff_of_pos_right (by norm_num), ← Int.cast_abs,
      ← Int.cast_abs, Int.cast_le]
  refine ⟨fun i w w' h ↦ ?_, fun w hw ↦ ?_, fun i ↦ i = (0, false) ∨ i = (0, true), by decide, ?_⟩
  · simp only [effOutcome]
    rw [show w i = w' i from h]
  · rw [bondPval, pval_pairDesign_two (q := fun w' ↦
      |bondInt w (effOutcome w)| ≤ |bondInt w' (effOutcome w)|) fun w' hw' ↦ by
        rw [bond_eq_bondInt hw, bond_eq_bondInt hw', habs]]
    have h : ∀ w : Fin 2 × Bool → Bool, treated w = 2 → #{w' : Fin 2 × Bool → Bool |
        treated w' = 2 ∧ |bondInt w (effOutcome w)| ≤ |bondInt w' (effOutcome w)|} = 6 := by
      decide +kernel
    rw [h w hw]
    norm_num
  · rw [pval_pairDesign_two (q := fun w' ↦
      |bondInt (fun i ↦ i = (0, false) ∨ i = (0, true)) (effOutcome fun i ↦
        i = (0, false) ∨ i = (0, true))| ≤ |bondInt w' (effOutcome w')|) fun w' hw' ↦ by
        rw [bond_eq_bondInt (by decide), bond_eq_bondInt hw', habs]]
    have h : #{w' : Fin 2 × Bool → Bool | treated w' = 2 ∧
        |bondInt (fun i ↦ i = (0, false) ∨ i = (0, true)) (effOutcome fun i ↦
          i = (0, false) ∨ i = (0, true))| ≤ |bondInt w' (effOutcome w')|} = 2 := by
      decide +kernel
    rw [h]
    norm_num

end ExperimentLib.AtheyEcklesImbens
