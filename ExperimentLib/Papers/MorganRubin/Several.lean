module

public import ExperimentLib.Papers.MorganRubin.Precision
public import ExperimentLib.Papers.MorganRubin.Procedure

/-!
# Morgan and Rubin (2012), Section 2.1: criteria that change from step to step

The draws are independent with the same law, and draw `s` is accepted if it satisfies `φ s`. The
final draw is the first one that is accepted.

## Main results

* `integral_final`: the mean of a function of the final draw, as a sum over the stopping step.
* `expect_final`: the estimator is unbiased for the final assignment.
* `cov_final`: with thresholds `a s` for the Mahalanobis distance, the covariances shrink by the
  average of `v_{a s}` over the stopping step.

## References

* [morgan2012rerandomization]
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory TauCeti.Probability
open Causalean.Experimentation.DesignBased

namespace ExperimentLib.MorganRubin

/-- The final draw: the first one that is accepted. -/
noncomputable def finalDraw {Ω Ω' : Type*} (φ : ℕ → Ω → Prop) (W : ℕ → Ω' → Ω) (x : Ω') : Ω :=
  W (sInf {t | φ t (W t x)}) x

lemma finalDraw_eq {Ω Ω' : Type*} {φ : ℕ → Ω → Prop} {W : ℕ → Ω' → Ω} {s : ℕ} {x : Ω'}
    (h : StopsAt φ W s x) : finalDraw φ W x = W s x := by
  have h1 : sInf {t | φ t (W t x)} = s :=
    le_antisymm (Nat.sInf_le h.2) (le_csInf ⟨s, h.2⟩ fun t ht ↦ not_lt.1 fun hlt ↦ h.1 t hlt ht)
  rw [finalDraw, h1]

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω'}
  {μ : Measure Ω} {W : ℕ → Ω' → Ω} {φ : ℕ → Ω → Prop}
  (hW : ∀ s, Measurable (W s)) (hμ : ∀ s, P.map (W s) = μ) (hind : iIndepFun W P)
  (hφ : ∀ s, MeasurableSet {w | φ s w})

include hW hφ

lemma measurableSet_stops (s : ℕ) : MeasurableSet {x | StopsAt φ W s x} := by
  have h2 : {x | StopsAt φ W s x} =
      (⋂ t ∈ Finset.range s, W t ⁻¹' {w | φ t w}ᶜ) ∩ W s ⁻¹' {w | φ s w} := by
    ext x
    simp [StopsAt]
  rw [h2]
  exact ((Finset.range s).measurableSet_biInter fun t _ ↦ hW t (hφ t).compl).inter (hW s (hφ s))

include hμ hind

lemma measure_stops (s : ℕ) {B : Set Ω} (hB : MeasurableSet B) :
    P (W s ⁻¹' B ∩ {x | StopsAt φ W s x}) =
      (∏ t ∈ Finset.range s, μ {w | φ t w}ᶜ) * μ (B ∩ {w | φ s w}) := by
  let C : ℕ → Set Ω := fun t ↦ if t < s then {w | φ t w}ᶜ else B ∩ {w | φ s w}
  have hC1 : ∀ t < s, C t = {w | φ t w}ᶜ := fun t ht ↦ ite_eq_left ht
  have hC2 : C s = B ∩ {w | φ s w} := ite_eq_right (lt_irrefl s)
  have hC : ∀ t ∈ Finset.range (s + 1), MeasurableSet (C t) := fun t _ ↦ by
    by_cases ht : t < s
    · rw [hC1 t ht]; exact (hφ t).compl
    · rw [show C t = B ∩ {w | φ s w} from ite_eq_right ht]; exact hB.inter (hφ s)
  have hset : W s ⁻¹' B ∩ {x | StopsAt φ W s x} = ⋂ t ∈ Finset.range (s + 1), W t ⁻¹' C t := by
    ext x
    simp only [Finset.range_add_one, Finset.set_biInter_insert, hC2, Set.mem_inter_iff,
      Set.mem_preimage, Set.mem_ofPred_eq, StopsAt, Set.mem_iInter, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h3⟩, fun t ht ↦ by rw [hC1 t ht]; exact h2 t ht⟩
    · rintro ⟨⟨h1, h3⟩, h2⟩
      exact ⟨h1, fun t ht ↦ by have := h2 t ht; rw [hC1 t ht] at this; exact this, h3⟩
  rw [hset, hind.measure_inter_preimage_eq_mul _ hC, Finset.prod_range_succ, hC2]
  congr 1
  · refine Finset.prod_congr rfl fun t ht ↦ ?_
    rw [hC1 t (Finset.mem_range.1 ht), ← hμ t, Measure.map_apply (hW t) (hφ t).compl]
  · rw [← hμ s, Measure.map_apply (hW s) (hB.inter (hφ s))]

variable [IsProbabilityMeasure P]

/-- The law of the draw on the event of stopping at step `s`. -/
lemma map_stops (s : ℕ) : (P.restrict {x | StopsAt φ W s x}).map (W s) =
    P {x | StopsAt φ W s x} • μ[|{w | φ s w}] := by
  have : IsProbabilityMeasure μ := hμ 0 ▸
    (Measure.isProbabilityMeasure_map_iff (hW 0).aemeasurable).2 inferInstance
  ext B hB
  have h0 := measure_stops hW hμ hind hφ s MeasurableSet.univ
  rw [Set.preimage_univ, Set.univ_inter, Set.univ_inter] at h0
  rw [Measure.map_apply (hW s) hB, Measure.restrict_apply (hW s hB),
    measure_stops hW hμ hind hφ s hB, smul_apply, smul_eq_mul, h0,
    cond_apply (hφ s), Set.inter_comm {w | φ s w}]
  by_cases hz : μ {w | φ s w} = 0
  · rw [measure_mono_null Set.inter_subset_right hz, hz]
    simp
  · rw [mul_assoc, ← mul_assoc (μ {w | φ s w}), ENNReal.mul_inv_cancel hz (measure_ne_top _ _),
      one_mul]

/-- The mean of a function of the draw on the event of stopping at step `s`. -/
lemma integral_stops (s : ℕ) {F : Ω → ℝ} (hF : Measurable F) :
    ∫ x in {x | StopsAt φ W s x}, F (W s x) ∂P =
      P.real {x | StopsAt φ W s x} * ∫ w, F w ∂μ[|{w | φ s w}] := by
  rw [← integral_map (hW s).aemeasurable hF.aestronglyMeasurable, map_stops hW hμ hind hφ,
    integral_smul_measure, smul_eq_mul, measureReal_def]

/-- **Section 2.1, several criteria**: the mean of a function of the final draw is the average, over
the step at which the procedure stops, of its means given acceptance. -/
theorem integral_final (hstop : ∀ᵐ x ∂P, ∃ s, StopsAt φ W s x) {F : Ω → ℝ} (hF : Measurable F)
    (hFi : Integrable F μ) {C : ℝ} (hC : ∀ s, ∫ w, |F w| ∂μ[|{w | φ s w}] ≤ C) :
    HasSum (fun s ↦ P.real {x | StopsAt φ W s x} * ∫ w, F w ∂μ[|{w | φ s w}])
      (∫ x, F (finalDraw φ W x) ∂P) := by
  have hm := measurableSet_stops hW hφ
  have hd : Pairwise (Function.onFun Disjoint fun s ↦ {x | StopsAt φ W s x}) := fun s t hst ↦
    Set.disjoint_left.2 fun x hs ht ↦ hst (StopsAt.unique hs ht)
  have hU : ∀ᵐ x ∂P, x ∈ ⋃ s, {x | StopsAt φ W s x} := hstop.mono fun x hx ↦ Set.mem_iUnion.2 hx
  have heq : ∀ s, Set.EqOn (fun x ↦ F (finalDraw φ W x)) (fun x ↦ F (W s x))
      {x | StopsAt φ W s x} := fun s x hx ↦ congrArg F (finalDraw_eq hx)
  have hi : ∀ s, IntegrableOn (fun x ↦ F (finalDraw φ W x)) {x | StopsAt φ W s x} P := fun s ↦ by
    refine IntegrableOn.congr_fun ?_ (heq s).symm (hm s)
    have h1 : Integrable F (P.map (W s)) := by rw [hμ s]; exact hFi
    exact (h1.comp_measurable (hW s)).integrableOn
  have hsum : Summable fun s ↦ P.real {x | StopsAt φ W s x} :=
    ENNReal.summable_toReal (by rw [← measure_iUnion hd hm]; exact measure_ne_top _ _)
  have hn : Summable fun s ↦ ∫ x in {x | StopsAt φ W s x}, ‖F (finalDraw φ W x)‖ ∂P := by
    refine Summable.of_nonneg_of_le (fun s ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun s ↦ ?_)
      (hsum.mul_right C)
    rw [setIntegral_congr_fun (g := fun x ↦ |F (W s x)|) (hm s) fun x hx ↦
      congrArg norm (heq s hx), integral_stops hW hμ hind hφ s (F := fun w ↦ |F w|)
        (continuous_abs.measurable.comp hF)]
    exact mul_le_mul_of_nonneg_left (hC s) measureReal_nonneg
  have h := hasSum_integral_iUnion hm hd (integrableOn_iUnion_of_summable_integral_norm hi hn)
  rw [Measure.restrict_eq_self_of_ae_mem hU] at h
  convert h using 2 with s
  rw [setIntegral_congr_fun (hm s) (heq s), integral_stops hW hμ hind hφ s hF]

omit hW hφ hμ hind [MeasurableSpace Ω] [IsProbabilityMeasure P]

/-- **Section 2.1, several criteria**, for Theorem 2.1: the estimator is unbiased for the final
assignment when the criterion depends on the step. A draw may carry a random choice of the criterion
besides the assignment `a w`: `e` exchanges the groups and keeps the choice. -/
theorem expect_final {Ω Ω' : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [MeasurableSpace Ω'] {P : Measure Ω'} [IsProbabilityMeasure P] {D : FiniteDesign Ω}
    {W : ℕ → Ω' → Ω} {ι : Type*} [Fintype ι] (hW : ∀ s, Measurable (W s))
    (hD : ∀ s, P.map (W s) = D.toMeasure) (hind : iIndepFun W P) (φ : ℕ → Ω → Prop)
    (hstop : ∀ᵐ x ∂P, ∃ s, StopsAt φ W s x) (a : Ω → ι → Bool) (e : Ω ≃ Ω)
    (ha : ∀ w, a (e w) = creCompl (a w)) (he : ∀ w, D.p (e w) = D.p w)
    (hsize : ∀ w, D.p w ≠ 0 → EqualGroups (a w)) (hφ : ∀ s w, φ s (e w) ↔ φ s w)
    (y1 y0 : ι → ℝ) :
    ∫ x, effectHat y1 y0 (a (finalDraw φ W x)) ∂P = ate y1 y0 := by
  classical
  have hm : ∀ s, MeasurableSet {x | StopsAt φ W s x} := measurableSet_stopsAt hW φ
  have hd : Pairwise (Function.onFun Disjoint fun s ↦ {x | StopsAt φ W s x}) := fun s t hst ↦
    Set.disjoint_left.2 fun x hs ht ↦ hst (StopsAt.unique hs ht)
  have hU : ∀ᵐ x ∂P, x ∈ ⋃ s, {x | StopsAt φ W s x} := hstop.mono fun x hx ↦ Set.mem_iUnion.2 hx
  have hF : Measurable fun w : Ω ↦ effectHat y1 y0 (a w) := measurable_of_finite _
  have hμ : IsProbabilityMeasure D.toMeasure := hD 0 ▸
    (Measure.isProbabilityMeasure_map_iff (hW 0).aemeasurable).2 inferInstance
  have hC : ∀ s, ∫ w, |effectHat y1 y0 (a w)| ∂D.toMeasure[|{w | φ s w}] ≤
      ∑ w, |effectHat y1 y0 (a w)| := fun s ↦ by
    have hb : ∀ w, |effectHat y1 y0 (a w)| ≤ ∑ w, |effectHat y1 y0 (a w)| := fun w ↦
      Finset.single_le_sum (f := fun w ↦ |effectHat y1 y0 (a w)|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ w)
    have h0 : 0 ≤ ∑ w, |effectHat y1 y0 (a w)| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    calc _ ≤ ∫ _w, ∑ w, |effectHat y1 y0 (a w)| ∂D.toMeasure[|{w | φ s w}] :=
          integral_mono .of_finite (integrable_const _) hb
      _ ≤ _ := by
          rw [integral_const, smul_eq_mul]
          exact mul_le_of_le_one_left h0 measureReal_le_one
  have h := integral_final hW hD hind (fun s ↦ (Set.toFinite _).measurableSet) hstop hF .of_finite
    hC
  have hs : ∀ s, P.real {x | StopsAt φ W s x} *
      ∫ w, effectHat y1 y0 (a w) ∂D.toMeasure[|{w | φ s w}] =
        P.real {x | StopsAt φ W s x} * ate y1 y0 := fun s ↦ by
    rw [← integral_stops hW hD hind (fun s ↦ (Set.toFinite _).measurableSet) s hF]
    exact expect_several_criteria hW hD hind φ a e ha he hsize hφ y1 y0 s
  simp only [hs] at h
  have h1 : HasSum (fun s ↦ P.real {x | StopsAt φ W s x}) 1 := by
    have h2 := hasSum_integral_iUnion hm hd (integrable_const (1 : ℝ) (μ := P)).integrableOn
    rw [Measure.restrict_eq_self_of_ae_mem hU] at h2
    simpa using h2
  simpa using h.unique (h1.mul_right (ate y1 y0))

/-- **Section 2.1, several criteria**, for Theorem 3.1: the draws of the difference in the covariate
means are independent and normal, and draw `s` is accepted when `M ≤ a s`. For the final draw the
means are zero, and the covariance matrix is the one before rerandomization times the average of
`v_{a s}`, weighted by the probability that the procedure stops at step `s`. -/
theorem cov_final {κ Ω' : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ] [MeasurableSpace Ω']
    {P : Measure Ω'} [IsProbabilityMeasure P] {S : Matrix κ κ ℝ} (hS : S.PosDef)
    {X : ℕ → Ω' → EuclideanSpace ℝ κ} (hX : ∀ s, Measurable (X s))
    (hlaw : ∀ s, P.map (X s) = multivariateGaussian 0 S) (hind : iIndepFun X P) {a : ℕ → ℝ}
    (ha : ∀ s, 0 < a s)
    (hstop : ∀ᵐ x ∂P, ∃ s, StopsAt (fun s d ↦ mahalanobisForm S d ≤ a s) X s x) (i j : κ) :
    ∫ x, finalDraw (fun s d ↦ mahalanobisForm S d ≤ a s) X x i ∂P = 0 ∧
      cov[fun x ↦ finalDraw (fun s d ↦ mahalanobisForm S d ≤ a s) X x i,
          fun x ↦ finalDraw (fun s d ↦ mahalanobisForm S d ≤ a s) X x j; P] =
        (∑' s, P.real {x | StopsAt (fun s d ↦ mahalanobisForm S d ≤ a s) X s x} *
          varFactor (Fintype.card κ) (a s)) * cov[fun x ↦ X 0 x i, fun x ↦ X 0 x j; P] := by
  set μ := multivariateGaussian 0 S with hμ
  have hid : HasLaw (id : EuclideanSpace ℝ κ → _) (multivariateGaussian 0 S) μ :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hφ : ∀ s, MeasurableSet {d : EuclideanSpace ℝ κ | mahalanobisForm S d ≤ a s} := fun s ↦
    measurableSet_matrixQuadForm_le S⁻¹ (a s)
  have hmean : ∀ s k, ∫ d, d k ∂μ[|{d | mahalanobisForm S d ≤ a s}] = 0 := fun s k ↦
    mean_coordinates hid hS (a s) k
  have hsec : ∀ s k l, ∫ d, d k * d l ∂μ[|{d | mahalanobisForm S d ≤ a s}] =
      varFactor (Fintype.card κ) (a s) * cov[fun d ↦ d k, fun d ↦ d l; μ] := fun s k l ↦ by
    have h := cov_coordinates hid hS (a s) k l
    rw [covariance] at h
    simp only [mean_coordinates hid hS, sub_zero] at h
    exact h
  have hL : ∀ k, MemLp (fun d : EuclideanSpace ℝ κ ↦ d k) 2 μ := fun k ↦
    IsGaussian.memLp_dual μ (EuclideanSpace.proj (𝕜 := ℝ) k) 2 (by simp)
  have hne : ∀ s, μ {d | mahalanobisForm S d ≤ a s} ≠ 0 := fun s ↦ accept_ne_zero hid hS (ha s)
  have hsq : ∀ s k, ∫ d, d k * d k ∂μ[|{d | mahalanobisForm S d ≤ a s}] ≤
      Var[fun d ↦ d k; μ] := fun s k ↦ by
    rw [hsec, covariance_self (hL k).aemeasurable]
    exact mul_le_of_le_one_left (variance_nonneg _ _) (varFactor_mem Fintype.card_pos (ha s)).2.le
  have hLc : ∀ s k, MemLp (fun d : EuclideanSpace ℝ κ ↦ d k) 2
      μ[|{d | mahalanobisForm S d ≤ a s}] := fun s k ↦ memLp_cond (hL k) (hne s)
  have h1 : ∀ k, ∫ x, finalDraw (fun s d ↦ mahalanobisForm S d ≤ a s) X x k ∂P = 0 := fun k ↦ by
    have h := integral_final hX hlaw hind hφ hstop (F := fun d ↦ d k) (by fun_prop)
      ((hL k).integrable one_le_two) (C := 1 + Var[fun d ↦ d k; μ]) fun s ↦ ?_
    · simp only [hmean, mul_zero] at h
      exact h.unique hasSum_zero
    · have := cond_isProbabilityMeasure (hne s)
      have hi : Integrable (fun d : EuclideanSpace ℝ κ ↦ d k * d k)
          μ[|{d | mahalanobisForm S d ≤ a s}] := (hLc s k).integrable_mul (hLc s k)
      calc _ ≤ ∫ d, (1 + d k * d k) ∂μ[|{d | mahalanobisForm S d ≤ a s}] := by
            refine integral_mono ((hLc s k).integrable one_le_two).abs
              ((integrable_const 1).add hi) fun d ↦ ?_
            beta_reduce
            nlinarith [sq_nonneg (|d k| - 1), sq_abs (d k)]
        _ ≤ _ := by
            rw [integral_add (integrable_const 1) hi, integral_const, probReal_univ, one_smul]
            linarith [hsq s k]
  refine ⟨h1 i, ?_⟩
  have h := integral_final hX hlaw hind hφ hstop (F := fun d ↦ d i * d j) (by fun_prop)
    ((hL i).integrable_mul (hL j)) (C := Var[fun d ↦ d i; μ] + Var[fun d ↦ d j; μ]) fun s ↦ ?_
  · rw [covariance]
    simp only [h1, sub_zero]
    simp only [hsec, ← mul_assoc] at h
    have h2 : cov[fun x ↦ X 0 x i, fun x ↦ X 0 x j; P] = cov[fun d ↦ d i, fun d ↦ d j; μ] := by
      rw [← hlaw 0, covariance_map (by fun_prop) (by fun_prop) (hX 0).aemeasurable]
      rfl
    rw [h2, ← h.tsum_eq, tsum_mul_right]
  · have hi : Integrable (fun d : EuclideanSpace ℝ κ ↦ d i * d i)
        μ[|{d | mahalanobisForm S d ≤ a s}] := (hLc s i).integrable_mul (hLc s i)
    have hj : Integrable (fun d : EuclideanSpace ℝ κ ↦ d j * d j)
        μ[|{d | mahalanobisForm S d ≤ a s}] := (hLc s j).integrable_mul (hLc s j)
    calc _ ≤ ∫ d, (d i * d i + d j * d j) ∂μ[|{d | mahalanobisForm S d ≤ a s}] := by
          refine integral_mono ((hLc s i).integrable_mul (hLc s j)).abs (hi.add hj) fun d ↦ ?_
          beta_reduce
          rw [abs_mul]
          nlinarith [sq_nonneg (|d i| - |d j|), sq_abs (d i), sq_abs (d j),
            mul_nonneg (abs_nonneg (d i)) (abs_nonneg (d j))]
      _ ≤ _ := by
          rw [integral_add hi hj]
          exact add_le_add (hsq s i) (hsq s j)

/-- With one criterion that has a positive probability the procedure stops. -/
theorem stops_ae {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω'}
    [IsProbabilityMeasure P] {μ : Measure Ω} {W : ℕ → Ω' → Ω} {φ : Ω → Prop}
    (hW : ∀ s, Measurable (W s)) (hμ : ∀ s, P.map (W s) = μ) (hind : iIndepFun W P)
    (hφ : MeasurableSet {w | φ w}) (h0 : μ {w | φ w} ≠ 0) :
    ∀ᵐ x ∂P, ∃ s, StopsAt (fun _ ↦ φ) W s x := by
  classical
  have : IsProbabilityMeasure μ := hμ 0 ▸
    (Measure.isProbabilityMeasure_map_iff (hW 0).aemeasurable).2 inferInstance
  have hlt : μ {w | φ w}ᶜ < 1 := by
    rw [prob_compl_eq_one_sub hφ]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero h0
  have hle : ∀ n : ℕ, P {x | ¬ ∃ s, StopsAt (fun _ ↦ φ) W s x} ≤ μ {w | φ w}ᶜ ^ n := fun n ↦ by
    have h1 := hind.measure_inter_preimage_eq_mul (Finset.range n)
      (sets := fun _ ↦ {w | φ w}ᶜ) fun _ _ ↦ hφ.compl
    have h2 : ∀ t, P (W t ⁻¹' {w | φ w}ᶜ) = μ {w | φ w}ᶜ := fun t ↦ by
      rw [← hμ t, Measure.map_apply (hW t) hφ.compl]
    simp only [h2, Finset.prod_const, Finset.card_range] at h1
    rw [← h1]
    refine measure_mono fun x hx ↦ Set.mem_iInter₂.2 fun t _ ht ↦ hx ?_
    have hex : ∃ t, φ (W t x) := ⟨t, ht⟩
    exact ⟨Nat.find hex, fun s hs ↦ Nat.find_min hex hs, Nat.find_spec hex⟩
  exact le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt) hle)
    zero_le

end ExperimentLib.MorganRubin
