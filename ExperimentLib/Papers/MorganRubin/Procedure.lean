module

public import ExperimentLib.Papers.MorganRubin.Unbiased
public import ExperimentLib.Statistics.DesignBased.CompleteRandomizationMass
public import ExperimentLib.Statistics.DesignBased.Designs
public import Causalean.Stat.FiniteDesign.FiniteDesignMeasure
public import PaperLib.Probability.MonteCarlo.RejectionSampling
public import TauCeti.Probability.Distributions.Geometric.Basic
public import Mathlib.Probability.Independence.Basic

/-!
# Morgan and Rubin (2012), Sections 1, 2.1, and 2.2: the rerandomization procedure

Assignments are drawn independently from the initial randomization until one is acceptable. The
criterion may change from step to step; a criterion chosen at random is covered by letting a draw
be the pair of the assignment and the choice.

## Main results

* `prob_some_imbalance`, `prob_ten_covariates`: Section 1, the chance of at least one imbalance.
* `prob_stop`: the joint distribution of the step at which the procedure stops and the assignment.
* `map_waiting`: with one criterion the number of rejected assignments is geometric, and
  `prob_accepted`: the accepted assignment has the distribution of the initial randomization given
  the criterion.
* `mean_draws`: `N` acceptable assignments take `N / p_a` draws on average.
* `expect_several_criteria`: Theorem 2.1 when the criterion depends on the step.
* `rerandomized_uniform`: from the uniform randomization, every acceptable assignment is equally
  likely. `rerandomized_uniform_crd`, `rerandomized_blocks`, `rerandomized_latin`: the classical
  designs.
* `card_assignments`: the numbers of assignments in Section 2.2.

## References

* [morgan2012rerandomization]
-/

@[expose] public section

open Finset ProbabilityTheory MeasureTheory
open Causalean.Experimentation.DesignBased Causalean.Experimentation.TwoStageInterference
open ExperimentLib.Statistics.DesignBased

namespace ExperimentLib.MorganRubin

section Imbalance

/-- **Section 1**: the chance that at least one of `k` independent tests of level `α` rejects. -/
theorem prob_some_imbalance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {A : Fin k → Set Ω} (hA : ∀ j, MeasurableSet (A j))
    (hind : iIndepSet A P) {α : ℝ} (hα : ∀ j, P.real (A j) = α) :
    P.real (⋃ j, A j) = 1 - (1 - α) ^ k := by
  have h2 : P.real (⋃ j, A j)ᶜ = (1 - α) ^ k := by
    rw [Set.compl_iUnion, measureReal_def, ((iIndepSet_iff_iIndep _ _).1 hind).meas_iInter
      fun j ↦ (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton _)).compl,
      ENNReal.toReal_prod]
    simp only [← measureReal_def, probReal_compl_eq_one_sub (hA _), hα, prod_const, card_univ,
      Fintype.card_fin]
  rw [probReal_compl_eq_one_sub (MeasurableSet.iUnion hA)] at h2
  linarith

/-- **Section 1**: with ten covariates and level `0.05` the chance is 40%, to the nearest percent.
-/
theorem prob_ten_covariates : |1 - (1 - 0.05) ^ 10 - (0.40 : ℝ)| < 0.005 := by
  rw [abs_lt]
  constructor <;> norm_num

end Imbalance

section Steps

variable {Ω Ω' : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [MeasurableSpace Ω'] {P : Measure Ω'} [IsProbabilityMeasure P]
  {D : FiniteDesign Ω} {W : ℕ → Ω' → Ω}

/-- The procedure stops at step `s` (counted from zero): the first `s` draws are rejected, and draw
`s` is acceptable. The criterion of step `t` is `φ t`. -/
def StopsAt (φ : ℕ → Ω → Prop) (W : ℕ → Ω' → Ω) (s : ℕ) (x : Ω') : Prop :=
  (∀ t < s, ¬ φ t (W t x)) ∧ φ s (W s x)

omit [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [MeasurableSpace Ω'] in
lemma StopsAt.unique {φ : ℕ → Ω → Prop} {s t : ℕ} {x : Ω'} (hs : StopsAt φ W s x)
    (ht : StopsAt φ W t x) : s = t := by
  rcases lt_trichotomy s t with h | h | h
  · exact absurd hs.2 (ht.1 s h)
  · exact h
  · exact absurd ht.2 (hs.1 t h)

omit [IsProbabilityMeasure P] in
lemma prob_draw (hW : ∀ s, Measurable (W s)) (hD : ∀ s, P.map (W s) = D.toMeasure) (t : ℕ)
    (C : Ω → Prop) [DecidablePred C] : P.real {x | C (W t x)} = D.Pr C := by
  rw [← FiniteDesign.toMeasure_real_setOf, ← hD t,
    map_measureReal_apply (hW t) (Set.toFinite _).measurableSet]
  rfl

omit [IsProbabilityMeasure P] in
/-- **The procedure**: the probability of stopping at step `s` with an assignment in `B`. -/
theorem prob_stop (hW : ∀ s, Measurable (W s)) (hD : ∀ s, P.map (W s) = D.toMeasure)
    (hind : iIndepFun W P) (φ : ℕ → Ω → Prop) [∀ s, DecidablePred (φ s)] (B : Ω → Prop)
    [DecidablePred B] (s : ℕ) :
    P.real {x | StopsAt φ W s x ∧ B (W s x)} =
      (∏ t ∈ range s, (1 - D.Pr (φ t))) * D.Pr (fun w ↦ φ s w ∧ B w) := by
  classical
  let C : ℕ → Set Ω := fun t ↦ if t < s then {w | ¬ φ t w} else {w | φ t w ∧ B w}
  have hset : {x | StopsAt φ W s x ∧ B (W s x)} = ⋂ t ∈ range (s + 1), W t ⁻¹' C t := by
    ext x
    simp only [Set.mem_ofPred_eq, StopsAt, Set.mem_iInter, mem_range, Set.mem_preimage, C]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩ t ht
      split_ifs with hts
      · exact h1 t hts
      · obtain rfl : t = s := by omega
        exact ⟨h2, h3⟩
    · intro h
      have hs := h s (by omega)
      rw [ite_eq_right (lt_irrefl s)] at hs
      refine ⟨⟨fun t ht ↦ ?_, hs.1⟩, hs.2⟩
      have := h t (by omega)
      rwa [ite_eq_left ht] at this
  rw [hset, measureReal_def, hind.measure_inter_preimage_eq_mul _
    fun t _ ↦ (Set.toFinite (C t)).measurableSet, ENNReal.toReal_prod, prod_range_succ]
  congr 1
  · refine prod_congr rfl fun t ht ↦ ?_
    have h1 : C t = {w | ¬ φ t w} := ite_eq_left (mem_range.1 ht)
    rw [h1, ← measureReal_def, ← pr_not]
    exact prob_draw hW hD t fun w ↦ ¬ φ t w
  · have h1 : C s = {w | φ s w ∧ B w} := ite_eq_right (lt_irrefl s)
    rw [h1, ← measureReal_def]
    exact prob_draw hW hD s fun w ↦ φ s w ∧ B w

omit [IsProbabilityMeasure P] in
lemma prob_stopsAt (hW : ∀ s, Measurable (W s)) (hD : ∀ s, P.map (W s) = D.toMeasure)
    (hind : iIndepFun W P) (φ : ℕ → Ω → Prop) [∀ s, DecidablePred (φ s)] (s : ℕ) :
    P.real {x | StopsAt φ W s x} = (∏ t ∈ range s, (1 - D.Pr (φ t))) * D.Pr (φ s) := by
  have h := prob_stop hW hD hind φ (fun _ ↦ True) s
  simpa only [and_true] using h

lemma measurableSet_stopsAt (hW : ∀ s, Measurable (W s)) (φ : ℕ → Ω → Prop) (s : ℕ) :
    MeasurableSet {x | StopsAt φ W s x} := by
  have h1 : ∀ t (C : Ω → Prop), MeasurableSet {x | C (W t x)} := fun t C ↦
    hW t (Set.toFinite {w | C w}).measurableSet
  have h2 : {x | StopsAt φ W s x} = (⋂ t ∈ range s, {x | ¬ φ t (W t x)}) ∩ {x | φ s (W s x)} := by
    ext x
    simp [StopsAt]
  rw [h2]
  exact ((range s).measurableSet_biInter fun t _ ↦ h1 t fun w ↦ ¬ φ t w).inter (h1 s _)

/-- The number of rejected assignments before the first acceptable one. -/
noncomputable def waiting (φ : Ω → Prop) (W : ℕ → Ω' → Ω) (x : Ω') : ℕ := sInf {s | φ (W s x)}

/-- With a criterion of positive probability the procedure stops almost surely. -/
theorem ae_stops (hW : ∀ s, Measurable (W s)) (hD : ∀ s, P.map (W s) = D.toMeasure)
    (hind : iIndepFun W P) (φ : Ω → Prop) [DecidablePred φ] (h : 0 < D.Pr φ) :
    ∀ᵐ x ∂P, StopsAt (fun _ ↦ φ) W (waiting φ W x) x := by
  have h1 : ∀ᵐ x ∂P, ∃ s, φ (W s x) := by
    have hle : ∀ s : ℕ, P.real {x | ¬ ∃ s, φ (W s x)} ≤ (1 - D.Pr φ) ^ s := fun s ↦ by
      have h2 : {x | ¬ ∃ s, φ (W s x)} ⊆ ⋂ t ∈ range s, W t ⁻¹' {w | ¬ φ w} := fun x hx ↦ by
        simp only [Set.mem_iInter]
        exact fun t _ ht ↦ hx ⟨t, ht⟩
      refine (measureReal_mono h2).trans_eq ?_
      rw [measureReal_def, hind.measure_inter_preimage_eq_mul _
        fun t _ ↦ (Set.toFinite _).measurableSet, ENNReal.toReal_prod]
      simp only [← measureReal_def]
      have h4 : ∀ t, P.real (W t ⁻¹' {w | ¬ φ w}) = 1 - D.Pr φ := fun t ↦
        (prob_draw hW hD t fun w ↦ ¬ φ w).trans (pr_not D φ)
      simp only [h4, prod_const, card_range]
    have h3 := ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one
      (sub_nonneg.2 (D.Pr_le_one φ)) (by linarith)) hle
    exact (measureReal_eq_zero_iff (by finiteness)).1 (le_antisymm h3 measureReal_nonneg)
  filter_upwards [h1] with x hx
  exact ⟨fun t ht ↦ Nat.notMem_of_lt_sInf ht, Nat.sInf_mem (s := {s | φ (W s x)}) hx⟩

/-- The acceptance probability. -/
noncomputable def acceptProb (D : FiniteDesign Ω) (φ : Ω → Prop) [DecidablePred φ] : unitInterval :=
  ⟨D.Pr φ, D.Pr_nonneg φ, D.Pr_le_one φ⟩

lemma ae_waiting_iff (hW : ∀ s, Measurable (W s)) (hD : ∀ s, P.map (W s) = D.toMeasure)
    (hind : iIndepFun W P) (φ : Ω → Prop) [DecidablePred φ] (h : 0 < D.Pr φ) (s : ℕ) :
    ∀ᵐ x ∂P, waiting φ W x = s ↔ StopsAt (fun _ ↦ φ) W s x := by
  filter_upwards [ae_stops hW hD hind φ h] with x hx
  exact ⟨fun hs ↦ hs ▸ hx, fun hs ↦ hx.unique hs⟩

lemma measurable_waiting (hW : ∀ s, Measurable (W s)) (φ : Ω → Prop) :
    Measurable (waiting φ W) := by
  refine measurable_to_countable' fun s ↦ ?_
  have h1 : ∀ t (C : Ω → Prop), MeasurableSet {x | C (W t x)} := fun t C ↦
    hW t (Set.toFinite {w | C w}).measurableSet
  have h2 : waiting φ W ⁻¹' {s} = {x | StopsAt (fun _ ↦ φ) W s x} ∪
      {x | s = 0 ∧ ∀ t, ¬ φ (W t x)} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_ofPred_eq]
    by_cases hx : ∃ t, φ (W t x)
    · have h3 : StopsAt (fun _ ↦ φ) W (waiting φ W x) x :=
        ⟨fun t ht ↦ Nat.notMem_of_lt_sInf ht, Nat.sInf_mem (s := {s | φ (W s x)}) hx⟩
      constructor
      · rintro rfl
        exact Or.inl h3
      · rintro (h4 | h4)
        · exact h3.unique h4
        · exact absurd hx (not_exists.2 h4.2)
    · have h3 : waiting φ W x = 0 := by
        rw [waiting,
          show {t | φ (W t x)} = ∅ from Set.eq_empty_of_forall_notMem fun t ht ↦ hx ⟨t, ht⟩,
          Nat.sInf_empty]
      rw [h3]
      constructor
      · rintro rfl
        exact Or.inr ⟨rfl, not_exists.1 hx⟩
      · rintro (h4 | h4)
        · exact absurd ⟨s, h4.2⟩ hx
        · exact h4.1.symm
  rw [h2]
  refine (measurableSet_stopsAt hW _ s).union ?_
  by_cases hs : s = 0
  · simp only [hs, true_and]
    rw [show {x | ∀ t, ¬ φ (W t x)} = ⋂ t, {x | ¬ φ (W t x)} by ext x; simp]
    exact MeasurableSet.iInter fun t ↦ h1 t fun w ↦ ¬ φ w
  · simp [hs]

/-- **Section 2.2**: the number of assignments rejected before the first acceptable one has the
geometric distribution with parameter `p_a`. -/
theorem map_waiting (hW : ∀ s, Measurable (W s)) (hD : ∀ s, P.map (W s) = D.toMeasure)
    (hind : iIndepFun W P) (φ : Ω → Prop) [DecidablePred φ] (h : 0 < D.Pr φ) :
    P.map (waiting φ W) = geometricMeasure (acceptProb D φ) := by
  have hp : acceptProb D φ ≠ 0 := fun h0 ↦ h.ne' (congrArg Subtype.val h0)
  have hm := measurable_waiting hW φ
  have : IsProbabilityMeasure (P.map (waiting φ W)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  refine Measure.ext_of_singleton fun s ↦ ?_
  rw [← measureReal_eq_measureReal_iff, map_measureReal_apply hm (measurableSet_singleton s),
    geometricMeasure_real_singleton hp]
  have h1 := prob_stopsAt hW hD hind (fun _ ↦ φ) s
  rw [prod_const, card_range] at h1
  refine Eq.trans (measureReal_congr ?_) h1
  filter_upwards [ae_waiting_iff hW hD hind φ h s] with x hx
  exact hx

/-- **Section 2.1**: the accepted assignment has the distribution of the initial randomization given
the criterion. -/
theorem prob_accepted (hW : ∀ s, Measurable (W s)) (hD : ∀ s, P.map (W s) = D.toMeasure)
    (hind : iIndepFun W P) (φ : Ω → Prop) [DecidablePred φ] (h : 0 < D.Pr φ) (B : Ω → Prop)
    [DecidablePred B] :
    P.real {x | B (W (waiting φ W x) x)} = (rerandomized D φ h).Pr B := by
  have h1 : P.real {x | B (W (waiting φ W x) x)} =
      P.real (⋃ s, {x | StopsAt (fun _ ↦ φ) W s x ∧ B (W s x)}) := by
    refine measureReal_congr ?_
    filter_upwards [ae_stops hW hD hind φ h] with x hx
    constructor
    · exact fun hB ↦ Set.mem_iUnion.2 ⟨waiting φ W x, hx, hB⟩
    intro hB
    obtain ⟨s, hs, hB⟩ := Set.mem_iUnion.1 hB
    rw [← hx.unique hs] at hB
    exact hB
  have hmeas : ∀ s, MeasurableSet {x | StopsAt (fun _ ↦ φ) W s x ∧ B (W s x)} := fun s ↦
    (measurableSet_stopsAt hW _ s).inter (hW s (Set.toFinite {w | B w}).measurableSet)
  have hdisj : Pairwise (Function.onFun Disjoint
      fun s ↦ {x | StopsAt (fun _ ↦ φ) W s x ∧ B (W s x)}) := fun s t hst ↦
    Set.disjoint_left.2 fun x hx hx' ↦ hst (hx.1.unique hx'.1)
  have hgeo := (hasSum_geometric_of_lt_one (sub_nonneg.2 (D.Pr_le_one φ))
    (by linarith : 1 - D.Pr φ < 1)).mul_right (D.Pr fun w ↦ φ w ∧ B w)
  rw [h1, measureReal_def, measure_iUnion hdisj hmeas, ENNReal.tsum_toReal_eq fun s ↦ by finiteness]
  simp only [← measureReal_def, prob_stop hW hD hind (fun _ ↦ φ) B, prod_const, card_range]
  have h2 : (rerandomized D φ h).Pr B =
      (condOnDesign D φ h).E (FiniteDesign.ind B) := rfl
  rw [hgeo.tsum_eq, sub_sub_cancel, h2, E_condOnDesign, ← div_eq_inv_mul]
  congr 1
  refine D.E_congr fun w ↦ ?_
  by_cases h1 : φ w <;> by_cases h2 : B w <;> simp [FiniteDesign.ind, h1, h2]

omit [IsProbabilityMeasure P] in
/-- **Section 2.2**: `N` acceptable assignments take `N / p_a` draws on average. Each `T i` is the
number of assignments rejected before acceptable assignment `i`. -/
theorem mean_draws {p : unitInterval} (hp : p ≠ 0) {N : ℕ} {T : Fin N → Ω' → ℕ}
    (hT : ∀ i, Measurable (T i)) (hlaw : ∀ i, P.map (T i) = geometricMeasure p) :
    ∫ x, ∑ i, ((T i x : ℝ) + 1) ∂P = N / p := by
  have hint : Integrable (fun k : ℕ ↦ (k : ℝ) + 1) (geometricMeasure p) :=
    TauCeti.Probability.integrable_cast_geometricMeasure.add (integrable_const 1)
  rw [integral_finsetSum _ fun i _ ↦ ?_]
  · have h1 : ∀ i, ∫ x, ((T i x : ℝ) + 1) ∂P = 1 / p := fun i ↦ by
      rw [← integral_add_one_geometricMeasure hp, ← hlaw i,
        integral_map (hT i).aemeasurable (by fun_prop)]
    simp only [h1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
  · have h2 : Integrable (fun k : ℕ ↦ (k : ℝ) + 1) (P.map (T i)) := by rwa [hlaw i]
    exact h2.comp_measurable (hT i)

/-- The mean of a function of the assignment over the event of stopping at step `s`. -/
theorem integral_stopsAt (hW : ∀ s, Measurable (W s)) (hD : ∀ s, P.map (W s) = D.toMeasure)
    (hind : iIndepFun W P) (φ : ℕ → Ω → Prop) [∀ s, DecidablePred (φ s)] (s : ℕ) (F : Ω → ℝ) :
    ∫ x in {x | StopsAt φ W s x}, F (W s x) ∂P =
      (∏ t ∈ range s, (1 - D.Pr (φ t))) * D.E (fun w ↦ F w * FiniteDesign.ind (φ s) w) := by
  classical
  have h1 : ∀ x, F (W s x) = ∑ w, {x | W s x = w}.indicator (fun _ ↦ F w) x := fun x ↦ by
    simp [Set.indicator]
  have hm : ∀ w, MeasurableSet {x | W s x = w} := fun w ↦ hW s (measurableSet_singleton w)
  simp only [h1]
  rw [integral_finsetSum _ fun w _ ↦ (integrable_const _).indicator (hm w), FiniteDesign.E, mul_sum]
  refine sum_congr rfl fun w _ ↦ ?_
  rw [integral_indicator (hm w), Measure.restrict_restrict (hm w), setIntegral_const, smul_eq_mul]
  have h2 := prob_stop hW hD hind φ (fun w' ↦ w' = w) s
  have h3 : {x | W s x = w} ∩ {x | StopsAt φ W s x} = {x | StopsAt φ W s x ∧ W s x = w} := by
    ext x
    exact and_comm
  have h4 : D.Pr (fun w' ↦ φ s w' ∧ w' = w) = D.p w * FiniteDesign.ind (φ s) w := by
    rw [FiniteDesign.Pr, FiniteDesign.E, sum_eq_single w]
    · by_cases h : φ s w <;> simp [FiniteDesign.ind, h]
    · intro w' _ hw'
      simp [FiniteDesign.ind, hw']
    · simp
  rw [h3, h2, h4]
  ring

/-- **Section 2.1, several criteria**, for Theorem 2.1: when the criterion depends on the step, the
estimator is unbiased given the step at which the procedure stops. A draw may carry a random choice
of the criterion besides the assignment `a w`: `e` exchanges the groups and keeps the choice. -/
theorem expect_several_criteria {ι : Type*} [Fintype ι] (hW : ∀ s, Measurable (W s))
    (hD : ∀ s, P.map (W s) = D.toMeasure) (hind : iIndepFun W P) (φ : ℕ → Ω → Prop)
    [∀ s, DecidablePred (φ s)] (a : Ω → ι → Bool) (e : Ω ≃ Ω) (ha : ∀ w, a (e w) = creCompl (a w))
    (he : ∀ w, D.p (e w) = D.p w) (hsize : ∀ w, D.p w ≠ 0 → EqualGroups (a w))
    (hφ : ∀ s w, φ s (e w) ↔ φ s w) (y1 y0 : ι → ℝ) (s : ℕ) :
    ∫ x in {x | StopsAt φ W s x}, effectHat y1 y0 (a (W s x)) ∂P =
      P.real {x | StopsAt φ W s x} * ate y1 y0 := by
  rw [integral_stopsAt hW hD hind φ s fun w ↦ effectHat y1 y0 (a w), prob_stopsAt hW hD hind φ s,
    mul_assoc]
  congr 1
  set F : Ω → ℝ := fun w ↦ effectHat y1 y0 (a w) * FiniteDesign.ind (φ s) w with hF
  have h1 : D.E (fun w ↦ F (e w)) = D.E F := expect_comp D e he F
  have h2 : D.E (fun w ↦ F w + F (e w)) = 2 * (D.Pr (φ s) * ate y1 y0) := by
    rw [expect_congr_support (Y := fun w ↦ 2 * ate y1 y0 * FiniteDesign.ind (φ s) w) D
      fun w hw ↦ ?_, FiniteDesign.E_const_mul, FiniteDesign.E_ind]
    · ring
    · have h3 := effectHat_add_effectHat_compl (hsize w hw) y1 y0
      have h4 : FiniteDesign.ind (φ s) (e w) = FiniteDesign.ind (φ s) w := by
        simp only [FiniteDesign.ind, hφ]
      simp only [hF, h4, ha]
      rw [← add_mul, h3]
  rw [FiniteDesign.E_add, h1] at h2
  linarith

end Steps

section Uniform

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]

/-- **Section 2.1**: from the uniform randomization, rerandomization chooses each acceptable
assignment with the same probability. -/
theorem rerandomized_uniform (φ : Ω → Prop) [DecidablePred φ] (h : 0 < (uniformDesign Ω).Pr φ)
    (w : Ω) :
    (rerandomized (uniformDesign Ω) φ h).p w = if φ w then 1 / (#{w | φ w} : ℝ) else 0 := by
  have hn : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [rerandomized, condOnDesign_p, uniformDesign_Pr, uniformDesign_p]
  split_ifs
  · field_simp
  · rfl

/-- **Section 2.1**: fixing the number of treated units gives complete randomization. -/
theorem rerandomized_uniform_crd {ι : Type*} [Fintype ι] [DecidableEq ι] (K : ℕ)
    (hK : K ≤ Fintype.card ι)
    (h : 0 < (uniformDesign (ι → Bool)).Pr fun w ↦ #{i | w i = true} = K) (w : ι → Bool) :
    (rerandomized (uniformDesign (ι → Bool)) (fun w ↦ #{i | w i = true} = K) h).p w =
      (crdOn K hK).p w := by
  rw [rerandomized_uniform, crdOn_p]
  have h1 := card_creFinset ι K
  simp only [creFinset_def, armSet_def] at h1
  rw [← h1]

/-- In each block `b` the numbers of units assigned to the groups are `m b`. -/
def IsBlocked {ι β κ : Type*} [Fintype ι] [DecidableEq β] [DecidableEq κ] (block : ι → β)
    (m : β → κ → ℕ) (g : ι → κ) : Prop :=
  ∀ b k, #{i | block i = b ∧ g i = k} = m b k

/-- **Section 2.1**: with the criterion that the numbers of units in the blocks are the ones chosen,
rerandomization is the randomized block design, uniform on the assignments with these numbers. -/
theorem rerandomized_blocks {ι β κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β] [Fintype κ]
    [DecidableEq κ] [Nonempty κ] (block : ι → β) (m : β → κ → ℕ)
    [DecidablePred (IsBlocked block m)]
    (h : 0 < (uniformDesign (ι → κ)).Pr (IsBlocked block m)) (g : ι → κ) :
    (rerandomized (uniformDesign (ι → κ)) (IsBlocked block m) h).p g =
      if IsBlocked block m g then 1 / (#{g : ι → κ | IsBlocked block m g} : ℝ) else 0 :=
  rerandomized_uniform _ h g

/-- Each treatment occurs once in each row and once in each column. -/
def IsLatin {n : ℕ} (g : Fin n × Fin n → Fin n) : Prop :=
  (∀ i, Function.Bijective fun j ↦ g (i, j)) ∧ ∀ j, Function.Bijective fun i ↦ g (i, j)

/-- **Section 2.1**: with the criterion that the assignment is a Latin square, rerandomization
chooses uniformly among the Latin squares. -/
theorem rerandomized_latin {n : ℕ} [NeZero n] [DecidablePred (IsLatin (n := n))]
    (h : 0 < (uniformDesign (Fin n × Fin n → Fin n)).Pr IsLatin) (g : Fin n × Fin n → Fin n) :
    (rerandomized (uniformDesign (Fin n × Fin n → Fin n)) IsLatin h).p g =
      if IsLatin g then 1 / (#{g : Fin n × Fin n → Fin n | IsLatin g} : ℝ) else 0 :=
  rerandomized_uniform _ h g

end Uniform

/-- **Section 2.2**: the numbers of assignments of `n = 30, 50, 100` units to two groups of equal
size are of the orders `10^8`, `10^14`, and `10^29`. -/
theorem card_assignments :
    (10 ^ 8 ≤ Nat.choose 30 15 ∧ Nat.choose 30 15 < 10 ^ 9) ∧
      (10 ^ 14 ≤ Nat.choose 50 25 ∧ Nat.choose 50 25 < 10 ^ 15) ∧
      (10 ^ 29 ≤ Nat.choose 100 50 ∧ Nat.choose 100 50 < 10 ^ 30) := by
  simp only [Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

end ExperimentLib.MorganRubin
