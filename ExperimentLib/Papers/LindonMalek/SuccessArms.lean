/-
Eq. (12) of Lindon & Malek (arXiv:2011.03567v2) for random arms and outcomes.

Unit `k` is assigned arm `J k`, with `P(J k = i) = ρᵢ`, and then has the Bernoulli outcome `Y k`,
with success probability `e^{μ_k} e^{δᵢ}` on arm `i`. Units are independent, and the time effects
`μ_k` are arbitrary (`IsBernoulliArms`).

* `cond_success_arm`: given a success at unit `k`, its arm is `i` with probability `σ_ρ(δ)ᵢ`.
* `firstSuccess_arm`, `cond_firstSuccess_arm`: the same for the first success among all units, the
  paper's "next Bernoulli success".
* `success_arms_prob_eq`: given which of finitely many units succeed, the arms of the successes are
  independent with law `σ_ρ(δ)`, whatever the `μ_k`. So the law of the arm counts among a given set
  of successes doesn't depend on the time effect.
-/
module

public import ExperimentLib.Papers.LindonMalek.Bernoulli
public import Mathlib.Probability.ConditionalProbability

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Real
open scoped ENNReal

namespace ExperimentLib
namespace LindonMalek

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ι : Type*} [MeasurableSpace ι]

/-- The model of §3: units `k = 0, 1, …` are independent, unit `k` is assigned arm `i` with
probability `ρᵢ`, and it succeeds on arm `i` with probability `e^{m k} e^{δᵢ}`. -/
structure IsBernoulliArms (μ : Measure Ω) (J : ℕ → Ω → ι) (Y : ℕ → Ω → Bool) (ρ δ : ι → ℝ)
    (m : ℕ → ℝ) : Prop where
  meas_arm : ∀ k, Measurable (J k)
  meas_outcome : ∀ k, Measurable (Y k)
  indep : iIndepFun (fun k ω => (J k ω, Y k ω)) μ
  arm : ∀ k i, μ.real {ω | J k ω = i} = ρ i
  success : ∀ k i, μ.real {ω | J k ω = i ∧ Y k ω = true} = ρ i * (exp (m k) * exp (δ i))

variable [Fintype ι] [MeasurableSingletonClass ι] {J : ℕ → Ω → ι} {Y : ℕ → Ω → Bool}
  {ρ δ : ι → ℝ} {m : ℕ → ℝ}

namespace IsBernoulliArms

lemma sum_exp_pos [IsProbabilityMeasure μ] (h : IsBernoulliArms μ J Y ρ δ m) :
    0 < ∑ j, ρ j * exp (δ j) := by
  classical
  refine sum_rho_exp_pos_of_sum_eq_one (fun i => h.arm 0 i ▸ measureReal_nonneg) ?_ δ
  have hU : (⋃ j ∈ (univ : Finset ι), {ω | J 0 ω = j}) = Set.univ := by
    ext ω; simp
  have hdisj : Set.PairwiseDisjoint (↑(univ : Finset ι)) fun j => {ω | J 0 ω = j} := by
    intro i _ j _ hij
    exact Set.disjoint_left.2 fun ω hi hj => hij (hi.symm.trans hj)
  have := measureReal_biUnion_finset hdisj
    (fun j _ => h.meas_arm 0 (measurableSet_singleton j)) (μ := μ)
  rw [hU, probReal_univ] at this
  rw [this]
  exact sum_congr rfl fun j _ => (h.arm 0 j).symm

/-- `P(Y k = 1) = ∑ⱼ ρⱼ e^{m k} e^{δⱼ}`. -/
lemma measureReal_success [IsProbabilityMeasure μ] (h : IsBernoulliArms μ J Y ρ δ m) (k : ℕ) :
    μ.real {ω | Y k ω = true} = ∑ j, ρ j * (exp (m k) * exp (δ j)) := by
  have hU : (⋃ j ∈ (univ : Finset ι), {ω | J k ω = j ∧ Y k ω = true}) = {ω | Y k ω = true} := by
    ext ω; simp
  have hdisj : Set.PairwiseDisjoint (↑(univ : Finset ι))
      fun j => {ω | J k ω = j ∧ Y k ω = true} := by
    intro i _ j _ hij
    exact Set.disjoint_left.2 fun ω hi hj => hij (hi.1.symm.trans hj.1)
  have := measureReal_biUnion_finset hdisj
    (fun j _ => (h.meas_arm k (measurableSet_singleton j)).inter
      (h.meas_outcome k (measurableSet_singleton true))) (μ := μ)
  rw [hU] at this
  rw [this]
  exact sum_congr rfl fun j _ => h.success k j

/-- `P(J k = i, Y k = 1) = σ_ρ(δ)ᵢ P(Y k = 1)`. -/
lemma measureReal_arm_success [IsProbabilityMeasure μ] (h : IsBernoulliArms μ J Y ρ δ m) (k : ℕ)
    (i : ι) : μ.real {ω | J k ω = i ∧ Y k ω = true} =
      softmaxρ ρ δ i * μ.real {ω | Y k ω = true} := by
  have hpos : 0 < ∑ j, ρ j * (exp (m k) * exp (δ j)) := by
    have : ∑ j, ρ j * (exp (m k) * exp (δ j)) = exp (m k) * ∑ j, ρ j * exp (δ j) := by
      rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
    rw [this]
    exact mul_pos (exp_pos _) h.sum_exp_pos
  rw [h.success, h.measureReal_success, ← arm_prob_eq_softmaxρ ρ δ (m k) i,
    div_mul_cancel₀ _ hpos.ne']

/-- **Eq. (12) at one unit.** Given a success at unit `k`, it comes from arm `i` with probability
`σ_ρ(δ)ᵢ`, whatever the time effect. -/
theorem cond_success_arm [IsProbabilityMeasure μ] (h : IsBernoulliArms μ J Y ρ δ m) (k : ℕ)
    (i : ι) : (μ[|{ω | Y k ω = true}]).real {ω | J k ω = i} = softmaxρ ρ δ i := by
  have hpos : 0 < μ.real {ω | Y k ω = true} := by
    rw [h.measureReal_success]
    have : ∑ j, ρ j * (exp (m k) * exp (δ j)) = exp (m k) * ∑ j, ρ j * exp (δ j) := by
      rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
    rw [this]
    exact mul_pos (exp_pos _) h.sum_exp_pos
  have hset : {ω | Y k ω = true} ∩ {ω | J k ω = i} = {ω | J k ω = i ∧ Y k ω = true} := by
    ext ω; simp [and_comm]
  have hm : MeasurableSet {ω | Y k ω = true} := h.meas_outcome k (measurableSet_singleton true)
  rw [measureReal_def, cond_apply hm, hset,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def,
    h.measureReal_arm_success, mul_comm, mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one]

/-- **The arms of the successes are independent with law `σ_ρ(δ)`.** Among the units in `F`, let
`S` be those that succeed. The probability that exactly these succeed and have arms `g k` is
`∏_{k ∈ S} σ_ρ(δ)_{g k}` times the probability that exactly these succeed. -/
theorem success_arms_prob_eq [IsProbabilityMeasure μ] (h : IsBernoulliArms μ J Y ρ δ m)
    {F S : Finset ℕ} (hS : S ⊆ F) (g : ℕ → ι) :
    μ.real {ω | (∀ k ∈ F, (Y k ω = true ↔ k ∈ S)) ∧ ∀ k ∈ S, J k ω = g k} =
      (∏ k ∈ S, softmaxρ ρ δ (g k)) * μ.real {ω | ∀ k ∈ F, (Y k ω = true ↔ k ∈ S)} := by
  have hF : MeasurableSet {p : ι × Bool | p.2 = false} :=
    measurable_snd (measurableSet_singleton false)
  have hT : MeasurableSet {p : ι × Bool | p.2 = true} :=
    measurable_snd (measurableSet_singleton true)
  have h1 := h.indep.measure_inter_preimage_eq_mul F
    (sets := fun k => if k ∈ S then {(g k, true)} else {p : ι × Bool | p.2 = false})
    (fun k _ => by split_ifs; exacts [measurableSet_singleton _, hF])
  have h2 := h.indep.measure_inter_preimage_eq_mul F
    (sets := fun k => if k ∈ S then {p : ι × Bool | p.2 = true} else {p : ι × Bool | p.2 = false})
    (fun k _ => by split_ifs; exacts [hT, hF])
  have e1 : (⋂ k ∈ F, (fun ω => (J k ω, Y k ω)) ⁻¹'
      (if k ∈ S then {(g k, true)} else {p : ι × Bool | p.2 = false})) =
      {ω | (∀ k ∈ F, (Y k ω = true ↔ k ∈ S)) ∧ ∀ k ∈ S, J k ω = g k} := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · intro hω
      refine ⟨fun k hk => ?_, fun k hk => ?_⟩
      · have := hω k hk
        split_ifs at this with hkS
        · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at this
          simp [this.2, hkS]
        · simp only [Set.mem_ofPred_eq] at this
          simp [this, hkS]
      · have := hω k (hS hk)
        rw [ite_eq_left hk] at this
        simp only [Set.mem_singleton_iff, Prod.mk.injEq] at this
        exact this.1
    · rintro ⟨h1, h2⟩ k hk
      split_ifs with hkS
      · simp [h2 k hkS, (h1 k hk).2 hkS]
      · have := mt (h1 k hk).1 hkS
        simpa using this
  have e2 : (⋂ k ∈ F, (fun ω => (J k ω, Y k ω)) ⁻¹'
      (if k ∈ S then {p : ι × Bool | p.2 = true} else {p : ι × Bool | p.2 = false})) =
      {ω | ∀ k ∈ F, (Y k ω = true ↔ k ∈ S)} := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq]
    refine forall₂_congr fun k hk => ?_
    split_ifs with hkS <;> simp [hkS]
  rw [e1] at h1
  rw [e2] at h2
  rw [measureReal_def, h1, measureReal_def, h2, ENNReal.toReal_prod, ENNReal.toReal_prod]
  have h3 : ∀ k ∈ F, (μ ((fun ω => (J k ω, Y k ω)) ⁻¹'
      (if k ∈ S then {(g k, true)} else {p : ι × Bool | p.2 = false}))).toReal =
      (if k ∈ S then softmaxρ ρ δ (g k) else 1) * (μ ((fun ω => (J k ω, Y k ω)) ⁻¹'
        (if k ∈ S then {p : ι × Bool | p.2 = true} else {p : ι × Bool | p.2 = false}))).toReal := by
    intro k _
    split_ifs with hkS
    · have := h.measureReal_arm_success k (g k)
      rw [measureReal_def, measureReal_def] at this
      have hs : (fun ω => (J k ω, Y k ω)) ⁻¹' {(g k, true)} =
          {ω | J k ω = g k ∧ Y k ω = true} := by
        ext ω; simp
      rw [hs]
      exact this
    · rw [one_mul]
  rw [prod_congr rfl h3, prod_mul_distrib, prod_ite_mem, inter_eq_right.2 hS]

end IsBernoulliArms

/-! ### The next success -/

/-- The first success among the units comes from arm `i`. -/
def firstSuccessArm (J : ℕ → Ω → ι) (Y : ℕ → Ω → Bool) (i : ι) : Set Ω :=
  {ω | ∃ k, Y k ω = true ∧ (∀ l < k, Y l ω = false) ∧ J k ω = i}

/-- Some unit succeeds. -/
def someSuccess (Y : ℕ → Ω → Bool) : Set Ω := {ω | ∃ k, Y k ω = true}

/-- **Eq. (12) for the next success.** The first success exists and comes from arm `i` with
probability `σ_ρ(δ)ᵢ` times the probability of a success, whatever the time effects. -/
theorem IsBernoulliArms.firstSuccess_arm [IsProbabilityMeasure μ]
    (h : IsBernoulliArms μ J Y ρ δ m) (i : ι) :
    μ.real (firstSuccessArm J Y i) = softmaxρ ρ δ i * μ.real (someSuccess Y) := by
  -- exactly unit `k` succeeds among the first `k + 1`
  set B : ℕ → Set Ω := fun k => {ω | ∀ l ∈ range (k + 1), (Y l ω = true ↔ l ∈ ({k} : Finset ℕ))}
    with hB
  set A : ℕ → Set Ω := fun k => {ω | (∀ l ∈ range (k + 1), (Y l ω = true ↔ l ∈ ({k} : Finset ℕ))) ∧
    ∀ l ∈ ({k} : Finset ℕ), J l ω = i} with hA
  have hmemB : ∀ k ω, ω ∈ B k ↔ Y k ω = true ∧ ∀ l < k, Y l ω = false := by
    intro k ω
    simp only [hB, Set.mem_ofPred_eq, mem_range, mem_singleton]
    constructor
    · intro hω
      refine ⟨(hω k (Nat.lt_succ_self k)).2 rfl, fun l hl => ?_⟩
      exact Bool.eq_false_iff.2 fun hY => hl.ne ((hω l (hl.trans (Nat.lt_succ_self k))).1 hY)
    · rintro ⟨h1, h2⟩ l hl
      constructor
      · intro hY
        by_contra hne
        have := h2 l (lt_of_le_of_ne (Nat.lt_succ_iff.1 hl) hne)
        rw [hY] at this
        exact Bool.noConfusion this
      · rintro rfl; exact h1
  have hmemA : ∀ k ω, ω ∈ A k ↔ ω ∈ B k ∧ J k ω = i := by
    intro k ω
    simp only [hA, hB, Set.mem_ofPred_eq, mem_singleton, forall_eq]
  have hAB : ∀ k, μ (A k) = ENNReal.ofReal (softmaxρ ρ δ i) * μ (B k) := by
    intro k
    have := h.success_arms_prob_eq (F := range (k + 1)) (S := {k})
      (by simp) (fun _ => i)
    rw [prod_singleton] at this
    have hσ : 0 ≤ softmaxρ ρ δ i :=
      div_nonneg (mul_nonneg (h.arm 0 i ▸ measureReal_nonneg) (exp_pos _).le) h.sum_exp_pos.le
    rw [← ofReal_measureReal (μ := μ) (s := A k), ← ofReal_measureReal (μ := μ) (s := B k),
      ← ENNReal.ofReal_mul hσ]
    exact congrArg ENNReal.ofReal this
  have hYm : ∀ l b, MeasurableSet {ω | Y l ω = b} := fun l b =>
    h.meas_outcome l (measurableSet_singleton b)
  have hBm : ∀ k, MeasurableSet (B k) := fun k => by
    have : B k = {ω | Y k ω = true} ∩ ⋂ l ∈ range k, {ω | Y l ω = false} := by
      ext ω; rw [hmemB]; simp
    rw [this]
    exact (hYm k true).inter (Finset.measurableSet_biInter _ fun l _ => hYm l false)
  have hAm : ∀ k, MeasurableSet (A k) := fun k => by
    have : A k = B k ∩ {ω | J k ω = i} := by ext ω; rw [hmemA]; rfl
    rw [this]
    exact (hBm k).inter (h.meas_arm k (measurableSet_singleton i))
  have hBd : Pairwise (Function.onFun Disjoint B) := by
    have key : ∀ k l ω, k < l → ω ∈ B k → ω ∉ B l := fun k l ω hkl hk hl => by
      have h1 := ((hmemB k ω).1 hk).1
      rw [((hmemB l ω).1 hl).2 k hkl] at h1
      exact Bool.noConfusion h1
    intro k l hkl
    refine Set.disjoint_left.2 fun ω hk hl => ?_
    rcases lt_or_gt_of_ne hkl with hlt | hlt
    · exact key k l ω hlt hk hl
    · exact key l k ω hlt hl hk
  have hAd : Pairwise (Function.onFun Disjoint A) := fun k l hkl =>
    (hBd hkl).mono (fun ω hω => ((hmemA k ω).1 hω).1) fun ω hω => ((hmemA l ω).1 hω).1
  have hUA : firstSuccessArm J Y i = ⋃ k, A k := by
    ext ω
    simp only [firstSuccessArm, Set.mem_ofPred_eq, Set.mem_iUnion, hmemA, hmemB, and_assoc]
  have hUB : someSuccess Y = ⋃ k, B k := by
    ext ω
    simp only [someSuccess, Set.mem_ofPred_eq, Set.mem_iUnion, hmemB]
    constructor
    · intro hω
      classical
      exact ⟨Nat.find hω, Nat.find_spec hω, fun l hl =>
        Bool.eq_false_iff.2 (Nat.find_min hω hl)⟩
    · rintro ⟨k, hk, -⟩
      exact ⟨k, hk⟩
  have hσ : 0 ≤ softmaxρ ρ δ i :=
    div_nonneg (mul_nonneg (h.arm 0 i ▸ measureReal_nonneg) (exp_pos _).le) h.sum_exp_pos.le
  rw [measureReal_def, measureReal_def, hUA, hUB, measure_iUnion hAd hAm, measure_iUnion hBd hBm]
  simp_rw [hAB]
  rw [ENNReal.tsum_mul_left, ENNReal.toReal_mul, ENNReal.toReal_ofReal hσ]

/-- **Eq. (12).** Given that there is a next success, it comes from arm `i` with probability
`σ_ρ(δ)ᵢ = ρᵢ e^{δᵢ}/∑ⱼ ρⱼ e^{δⱼ}`, whatever the time effects. There is one with positive
probability, since unit `0` succeeds with positive probability. -/
theorem IsBernoulliArms.cond_firstSuccess_arm [IsProbabilityMeasure μ]
    (h : IsBernoulliArms μ J Y ρ δ m) (i : ι) :
    (μ[|someSuccess Y]).real (firstSuccessArm J Y i) = softmaxρ ρ δ i := by
  have hpos : 0 < μ.real (someSuccess Y) := by
    refine lt_of_lt_of_le ?_ (measureReal_mono (s₁ := {ω | Y 0 ω = true}) fun ω hω => ⟨0, hω⟩)
    rw [h.measureReal_success]
    have : ∑ j, ρ j * (exp (m 0) * exp (δ j)) = exp (m 0) * ∑ j, ρ j * exp (δ j) := by
      rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
    rw [this]
    exact mul_pos (exp_pos _) h.sum_exp_pos
  have hm : MeasurableSet (someSuccess Y) := by
    have : someSuccess Y = ⋃ k, {ω | Y k ω = true} := by ext ω; simp [someSuccess]
    rw [this]
    exact MeasurableSet.iUnion fun k => h.meas_outcome k (measurableSet_singleton true)
  have hsub : firstSuccessArm J Y i ⊆ someSuccess Y := fun ω ⟨k, hk, _⟩ => ⟨k, hk⟩
  rw [measureReal_def, cond_apply hm, Set.inter_eq_right.2 hsub, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, h.firstSuccess_arm, mul_comm,
    mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one]

end LindonMalek
end ExperimentLib
