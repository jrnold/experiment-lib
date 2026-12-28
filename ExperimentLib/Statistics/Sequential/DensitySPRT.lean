module

public import ExperimentLib.Statistics.Sequential.SPRT
public import Mathlib.Probability.HasLaw
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Wald's sequential probability ratio test for densities that may vanish

`SPRT.lean` works with a real-valued log-likelihood ratio, so the two joint densities vanish
together. [wald1945] §3.1 allows either density to be zero: the test is defined through the ratio
`p₁ₘ/p₀ₘ`, which is `∞` when only `p₀ₘ` vanishes, `0` when only `p₁ₘ` does, and `1` by definition
when both do. This file states the test and its error bounds in that generality, with independent
or dependent observations.

## Main definitions

* `HasJointDensities P X ν p`: for every `n`, `p n` is a density of `(X 0, …, X (n-1))` under `P`
  with respect to `ν n`.
* `densityRatio p₀ p₁ X m ω`: Wald's ratio `p₁ₘ/p₀ₘ` at the first `m` observations.
* `acceptAt R`, `densityAcceptOne`, `densityAcceptZero`: the test looks at `m = 1, 2, …`, goes on
  while `B < p₁ₘ/p₀ₘ < A`, and accepts `H₁` (`H₀`) if it stops with a ratio `≥ A` (`≤ B`).

## Main results

* `density_accept_one_le`, `density_accept_zero_le`: (3.12) and (3.13).
* `measureReal_densityAccept_add_eq_one`: (3.15).
* `density_error_bounds`: (3.18) and (3.19), without termination.
* `density_errors_le_of_wald_thresholds`: (3.26)–(3.30).

## References

* [wald1945]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ExperimentLib
namespace Statistics
namespace Sequential

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

/-- The first `n` observations. -/
def firstObs (X : ℕ → Ω → α) (n : ℕ) (ω : Ω) : Fin n → α := fun i => X i ω

/-- Under `P`, the first `n` observations have joint density `p n` with respect to `ν n`, for
every `n`. -/
structure HasJointDensities (P : Measure Ω) (X : ℕ → Ω → α) (ν : ∀ n, Measure (Fin n → α))
    (p : ∀ n, (Fin n → α) → ℝ≥0∞) : Prop where
  measurable : ∀ n, Measurable (p n)
  hasLaw : ∀ n, HasLaw (firstObs X n) ((ν n).withDensity (p n)) P

/-- Wald's ratio `p₁ₘ/p₀ₘ` at the observed `x₁, …, x_m`: it is `1` if both densities vanish, and `∞`
if only `p₀ₘ` does. The null density is finite; the alternative may take the value `∞`, as a
mixture of densities can on a null set. -/
noncomputable def densityRatio (p₀ : ∀ n, (Fin n → α) → ℝ≥0) (p₁ : ∀ n, (Fin n → α) → ℝ≥0∞)
    (X : ℕ → Ω → α) (m : ℕ) (ω : Ω) : ℝ≥0∞ :=
  if p₀ m (firstObs X m ω) = 0 ∧ p₁ m (firstObs X m ω) = 0 then 1
  else p₁ m (firstObs X m ω) / p₀ m (firstObs X m ω)

/-- The test that continues while `B < R m < A`, at `m = 1, 2, …`, stops at `n` with `R n ∈ D`. -/
def acceptAt (R : ℕ → Ω → ℝ≥0∞) (B A : ℝ≥0) (D : Set ℝ≥0∞) (n : ℕ) : Set Ω :=
  {ω | 1 ≤ n ∧ (∀ m, 1 ≤ m → m < n → B < R m ω ∧ R m ω < A) ∧ (R n ω ≤ B ∨ A ≤ R n ω) ∧ R n ω ∈ D}

/-- The test accepts `H₁`: it stops with a ratio of at least `A` (3.8). -/
def densityAcceptOne (R : ℕ → Ω → ℝ≥0∞) (B A : ℝ≥0) : Set Ω := ⋃ n, acceptAt R B A (Set.Ici A) n

/-- The test accepts `H₀`: it stops with a ratio of at most `B` (3.9). -/
def densityAcceptZero (R : ℕ → Ω → ℝ≥0∞) (B A : ℝ≥0) : Set Ω := ⋃ n, acceptAt R B A (Set.Iic B) n

section Events

variable {R : ℕ → Ω → ℝ≥0∞} {A B : ℝ≥0} {D D' : Set ℝ≥0∞}

omit [MeasurableSpace Ω] in
/-- The test stops at one time only. -/
theorem acceptAt_unique {m n : ℕ} {ω : Ω} (hm : ω ∈ acceptAt R B A D m)
    (hn : ω ∈ acceptAt R B A D' n) : m = n := by
  have key : ∀ {k l : ℕ} {E E' : Set ℝ≥0∞}, ω ∈ acceptAt R B A E k → ω ∈ acceptAt R B A E' l →
      ¬ k < l := by
    intro k l E E' hk hl hkl
    have h := hl.2.1 k hk.1 hkl
    exact hk.2.2.1.elim (fun h' => absurd h.1 (not_lt.2 h')) fun h' => absurd h.2 (not_lt.2 h')
  exact le_antisymm (not_lt.1 (key hn hm)) (not_lt.1 (key hm hn))

omit [MeasurableSpace Ω] in
theorem disjoint_densityAccept (hBA : B < A) :
    Disjoint (densityAcceptOne R B A) (densityAcceptZero R B A) := by
  refine Set.disjoint_left.2 fun ω h1 h0 => ?_
  obtain ⟨m, hm⟩ := Set.mem_iUnion.1 h1
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 h0
  obtain rfl := acceptAt_unique hm hn
  exact absurd ((show (A : ℝ≥0∞) ≤ _ from hm.2.2.2).trans hn.2.2.2)
    (not_le.2 (by exact_mod_cast hBA))

theorem measurableSet_acceptAt (hR : ∀ n, Measurable (R n)) (hD : MeasurableSet D) (n : ℕ) :
    MeasurableSet (acceptAt R B A D n) := by
  have h : acceptAt R B A D n = {ω | 1 ≤ n} ∩ (⋂ m, ⋂ (_ : 1 ≤ m), ⋂ (_ : m < n),
      R m ⁻¹' Set.Ioo (B : ℝ≥0∞) A) ∩ (R n ⁻¹' (Set.Iic (B : ℝ≥0∞) ∪ Set.Ici (A : ℝ≥0∞))) ∩
        R n ⁻¹' D := by
    ext ω
    simp [acceptAt, and_assoc]
  rw [h]
  refine (((MeasurableSet.const _).inter ?_).inter
    (hR n (measurableSet_Iic.union measurableSet_Ici))).inter (hR n hD)
  exact MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    hR m measurableSet_Ioo

/-- **Wald's (3.15)**: if the test terminates almost surely, the two decisions have total
probability one. -/
theorem measureReal_densityAccept_add_eq_one (hR : ∀ n, Measurable (R n)) (hBA : B < A)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hN : μ {ω | ∀ m, 1 ≤ m → B < R m ω ∧ R m ω < A} = 0) :
    μ.real (densityAcceptOne R B A) + μ.real (densityAcceptZero R B A) = 1 := by
  rw [← measureReal_union (disjoint_densityAccept hBA) (MeasurableSet.iUnion fun n =>
    measurableSet_acceptAt hR measurableSet_Iic n)]
  have hsub : (densityAcceptOne R B A ∪ densityAcceptZero R B A)ᶜ ⊆
      {ω | ∀ m, 1 ≤ m → B < R m ω ∧ R m ω < A} := by
    intro ω hω
    by_contra hex
    simp only [Set.mem_ofPred_eq, not_forall] at hex
    obtain ⟨m, ⟨hm, hout⟩, hmin⟩ : ∃ m, (∃ _ : 1 ≤ m, ¬ (B < R m ω ∧ R m ω < A)) ∧
        ∀ k < m, ¬ ∃ _ : 1 ≤ k, ¬ (B < R k ω ∧ R k ω < A) := by
      classical
      exact ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
    have hcont : ∀ k, 1 ≤ k → k < m → B < R k ω ∧ R k ω < A := fun k hk hkm => by
      by_contra h
      exact hmin k hkm ⟨hk, h⟩
    rw [not_and_or, not_lt, not_lt] at hout
    exact hω (hout.elim (fun h => Or.inr (Set.mem_iUnion.2 ⟨m, hm, hcont, Or.inl h, h⟩))
      fun h => Or.inl (Set.mem_iUnion.2 ⟨m, hm, hcont, Or.inr h, h⟩))
  have hmeas : MeasurableSet (densityAcceptOne R B A ∪ densityAcceptZero R B A) :=
    (MeasurableSet.iUnion fun n => measurableSet_acceptAt hR measurableSet_Ici n).union
      (MeasurableSet.iUnion fun n => measurableSet_acceptAt hR measurableSet_Iic n)
  have h0 := measure_mono_null hsub hN
  rw [prob_compl_eq_zero_iff hmeas] at h0
  simp [measureReal_def, h0]

end Events

variable {P Q : Measure Ω} {X : ℕ → Ω → α} {ν : ∀ n, Measure (Fin n → α)}
  {p₀ : ∀ n, (Fin n → α) → ℝ≥0} {p₁ : ∀ n, (Fin n → α) → ℝ≥0∞} {A B : ℝ≥0}

/-- The ratio as a function of the observations. -/
noncomputable def ratioFun (p₀ : ∀ n, (Fin n → α) → ℝ≥0) (p₁ : ∀ n, (Fin n → α) → ℝ≥0∞) (n : ℕ)
    (x : Fin n → α) : ℝ≥0∞ :=
  if p₀ n x = 0 ∧ p₁ n x = 0 then 1 else p₁ n x / p₀ n x

theorem measurable_ratioFun (h0 : ∀ n, Measurable (p₀ n)) (h1 : ∀ n, Measurable (p₁ n)) (n : ℕ) :
    Measurable (ratioFun p₀ p₁ n) :=
  Measurable.ite ((h0 n (measurableSet_singleton 0)).inter (h1 n (measurableSet_singleton 0)))
    measurable_const ((h1 n).div (h0 n).coe_nnreal_ennreal)

omit [MeasurableSpace α] in
theorem mul_le_of_le_ratioFun {n : ℕ} {x : Fin n → α} (h : (A : ℝ≥0∞) ≤ ratioFun p₀ p₁ n x) :
    (A : ℝ≥0∞) * p₀ n x ≤ p₁ n x := by
  unfold ratioFun at h
  split_ifs at h with h'
  · simp [h'.1]
  · exact ENNReal.mul_le_of_le_div h

omit [MeasurableSpace α] in
theorem le_mul_of_ratioFun_le {n : ℕ} {x : Fin n → α} (h : ratioFun p₀ p₁ n x ≤ B) :
    p₁ n x ≤ (B : ℝ≥0∞) * p₀ n x := by
  unfold ratioFun at h
  split_ifs at h with h'
  · simp [h'.2]
  · by_cases h0 : p₀ n x = 0
    · have h1 : p₁ n x ≠ 0 := fun h1 => h' ⟨h0, h1⟩
      simp [h0, ENNReal.div_zero h1] at h
    · exact (ENNReal.div_le_iff (by exact_mod_cast h0) ENNReal.coe_ne_top).1 h

omit [MeasurableSpace Ω] in
/-- The event that the test stops at `n` with a ratio in `D` is decided by the first `n`
observations. -/
theorem acceptAt_eq_preimage (h0 : ∀ n, Measurable (p₀ n)) (h1 : ∀ n, Measurable (p₁ n))
    {D : Set ℝ≥0∞} (hD : MeasurableSet D) (n : ℕ) :
    ∃ S : Set (Fin n → α), MeasurableSet S ∧ (∀ x ∈ S, ratioFun p₀ p₁ n x ∈ D) ∧
      acceptAt (densityRatio p₀ p₁ X) B A D n = firstObs X n ⁻¹' S := by
  -- the test run on the observations `x`
  let r : ℕ → (Fin n → α) → ℝ≥0∞ := fun m x =>
    if h : m ≤ n then ratioFun p₀ p₁ m (fun i => x (Fin.castLE h i)) else 1
  have hr : ∀ m, Measurable (r m) := by
    intro m
    by_cases h : m ≤ n
    · simp only [r, h, dite_true]
      exact (measurable_ratioFun h0 h1 m).comp
        (Measurable.of_eval fun i => measurable_pi_apply _)
    · simp only [r, h, dite_false]; exact measurable_const
  refine ⟨acceptAt r B A D n, measurableSet_acceptAt hr hD n, fun x hx => ?_, ?_⟩
  · have := hx.2.2.2
    simpa [r] using this
  · have key : ∀ m ≤ n, ∀ ω, r m (firstObs X n ω) = densityRatio p₀ p₁ X m ω := by
      intro m hm ω
      simp only [r, hm, dite_true]
      rfl
    ext ω
    simp only [acceptAt, Set.mem_preimage, Set.mem_ofPred_eq, key n le_rfl]
    refine and_congr_right fun _ => and_congr_left fun _ => ?_
    exact forall_congr' fun m => forall_congr' fun _ => forall_congr' fun hm => by
      rw [key m hm.le]

section Bounds

variable (hP : HasJointDensities P X ν fun n x => p₀ n x) (hQ : HasJointDensities Q X ν p₁)
  (h0 : ∀ n, Measurable (p₀ n))

include hQ h0 in
theorem measurable_densityRatio (hX : ∀ n, Measurable (X n)) (n : ℕ) :
    Measurable (densityRatio p₀ p₁ X n) :=
  (measurable_ratioFun h0 hQ.measurable n).comp (Measurable.of_eval fun i => hX i)

include hP hQ h0

theorem measure_acceptAt (hX : ∀ n, Measurable (X n)) (n : ℕ) :
    A * P (acceptAt (densityRatio p₀ p₁ X) B A (Set.Ici A) n) ≤
        Q (acceptAt (densityRatio p₀ p₁ X) B A (Set.Ici A) n) ∧
      Q (acceptAt (densityRatio p₀ p₁ X) B A (Set.Iic B) n) ≤
        B * P (acceptAt (densityRatio p₀ p₁ X) B A (Set.Iic B) n) := by
  have hf : Measurable (firstObs X n) := Measurable.of_eval fun i => hX i
  have hmeas : ∀ {S : Set (Fin n → α)}, MeasurableSet S →
      P (firstObs X n ⁻¹' S) = ∫⁻ x in S, p₀ n x ∂ν n ∧
        Q (firstObs X n ⁻¹' S) = ∫⁻ x in S, p₁ n x ∂ν n := fun hS => by
    rw [← Measure.map_apply hf hS, ← Measure.map_apply hf hS, (hP.hasLaw n).map_eq,
      (hQ.hasLaw n).map_eq, withDensity_apply _ hS, withDensity_apply _ hS]
    exact ⟨rfl, rfl⟩
  constructor
  · obtain ⟨S, hS, hSD, hE⟩ := acceptAt_eq_preimage (X := X) (A := A) (B := B) h0 hQ.measurable
      (measurableSet_Ici (a := (A : ℝ≥0∞))) n
    rw [hE, (hmeas hS).1, (hmeas hS).2, ← lintegral_const_mul _ (h0 n).coe_nnreal_ennreal]
    exact setLIntegral_mono' hS fun x hx => mul_le_of_le_ratioFun (hSD x hx)
  · obtain ⟨S, hS, hSD, hE⟩ := acceptAt_eq_preimage (X := X) (A := A) (B := B) h0 hQ.measurable
      (measurableSet_Iic (a := (B : ℝ≥0∞))) n
    rw [hE, (hmeas hS).1, (hmeas hS).2, ← lintegral_const_mul _ (h0 n).coe_nnreal_ennreal]
    exact setLIntegral_mono' hS fun x hx => le_mul_of_ratioFun_le (hSD x hx)

omit hP in
theorem measure_iUnion_acceptAt (hX : ∀ n, Measurable (X n)) {D : Set ℝ≥0∞} (hD : MeasurableSet D)
    (μ : Measure Ω) :
    μ (⋃ n, acceptAt (densityRatio p₀ p₁ X) B A D n) =
      ∑' n, μ (acceptAt (densityRatio p₀ p₁ X) B A D n) :=
  measure_iUnion (fun _ _ hmn => Set.disjoint_left.2 fun _ hm hn => hmn (acceptAt_unique hm hn))
    fun n => measurableSet_acceptAt (measurable_densityRatio hQ h0 hX) hD n

/-- **Wald's (3.12)** for densities that may vanish: `A · P₀(accept H₁) ≤ P₁(accept H₁)`. -/
theorem density_accept_one_le (hX : ∀ n, Measurable (X n)) :
    A * P (densityAcceptOne (densityRatio p₀ p₁ X) B A) ≤
      Q (densityAcceptOne (densityRatio p₀ p₁ X) B A) := by
  simp only [densityAcceptOne, measure_iUnion_acceptAt hQ h0 hX measurableSet_Ici,
    ← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun n => (measure_acceptAt hP hQ h0 hX n).1

/-- **Wald's (3.13)** for densities that may vanish: `P₁(accept H₀) ≤ B · P₀(accept H₀)`. -/
theorem density_accept_zero_le (hX : ∀ n, Measurable (X n)) :
    Q (densityAcceptZero (densityRatio p₀ p₁ X) B A) ≤
      B * P (densityAcceptZero (densityRatio p₀ p₁ X) B A) := by
  simp only [densityAcceptZero, measure_iUnion_acceptAt hQ h0 hX measurableSet_Iic,
    ← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun n => (measure_acceptAt hP hQ h0 hX n).2

omit hP in
theorem measureReal_densityAccept_add_le (hX : ∀ n, Measurable (X n)) (hBA : B < A)
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    μ.real (densityAcceptOne (densityRatio p₀ p₁ X) B A) +
      μ.real (densityAcceptZero (densityRatio p₀ p₁ X) B A) ≤ 1 := by
  rw [← measureReal_union (disjoint_densityAccept hBA) (MeasurableSet.iUnion fun n =>
    measurableSet_acceptAt (measurable_densityRatio hQ h0 hX) measurableSet_Iic n)]
  exact measureReal_le_one

/-- **Wald's error bounds (3.14)–(3.21)** for densities that may vanish, independent or not:
`α = P₀(accept H₁)` and `β = P₁(accept H₀)` satisfy `A α ≤ 1 - β` and `β ≤ B (1 - α)`, for any
thresholds `B < A`. Termination is not needed. -/
theorem density_error_bounds [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hX : ∀ n, Measurable (X n)) (hBA : B < A) :
    A * P.real (densityAcceptOne (densityRatio p₀ p₁ X) B A) ≤
        1 - Q.real (densityAcceptZero (densityRatio p₀ p₁ X) B A) ∧
      Q.real (densityAcceptZero (densityRatio p₀ p₁ X) B A) ≤
        B * (1 - P.real (densityAcceptOne (densityRatio p₀ p₁ X) B A)) := by
  have h1 := ENNReal.toReal_mono (measure_ne_top _ _) (density_accept_one_le (A := A) (B := B)
    hP hQ h0 hX)
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _))
    (density_accept_zero_le (A := A) (B := B) hP hQ h0 hX)
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal] at h1 h2
  have h3 := measureReal_densityAccept_add_le hQ h0 hX hBA P
  have h4 := measureReal_densityAccept_add_le hQ h0 hX hBA Q
  simp only [← measureReal_def] at h1 h2
  exact ⟨by linarith, h2.trans (mul_le_mul_of_nonneg_left (by linarith) B.2)⟩

/-- **Wald's choice of thresholds (3.26)–(3.30)** for densities that may vanish: the test with
`A = (1-β)/α`, `B = β/(1-α)` has error probabilities `α'`, `β'` with
`α'/(1-β') ≤ α/(1-β)`, `β'/(1-α') ≤ β/(1-α)`, `α' ≤ α/(1-β)`, `β' ≤ β/(1-α)`, and
`α' + β' ≤ α + β`. -/
theorem density_errors_le_of_wald_thresholds [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hX : ∀ n, Measurable (X n)) {α₀ β₀ : ℝ} (hα : 0 < α₀) (hβ : 0 < β₀) (hαβ : α₀ + β₀ < 1) :
    let A := ((1 - β₀) / α₀).toNNReal
    let B := (β₀ / (1 - α₀)).toNNReal
    let α' := P.real (densityAcceptOne (densityRatio p₀ p₁ X) B A)
    let β' := Q.real (densityAcceptZero (densityRatio p₀ p₁ X) B A)
    α' / (1 - β') ≤ α₀ / (1 - β₀) ∧ β' / (1 - α') ≤ β₀ / (1 - α₀) ∧
      α' ≤ α₀ / (1 - β₀) ∧ β' ≤ β₀ / (1 - α₀) ∧ α' + β' ≤ α₀ + β₀ := by
  intro A B α' β'
  have h1α : 0 < 1 - α₀ := by linarith
  have h1β : 0 < 1 - β₀ := by linarith
  have hA : (A : ℝ) = (1 - β₀) / α₀ := Real.coe_toNNReal _ (div_pos h1β hα).le
  have hB : (B : ℝ) = β₀ / (1 - α₀) := Real.coe_toNNReal _ (div_pos hβ h1α).le
  have hBA : B < A := by
    rw [← NNReal.coe_lt_coe, hA, hB]
    exact ((div_lt_one h1α).2 (by linarith)).trans ((one_lt_div hα).2 (by linarith))
  obtain ⟨h1, h2⟩ := density_error_bounds hP hQ h0 hX hBA
  rw [hA] at h1
  rw [hB] at h2
  change (1 - β₀) / α₀ * α' ≤ 1 - β' at h1
  change β' ≤ β₀ / (1 - α₀) * (1 - α') at h2
  have hα' : 0 ≤ α' := measureReal_nonneg
  have hβ' : 0 ≤ β' := measureReal_nonneg
  have hα1 : α' ≤ 1 := measureReal_le_one
  have hβ1 : β' ≤ 1 := measureReal_le_one
  refine ⟨?_, ?_, errors_le_of_wald_thresholds hα hβ hαβ hα' hβ' h1 h2⟩
  · refine div_le_of_le_mul₀ (by linarith) (div_pos hα h1β).le ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hα] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ h1β]
    linarith
  · exact div_le_of_le_mul₀ (by linarith) (div_pos hβ h1α).le h2

end Bounds

end Sequential
end Statistics
end ExperimentLib
