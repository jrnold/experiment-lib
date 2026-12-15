module

public import ExperimentLib.Statistics.Sequential.GroupSequential.Tail
public import ExperimentLib.Statistics.Sequential.GroupSequential.Canonical

/-!
# Alpha-spending boundaries

Lan and DeMets [landemets1983] choose the one-sided boundaries `c₀, c₁, …` of a group-sequential
test one look at a time: `c_k` is set so that the probability of first crossing at look `k` is
the error newly spent, `A_k - A_{k-1}`, where `A_k = α(t_k)` for a spending function `α(·)`.
Then the probability of crossing by look `k` is exactly `A_k`, whatever the later looks are.

This file does the construction for any real statistics `Y₀, Y₁, …` without atoms and any
nondecreasing cumulative targets `0 ≤ A₀ ≤ A₁ ≤ ⋯ < 1`, so it covers one-sided (`Y = Z`) and
two-sided (`Y = |Z|`) tests and the earlier proposal of Slud and Wei, whose increments are fixed
numbers. A boundary may be `⊤` (no rejection at that look); this is needed when the target
increment is `0`, as for the fixed-sample spending function `α·1{t = 1}`.

## Main definitions

* `Survives Y c k ω`: `Y_j(ω) < c_j` for all `j < k`.
* `solveBoundary g y`: a real `x` with `g x = y` if there is one, else `⊤`.
* `spendingBoundary P Y A`: the boundaries, by recursion on the look.
* `IsSpendingFunction f α`: `f` is nondecreasing on `[0, 1]`, `f 0 = 0` and `f 1 = α`.
* `ldBoundary f t`: the one-sided Lan–DeMets boundaries for the canonical statistics `zStat t`.
* `obfSpending`, `pocockSpending`, `linearSpending`: the spending functions of [landemets1983].

## Main results

* `measureReal_crossBy_spendingBoundary`: the probability of crossing by look `k` is `A_k`.
* `spendingBoundary_congr`: boundary `k` depends only on `Y₀, …, Y_k` and `A₀, …, A_k`.
* `spendingBoundary_unique`: under full support it is the only boundary with these
  crossing probabilities.
* `measureReal_crossBy_ldBoundary`, `ldBoundary_congr`, `ldBoundary_unique`: the canonical
  one-sided case; in particular the boundaries at the first `k + 1` looks depend only on
  `t₀, …, t_k`, not on the number of looks or on later times.
* `isSpendingFunction_obfSpending`, `isSpendingFunction_pocockSpending`,
  `isSpendingFunction_linearSpending`.

## References

* [landemets1983]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace ExperimentLib.Statistics.Sequential.GroupSequential

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### Events -/

/-- Not having crossed the one-sided boundaries before look `k`. -/
def Survives (Y : ℕ → Ω → ℝ) (c : ℕ → WithTop ℝ) (k : ℕ) (ω : Ω) : Prop :=
  ∀ j < k, (Y j ω : WithTop ℝ) < c j

theorem isOpen_coe_lt (c : WithTop ℝ) : IsOpen {r : ℝ | (r : WithTop ℝ) < c} := by
  induction c using WithTop.recTopCoe with
  | top => simp
  | coe a => simp only [WithTop.coe_lt_coe]; exact isOpen_Iio

theorem measurableSet_coe_lt {f : Ω → ℝ} (hf : Measurable f) (c : WithTop ℝ) :
    MeasurableSet {ω | (f ω : WithTop ℝ) < c} :=
  (isOpen_coe_lt c).measurableSet.preimage hf

theorem measurableSet_le_coe {f : Ω → ℝ} (hf : Measurable f) (c : WithTop ℝ) :
    MeasurableSet {ω | c ≤ (f ω : WithTop ℝ)} := by
  have : {ω | c ≤ (f ω : WithTop ℝ)} = {ω | (f ω : WithTop ℝ) < c}ᶜ := by
    ext ω; simp
  rw [this]
  exact (measurableSet_coe_lt hf c).compl

theorem measurableSet_survives {Y : ℕ → Ω → ℝ} (hY : ∀ k, Measurable (Y k))
    (c : ℕ → WithTop ℝ) (k : ℕ) : MeasurableSet {ω | Survives Y c k ω} := by
  have : {ω | Survives Y c k ω} = ⋂ j ∈ Finset.range k, {ω | (Y j ω : WithTop ℝ) < c j} := by
    ext ω; simp [Survives]
  rw [this]
  exact Finset.measurableSet_biInter _ fun j _ => measurableSet_coe_lt (hY j) _

/-- Crossing some boundary at or before look `k`. -/
def CrossesBy (Y : ℕ → Ω → ℝ) (c : ℕ → WithTop ℝ) (k : ℕ) (ω : Ω) : Prop :=
  ∃ j ≤ k, c j ≤ (Y j ω : WithTop ℝ)

omit [MeasurableSpace Ω] in
theorem not_survives_succ_iff {Y : ℕ → Ω → ℝ} {c : ℕ → WithTop ℝ} {k : ℕ} {ω : Ω} :
    ¬ Survives Y c (k + 1) ω ↔ CrossesBy Y c k ω := by
  simp [Survives, CrossesBy]

/-! ### Solving one step -/

open Classical in
/-- A real solution of `g x = y` if there is one, else `⊤` (never reject). -/
noncomputable def solveBoundary (g : ℝ → ℝ) (y : ℝ) : WithTop ℝ :=
  if h : ∃ x : ℝ, g x = y then (h.choose : WithTop ℝ) else ⊤

/-- The increment of a cumulative sequence: `A k - A (k - 1)`, with `A (-1) = 0`. -/
def spendInc (A : ℕ → ℝ) (k : ℕ) : ℝ := A k - prevTime A k

/-- **The Lan–DeMets boundaries.** Boundary `k` solves
`P(Y_j < c_j for j < k, c_k ≤ Y_k) = A_k - A_{k-1}`. -/
noncomputable def spendingBoundary (P : Measure Ω) (Y : ℕ → Ω → ℝ) (A : ℕ → ℝ) :
    ℕ → WithTop ℝ
  | k => solveBoundary
      (fun x : ℝ => P.real {ω | (∀ j (_ : j < k), (Y j ω : WithTop ℝ) <
        spendingBoundary P Y A j) ∧ (x : WithTop ℝ) ≤ Y k ω})
      (spendInc A k)
termination_by k => k

theorem spendingBoundary_eq (P : Measure Ω) (Y : ℕ → Ω → ℝ) (A : ℕ → ℝ) (k : ℕ) :
    spendingBoundary P Y A k = solveBoundary
      (fun x : ℝ => P.real {ω | Survives Y (spendingBoundary P Y A) k ω ∧
        (x : WithTop ℝ) ≤ Y k ω}) (spendInc A k) := by
  rw [spendingBoundary]
  rfl

/-- One step: if the target is in `[0, P(S))` for the survival event `S`, the boundary chosen
by `solveBoundary` spends exactly the target. -/
theorem measureReal_inter_solveBoundary {P : Measure Ω} [IsProbabilityMeasure P] {M : Ω → ℝ}
    (hM : Measurable M) (hatom : ∀ c, P {ω | M ω = c} = 0) {S : Set Ω} (hS : MeasurableSet S)
    {y : ℝ} (hy0 : 0 ≤ y) (hyS : y < P.real S) :
    P.real {ω | ω ∈ S ∧ solveBoundary (fun x : ℝ => P.real {ω | ω ∈ S ∧
      (x : WithTop ℝ) ≤ M ω}) y ≤ (M ω : WithTop ℝ)} = y := by
  set g := fun x : ℝ => P.real {ω | ω ∈ S ∧ (x : WithTop ℝ) ≤ M ω}
  by_cases h : ∃ x : ℝ, g x = y
  · have hsol : solveBoundary g y = (h.choose : WithTop ℝ) := dite_eq_left_of_eq_true (eq_true h)
    rw [hsol]
    exact h.choose_spec
  · have hsol : solveBoundary g y = ⊤ := dite_eq_right_of_eq_false (eq_false h)
    rw [hsol]
    have hempty : {ω | ω ∈ S ∧ (⊤ : WithTop ℝ) ≤ (M ω : WithTop ℝ)} = ∅ := by
      ext ω; simp
    rw [hempty, measureReal_empty]
    rcases hy0.eq_or_lt with hy | hy
    · exact hy
    · exfalso
      obtain ⟨x, hx⟩ := exists_measureReal_inter_le_eq hM hatom hS hy hyS
      exact h ⟨x, by simpa [g, Set.inter_def] using hx⟩

/-! ### Exactness -/

omit [MeasurableSpace Ω] in
theorem setOf_survives_succ (Y : ℕ → Ω → ℝ) (c : ℕ → WithTop ℝ) (k : ℕ) :
    {ω | Survives Y c (k + 1) ω} = {ω | CrossesBy Y c k ω}ᶜ := by
  ext ω
  simp only [mem_ofPred_eq, mem_compl_iff, ← not_survives_succ_iff, not_not]

theorem measurableSet_crossesBy {Y : ℕ → Ω → ℝ} (hY : ∀ k, Measurable (Y k))
    (c : ℕ → WithTop ℝ) (k : ℕ) : MeasurableSet {ω | CrossesBy Y c k ω} := by
  have h := (measurableSet_survives hY c (k + 1)).compl
  rwa [setOf_survives_succ, compl_compl] at h

omit [MeasurableSpace Ω] in
/-- Crossing by look `k` is crossing before `k`, or surviving to `k` and crossing there. -/
theorem setOf_crossesBy_eq (Y : ℕ → Ω → ℝ) (c : ℕ → WithTop ℝ) (k : ℕ) :
    {ω | CrossesBy Y c k ω} =
      {ω | Survives Y c k ω}ᶜ ∪ {ω | Survives Y c k ω ∧ c k ≤ (Y k ω : WithTop ℝ)} := by
  ext ω
  simp only [CrossesBy, Survives, mem_union, mem_compl_iff, mem_ofPred_eq, not_forall, not_lt]
  constructor
  · rintro ⟨j, hj, hcj⟩
    by_cases h : ∀ i < k, (Y i ω : WithTop ℝ) < c i
    · refine Or.inr ⟨h, ?_⟩
      rcases hj.lt_or_eq with hjk | rfl
      · exact absurd hcj (not_le.2 (h j hjk))
      · exact hcj
    · push Not at h
      obtain ⟨i, hi, hci⟩ := h
      exact Or.inl ⟨i, hi, hci⟩
  · rintro (⟨i, hi, hci⟩ | ⟨-, hck⟩)
    · exact ⟨i, hi.le, hci⟩
    · exact ⟨k, le_rfl, hck⟩

section Exact

variable {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} {A : ℕ → ℝ}

theorem prevTime_le_of_monotone (hA : Monotone A) (hA0 : 0 ≤ A 0) (k : ℕ) :
    prevTime A k ≤ A k := by
  cases k with
  | zero => exact hA0
  | succ k => exact hA (Nat.le_succ k)

/-- The step at look `k`: if the survival probability is `1 - A_{k-1}`, the boundary spends
exactly `A_k - A_{k-1}`. -/
theorem measureReal_firstCross_of_survives (hY : ∀ k, Measurable (Y k))
    (hatom : ∀ k c, P {ω | Y k ω = c} = 0) (hA : Monotone A) (hA0 : 0 ≤ A 0)
    (hA1 : ∀ k, A k < 1) {k : ℕ}
    (hS : P.real {ω | Survives Y (spendingBoundary P Y A) k ω} = 1 - prevTime A k) :
    P.real {ω | Survives Y (spendingBoundary P Y A) k ω ∧
      spendingBoundary P Y A k ≤ (Y k ω : WithTop ℝ)} = spendInc A k := by
  have hprev := prevTime_le_of_monotone hA hA0 k
  have h := measureReal_inter_solveBoundary (hY k) (hatom k)
    (measurableSet_survives hY (spendingBoundary P Y A) k) (y := spendInc A k)
    (by simp only [spendInc]; linarith) (by simp only [spendInc]; rw [hS]; linarith [hA1 k])
  rw [← h, spendingBoundary_eq P Y A k]
  rfl

/-- **Exact spending.** If each `Y_k` has no atoms and the cumulative targets satisfy
`0 ≤ A₀ ≤ A₁ ≤ ⋯ < 1`, the probability of crossing by look `k` is exactly `A_k`. -/
theorem measureReal_crossBy_spendingBoundary (hY : ∀ k, Measurable (Y k))
    (hatom : ∀ k c, P {ω | Y k ω = c} = 0) (hA : Monotone A) (hA0 : 0 ≤ A 0)
    (hA1 : ∀ k, A k < 1) (k : ℕ) :
    P.real {ω | CrossesBy Y (spendingBoundary P Y A) k ω} = A k := by
  set c := spendingBoundary P Y A
  have hmeasS := measurableSet_survives hY c
  have hunion : ∀ k, P.real {ω | Survives Y c k ω} = 1 - prevTime A k →
      P.real {ω | CrossesBy Y c k ω} = A k := fun k hS => by
    rw [setOf_crossesBy_eq, measureReal_union
      (Set.disjoint_left.2 fun ω (h1 : ω ∉ {ω | Survives Y c k ω})
        (h2 : ω ∈ {ω | Survives Y c k ω ∧ c k ≤ (Y k ω : WithTop ℝ)}) => h1 h2.1)
      (show MeasurableSet {ω | Survives Y c k ω ∧ c k ≤ (Y k ω : WithTop ℝ)} from
        (hmeasS k).inter (measurableSet_le_coe (hY k) _)),
      measureReal_firstCross_of_survives hY hatom hA hA0 hA1 hS,
      probReal_compl_eq_one_sub (hmeasS k), hS]
    simp only [spendInc]
    ring
  induction k with
  | zero =>
    refine hunion 0 ?_
    have hS0 : {ω | Survives Y c 0 ω} = univ := by ext ω; simp [Survives]
    rw [hS0, probReal_univ]
    simp [prevTime]
  | succ k ih =>
    refine hunion (k + 1) ?_
    rw [setOf_survives_succ, probReal_compl_eq_one_sub (measurableSet_crossesBy hY c k), ih]
    rfl

/-- The survival probability to look `k` is `1 - A_{k-1}`. -/
theorem measureReal_survives_spendingBoundary (hY : ∀ k, Measurable (Y k))
    (hatom : ∀ k c, P {ω | Y k ω = c} = 0) (hA : Monotone A) (hA0 : 0 ≤ A 0)
    (hA1 : ∀ k, A k < 1) (k : ℕ) :
    P.real {ω | Survives Y (spendingBoundary P Y A) k ω} = 1 - prevTime A k := by
  cases k with
  | zero =>
    have hS0 : {ω | Survives Y (spendingBoundary P Y A) 0 ω} = univ := by
      ext ω; simp [Survives]
    rw [hS0, probReal_univ]
    simp [prevTime]
  | succ k =>
    rw [setOf_survives_succ, probReal_compl_eq_one_sub (measurableSet_crossesBy hY _ k),
      measureReal_crossBy_spendingBoundary hY hatom hA hA0 hA1 k]
    rfl

/-- The probability of first crossing at look `k` is `A_k - A_{k-1}`. -/
theorem measureReal_firstCross_spendingBoundary (hY : ∀ k, Measurable (Y k))
    (hatom : ∀ k c, P {ω | Y k ω = c} = 0) (hA : Monotone A) (hA0 : 0 ≤ A 0)
    (hA1 : ∀ k, A k < 1) (k : ℕ) :
    P.real {ω | Survives Y (spendingBoundary P Y A) k ω ∧
      spendingBoundary P Y A k ≤ (Y k ω : WithTop ℝ)} = spendInc A k :=
  measureReal_firstCross_of_survives hY hatom hA hA0 hA1
    (measureReal_survives_spendingBoundary hY hatom hA hA0 hA1 k)

end Exact

/-! ### Dependence on the past only, and uniqueness -/

/-- **Boundary `k` depends only on looks `0, …, k`.** If two sequences of statistics agree up
to look `k` and so do the cumulative targets, the boundaries agree up to look `k`. -/
theorem spendingBoundary_congr (P : Measure Ω) {Y Y' : ℕ → Ω → ℝ} {A A' : ℕ → ℝ} {k : ℕ}
    (hY : ∀ j ≤ k, Y j = Y' j) (hA : ∀ j ≤ k, A j = A' j) :
    ∀ j ≤ k, spendingBoundary P Y A j = spendingBoundary P Y' A' j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    rw [spendingBoundary_eq, spendingBoundary_eq]
    have hinc : spendInc A j = spendInc A' j := by
      simp only [spendInc, hA j hj, prevTime_congr fun i hi => hA i (hi.trans hj)]
    have hsurv : ∀ ω, Survives Y (spendingBoundary P Y A) j ω ↔
        Survives Y' (spendingBoundary P Y' A') j ω := fun ω => by
      refine forall₂_congr fun i hi => ?_
      rw [hY i (hi.le.trans hj), ih i hi (hi.le.trans hj)]
    simp only [hsurv, hY j hj, hinc]

/-- **Uniqueness.** If the statistics give positive probability to every interval on every
survival event, any boundaries with the same per-look crossing probabilities up to look `n`
equal the Lan–DeMets boundaries there. -/
theorem spendingBoundary_unique {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    {A : ℕ → ℝ} (hY : ∀ k, Measurable (Y k)) (hatom : ∀ k c, P {ω | Y k ω = c} = 0)
    (hA : Monotone A) (hA0 : 0 ≤ A 0) (hA1 : ∀ k, A k < 1)
    (hpos : ∀ (c : ℕ → WithTop ℝ) k (x x' : ℝ), x < x' →
      0 < P {ω | Survives Y c k ω ∧ x < Y k ω ∧ Y k ω < x'})
    {c' : ℕ → WithTop ℝ} {n : ℕ}
    (hc' : ∀ k ≤ n, P.real {ω | Survives Y c' k ω ∧ c' k ≤ (Y k ω : WithTop ℝ)} =
      spendInc A k) :
    ∀ k ≤ n, c' k = spendingBoundary P Y A k := by
  set c := spendingBoundary P Y A
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    have hsurv : {ω | Survives Y c' k ω} = {ω | Survives Y c k ω} := by
      ext ω
      exact forall₂_congr fun i hi => by rw [ih i hi (hi.le.trans hk)]
    set S := {ω | Survives Y c k ω}
    have hS : MeasurableSet S := measurableSet_survives hY c k
    -- `h x = P(S ∩ {x ≤ Y_k})`, on `WithTop ℝ`.
    set h : WithTop ℝ → ℝ := fun x => P.real {ω | ω ∈ S ∧ x ≤ (Y k ω : WithTop ℝ)}
    have hc'k : h (c' k) = spendInc A k := by
      rw [← hc' k hk]
      simp only [h, S, ← hsurv]
      rfl
    have hck : h (c k) = spendInc A k :=
      measureReal_firstCross_spendingBoundary hY hatom hA hA0 hA1 k
    -- `h` is positive and strictly decreasing on real arguments, and `0` at `⊤`.
    have hpos' : ∀ x : ℝ, 0 < h x := fun x => by
      have hp := hpos c k x (x + 1) (by linarith)
      have hsub : {ω | Survives Y c k ω ∧ x < Y k ω ∧ Y k ω < x + 1} ⊆
          {ω | ω ∈ S ∧ (x : WithTop ℝ) ≤ (Y k ω : WithTop ℝ)} := fun ω hω =>
        ⟨hω.1, WithTop.coe_le_coe.2 hω.2.1.le⟩
      exact ENNReal.toReal_pos (measure_mono hsub |>.trans_lt' hp |>.ne') (measure_ne_top _ _)
    have hanti : ∀ x x' : ℝ, x < x' → h x' < h x := fun x x' hxx => by
      have hrestrict : ∀ y : ℝ, h y = upperTail (P.restrict S) (Y k) y := fun y => by
        simp only [h, upperTail, WithTop.coe_le_coe]
        rw [measureReal_restrict_apply (measurableSet_le measurable_const (hY k))]
        congr 1
        ext ω; simp [and_comm]
      rw [hrestrict, hrestrict]
      refine upperTail_lt_upperTail (hY k) hxx ?_
      rw [Measure.restrict_apply (show MeasurableSet {ω | x < Y k ω ∧ Y k ω < x'} from
        (measurableSet_lt measurable_const (hY k)).inter (measurableSet_lt (hY k)
          measurable_const))]
      have hp := hpos c k x x' hxx
      convert hp using 2
      ext ω; simp [S, and_comm]
    have htop : h ⊤ = 0 := by
      have : {ω | ω ∈ S ∧ (⊤ : WithTop ℝ) ≤ (Y k ω : WithTop ℝ)} = ∅ := by ext ω; simp
      simp only [h, this, measureReal_empty]
    induction hck' : c k using WithTop.recTopCoe with
    | top =>
      induction hc'' : c' k using WithTop.recTopCoe with
      | top => rfl
      | coe x =>
        rw [hc'', ] at hc'k
        rw [hck', htop] at hck
        exact absurd (hc'k.trans hck.symm) (hpos' x).ne'
    | coe x =>
      induction hc'' : c' k using WithTop.recTopCoe with
      | top =>
        rw [hc'', htop] at hc'k
        rw [hck'] at hck
        exact absurd (hck.trans hc'k.symm) (hpos' x).ne'
      | coe x' =>
        rw [hc''] at hc'k
        rw [hck'] at hck
        congr 1
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · exact absurd (hck.trans hc'k.symm) (hanti x' x hlt).ne
        · exact absurd (hc'k.trans hck.symm) (hanti x x' hlt).ne

end ExperimentLib.Statistics.Sequential.GroupSequential
