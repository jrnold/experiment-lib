/-
Finite counterexamples to Theorems 5 and 6 of Johari, Pekelis & Walsh (arXiv:1512.04922v3) as
printed. Both have `m = 2` experiments with independent p-values and `α = 1/2`.

* `thm5_hitting_fails` (**Theorem 5**): the null p-value is uniform on `{1/4, 1/2, 3/4, 1}` and
  constant in `n`; the other experiment has p-values `0, 1, 0, 0, …`. Stop at `n = 1` if the null
  p-value is `1/4` and at `n = 2` if not. The paper's condition (14), read with its first hitting
  times, holds for the null, so `I` is empty and the printed bound is `α m₀/m = 1/4`. The FDR is
  `3/8`. The second p-value is not monotone in `n`, which Definition 1 allows. The example does not
  contradict the theorem's last sentence (`3/8 ≤ α`).
* `thm6_printed_fails` (**Theorem 6**): `J` is empty, and conditions (16) and (17) are taken with
  `r` as printed. Every p-value is nonincreasing in `n`. The FCR is `9/16 > α`.
-/
module

public import ExperimentLib.Papers.JohariKoomenPekelisWalsh.HittingTimes
public import Mathlib.Probability.Independence.Basic

@[expose] public section

open MeasureTheory Finset ProbabilityTheory
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory

namespace ExperimentLib
namespace JohariKoomenPekelisWalsh

open Statistics.Sequential

namespace Counterexamples

/-! ### The step-up procedure with two hypotheses -/

lemma cnt_two (q : Fin 2 → ℝ) (t : ℝ) :
    cnt q t = (if q 0 ≤ t then 1 else 0) + if q 1 ≤ t then 1 else 0 := by
  rw [cnt, card_filter, Fin.sum_univ_two]

lemma stepUpR_two {c : ℕ → ℝ} {q : Fin 2 → ℝ} (h0 : q 0 ≤ c 2) (h1 : q 1 ≤ c 2) :
    stepUpR c q = 2 := by
  rw [stepUpR_eq_iff]
  refine ⟨le_rfl, ?_, fun k h2 h3 => absurd h2 (not_lt.2 h3)⟩
  simp [cnt_two, h0, h1]

lemma stepUpR_one {c : ℕ → ℝ} {q : Fin 2 → ℝ} (h : q 0 ≤ c 1 ∨ q 1 ≤ c 1)
    (h2 : c 2 < q 0 ∨ c 2 < q 1) : stepUpR c q = 1 := by
  rw [stepUpR_eq_iff]
  refine ⟨by norm_num, ?_, fun k h3 h4 => ?_⟩
  · rw [cnt_two]
    rcases h with h | h <;> simp [h]
  · obtain rfl : k = 2 := by omega
    rw [cnt_two]
    rcases h2 with h | h
    · simp only [not_le.2 h, if_false]
      split_ifs <;> norm_num
    · simp only [not_le.2 h, if_false]
      split_ifs <;> norm_num

/-! ### Theorem 5 -/

/-- The uniform distribution on four points. -/
noncomputable def unif4 : Measure (Fin 4) := (4 : ℝ≥0∞)⁻¹ • Measure.count

instance : IsProbabilityMeasure unif4 := ⟨by
  simp only [unif4, Measure.smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card,
    Fintype.card_fin]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

lemma lintegral_unif4 (f : Fin 4 → ℝ≥0∞) :
    ∫⁻ ω, f ω ∂unif4 = 4⁻¹ * (f 0 + f 1 + f 2 + f 3) := by
  rw [unif4, lintegral_smul_measure, lintegral_count, tsum_fintype, Fin.sum_univ_four, smul_eq_mul]

lemma lintegral_unif4_ofReal {f : Fin 4 → ℝ} (hf : ∀ ω, 0 ≤ f ω) :
    ∫⁻ ω, ENNReal.ofReal (f ω) ∂unif4 = ENNReal.ofReal ((f 0 + f 1 + f 2 + f 3) / 4) := by
  have h4 : (4 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 4) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  have h0 := hf 0
  have h1 := hf 1
  have h2 := hf 2
  have h3 := hf 3
  rw [lintegral_unif4, h4, ← ENNReal.ofReal_add h0 h1, ← ENNReal.ofReal_add (by linarith) h2,
    ← ENNReal.ofReal_add (by linarith) h3, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

/-- If `T ω = n`, the stopped value is the value at `n`. -/
lemma stoppedValue_of_eq {Ω : Type*} (u : ℕ → Ω → ℝ) {T : Ω → WithTop ℕ} {ω : Ω} {n : ℕ}
    (h : T ω = n) : stoppedValue u T ω = u n ω :=
  congrArg (fun t : WithTop ℕ => u t.untopA ω) h

/-- The value `(ω + 1)/4`: uniform on `{1/4, 1/2, 3/4, 1}` under `unif4`. -/
noncomputable def quarter (ω : Fin 4) : ℝ := ((ω : ℕ) + 1) / 4

lemma quarter_mem (ω : Fin 4) : quarter ω ∈ Set.Icc (0 : ℝ) 1 := by
  fin_cases ω <;> norm_num [quarter]

/-- `quarter` is super-uniform. -/
lemma quarter_superuniform {s : ℝ} (hs : 0 ≤ s) : unif4 {ω | quarter ω ≤ s} ≤ ENNReal.ofReal s := by
  have hm : MeasurableSet {ω : Fin 4 | quarter ω ≤ s} := (Set.toFinite _).measurableSet
  have key : unif4 {ω | quarter ω ≤ s} =
      ∫⁻ ω, ENNReal.ofReal (if quarter ω ≤ s then 1 else 0) ∂unif4 := by
    rw [← lintegral_indicator_one hm]
    refine lintegral_congr fun ω => ?_
    by_cases h : quarter ω ≤ s <;> simp [Set.indicator, h]
  rw [key, lintegral_unif4_ofReal fun ω => by split_ifs <;> norm_num]
  have e0 : quarter 0 = 1 / 4 := by norm_num [quarter]
  have e1 : quarter 1 = 1 / 2 := by norm_num [quarter]
  have e2 : quarter 2 = 3 / 4 := by norm_num [quarter]
  have e3 : quarter 3 = 1 := by norm_num [quarter]
  rw [e0, e1, e2, e3]
  refine ENNReal.ofReal_le_ofReal ?_
  split_ifs <;> linarith

/-- A p-value that is constant in `n` and super-uniform is always valid, for any filtration that
knows it from the start. -/
lemma isAlwaysValid_const {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    {P : Ω → ℝ} (hP : Measurable P) (h01 : ∀ ω, P ω ∈ Set.Icc (0 : ℝ) 1)
    (hs : ∀ s, 0 ≤ s → μ {ω | P ω ≤ s} ≤ ENNReal.ofReal s) :
    IsAlwaysValidPValue (Filtration.const ℕ m0 le_rfl) μ fun _ => P :=
  isAlwaysValidPValue_iff.2 ⟨fun _ => h01, fun _ => hP, fun s h0 _ => by simpa using hs s h0⟩

/-- The two p-value processes: a constant uniform one (the null), and `0, 1, 0, 0, …`. -/
noncomputable def p5 (j : Fin 2) (n : ℕ) (ω : Fin 4) : ℝ :=
  if j = 0 then quarter ω else if n = 1 then 1 else 0

/-- Stop at `n = 1` if the null p-value is `1/4`, and at `n = 2` otherwise. -/
def T5 (ω : Fin 4) : WithTop ℕ := if ω = 0 then ((1 : ℕ) : WithTop ℕ) else ((2 : ℕ) : WithTop ℕ)

/-- The filtration that knows the outcome from the start. -/
def 𝒢5 : Filtration ℕ (inferInstance : MeasurableSpace (Fin 4)) := Filtration.const ℕ _ le_rfl

/-- The BH-I levels `αk/m` with `α = 1/2` and `m = 2`. -/
noncomputable def cHalf (k : ℕ) : ℝ := 1 / 2 / ((2 : ℕ) : ℝ) * k

lemma cHalf_one : cHalf 1 = 1 / 4 := by norm_num [cHalf]

lemma cHalf_two : cHalf 2 = 1 / 2 := by norm_num [cHalf]

lemma cHalf_mono : Monotone cHalf := fun _ _ h =>
  mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by norm_num)

lemma cHalf_nonneg (k : ℕ) : 0 ≤ cHalf k := by unfold cHalf; positivity

/-- The null's leave-one-out count: the other experiment is rejected at every time but `n = 1`. -/
lemma othersCount_p5 (n : ℕ) (ω : Fin 4) :
    othersCount cHalf ∅ p5 0 0 n ω = if n = 1 then 0 else 1 := by
  rw [othersCount, empty_union, card_erase_of_mem (mem_stepUpRej_update_zero cHalf_nonneg _ _),
    stepUp_card cHalf_mono]
  by_cases hn : n = 1
  · rw [stepUpR_one (Or.inl (by simp [cHalf_one])) (Or.inr (by norm_num [cHalf_two, p5, hn]))]
    simp [hn]
  · rw [stepUpR_two (by simp [cHalf_two]) (by simp [cHalf_two, p5, hn])]
    simp [hn]

/-- The paper's condition (14) for the null, with its first hitting times: the sum is at most
`1`. The window of `r = 1` is empty, because the count of the others starts at `1`. -/
lemma cond5 : ∑ r ∈ Icc (1 : ℕ) 2, unif4[looWindow cHalf p5 T5 0 (r - 1) |
    hitBy (p5 0) T5 (1 / 2 / ((2 : ℕ) : ℝ) * r)] ≤ 1 := by
  have hempty : looWindow cHalf p5 T5 0 0 = ∅ := by
    ext ω
    simp only [Set.mem_empty_iff_false, iff_false, looWindow, othersWindow, mem_window_iff]
    rintro ⟨n, -, -, h⟩
    have := h 0 (Nat.zero_le n)
    rw [othersCount_p5] at this
    norm_num at this
  rw [show Icc (1 : ℕ) 2 = {1, 2} from rfl, sum_pair (by norm_num)]
  simp only [Nat.sub_self, hempty, measure_empty, zero_add]
  exact prob_le_one

/-- The rejection sets at the stopping time. -/
lemma fdp5 (ω : Fin 4) : fdp {0} (stepUpRej cHalf fun i => stoppedValue (p5 i) T5 ω) =
    if ω = 0 then 1 else if ω = 1 then 1 / 2 else 0 := by
  have hq : (fun i => stoppedValue (p5 i) T5 ω) =
      fun i : Fin 2 => if i = 0 then quarter ω else if ω = 0 then 1 else 0 := by
    funext i
    by_cases h : ω = 0
    · rw [stoppedValue_of_eq _ (show T5 ω = ((1 : ℕ) : WithTop ℕ) by simp [T5, h])]
      fin_cases i <;> simp [p5, h]
    · rw [stoppedValue_of_eq _ (show T5 ω = ((2 : ℕ) : WithTop ℕ) by simp [T5, h])]
      fin_cases i <;> simp [p5, h]
  rw [hq]
  unfold fdp stepUpRej
  fin_cases ω
  · rw [stepUpR_one (Or.inl (by norm_num [quarter, cHalf_one]))
      (Or.inr (by norm_num [cHalf_two]))]
    simp [cHalf_one, quarter, filter_insert, filter_singleton, Fin.univ_succ]
    norm_num
  · rw [stepUpR_two (by norm_num [quarter, cHalf_two]) (by norm_num [cHalf_two])]
    simp [cHalf_two, quarter, filter_insert, filter_singleton, Fin.univ_succ]
    norm_num
  · rw [stepUpR_one (Or.inr (by norm_num [cHalf_one]))
      (Or.inl (by norm_num [quarter, cHalf_two]))]
    simp [cHalf_one, quarter, filter_insert, filter_singleton, Fin.univ_succ]
    norm_num
  · rw [stepUpR_one (Or.inr (by norm_num [cHalf_one]))
      (Or.inl (by norm_num [quarter, cHalf_two]))]
    simp [cHalf_one, quarter, filter_insert, filter_singleton, Fin.univ_succ]
    norm_num

/-- The FDR is `3/8`. -/
lemma fdr5 : stepUpFDR unif4 cHalf {0} p5 T5 = ENNReal.ofReal (3 / 8) := by
  have hT : {ω | T5 ω ≠ ⊤} = Set.univ := by
    ext ω
    by_cases h : ω = 0 <;> simp [T5, h]
  rw [stepUpFDR, hT]
  simp only [Set.indicator_univ, fdp5]
  rw [lintegral_unif4_ofReal fun ω => by split_ifs <;> norm_num]
  norm_num

/-- **Theorem 5 is false as printed.** There are two independent p-value processes, the first a
true null and always valid, the second non-null (so validity asks nothing of it under this law),
and a stopping time `T` such that the null satisfies the paper's
condition (14), read with the first hitting times of Definition 4. So `I` is empty, `m₀/m = 1/2`
and the printed bound at `α = 1/2` is `α m₀/m = 1/4`, but BH-I at `T` has FDR `3/8`. -/
theorem thm5_hitting_fails :
    (∀ j, IsAlwaysValidPValue 𝒢5 unif4 (p5 j) ∨ j ≠ 0) ∧ (∀ j, Adapted 𝒢5 (p5 j)) ∧
      IndepFun (fun ω n => p5 0 n ω) (fun ω n => p5 1 n ω) unif4 ∧ IsStoppingTime 𝒢5 T5 ∧
      (∑ r ∈ Icc (1 : ℕ) 2, unif4[looWindow (fun k => 1 / 2 / ((2 : ℕ) : ℝ) * k) p5 T5 0 (r - 1) |
        hitBy (p5 0) T5 (1 / 2 / ((2 : ℕ) : ℝ) * r)] ≤ 1) ∧
      ENNReal.ofReal (1 / 2 * (((({0} : Finset (Fin 2)).card : ℕ) : ℝ) / ((2 : ℕ) : ℝ))) <
        stepUpFDR unif4 (fun k => 1 / 2 / ((2 : ℕ) : ℝ) * k) {0} p5 T5 := by
  have hdisc : ∀ f : Fin 4 → ℝ, Measurable f := fun f => measurable_of_finite f
  refine ⟨fun j => ?_, fun j n => hdisc _, ?_, fun n =>
    (Set.toFinite _ : Set.Finite {ω | T5 ω ≤ n}).measurableSet, cond5, ?_⟩
  · by_cases hj : j = 0
    · left
      subst hj
      have : p5 0 = fun _ => quarter := by funext n ω; simp [p5]
      rw [this]
      exact isAlwaysValid_const (hdisc _) quarter_mem fun s hs => quarter_superuniform hs
    · exact Or.inr hj
  · have : (fun (ω : Fin 4) (n : ℕ) => p5 1 n ω) = fun _ n => if n = 1 then 1 else 0 := by
      funext ω n; simp [p5]
    rw [this]
    exact indepFun_const_right _ _
  · refine lt_of_lt_of_eq ?_ fdr5.symm
    rw [ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
    norm_num

/-! ### Theorem 6 -/

/-- Two independent uniform draws from four points. -/
noncomputable def unif16 : Measure (Fin 4 × Fin 4) := unif4.prod unif4

instance : IsProbabilityMeasure unif16 := by unfold unif16; infer_instance

/-- The reported p-values: the first experiment's is constant, the second's is `1, 0, 0, …`. -/
noncomputable def p6 (j : Fin 2) (n : ℕ) (ω : Fin 4 × Fin 4) : ℝ :=
  if j = 0 then quarter ω.1 else if n = 0 then 1 else 0

/-- The p-values of the true parameters, two independent uniforms constant in `n`. The first
experiment is a true null, so its two p-values agree. -/
noncomputable def g6 (j : Fin 2) (_n : ℕ) (ω : Fin 4 × Fin 4) : ℝ :=
  if j = 0 then quarter ω.1 else quarter ω.2

/-- Stop at `n = 0` if the first p-value is `1/4`, and at `n = 1` otherwise. -/
def T6 (ω : Fin 4 × Fin 4) : WithTop ℕ :=
  if ω.1 = 0 then ((0 : ℕ) : WithTop ℕ) else ((1 : ℕ) : WithTop ℕ)

/-- The filtration that knows the outcome from the start. -/
def 𝒢6 : Filtration ℕ (inferInstance : MeasurableSpace (Fin 4 × Fin 4)) :=
  Filtration.const ℕ _ le_rfl

/-- Conditions (16) and (17) as printed, with `r` other experiments selected: with `m = 2` and
`J = ∅` at most one other experiment can be, so only `r = 1` contributes. -/
lemma cond6 (i : Fin 2) (v : ℝ) : ∑ r ∈ Icc (1 : ℕ) 2, unif16[othersWindow cHalf ∅ p6 T6 i v r |
    hitBy (g6 i) T6 (1 / 2 / ((2 : ℕ) : ℝ) * r)] ≤ 1 := by
  have hempty : othersWindow cHalf ∅ p6 T6 i v 2 = ∅ := by
    ext ω
    simp only [Set.mem_empty_iff_false, iff_false, othersWindow, mem_window_iff]
    rintro ⟨n, -, ⟨k, -, h⟩, -⟩
    have h1 : othersCount cHalf ∅ p6 i v k ω ≤ 1 := by
      unfold othersCount
      refine (card_le_card (erase_subset_erase i (subset_univ _))).trans ?_
      rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
    omega
  rw [show Icc (1 : ℕ) 2 = {1, 2} from rfl, sum_pair (by norm_num), hempty, measure_empty,
    add_zero]
  exact prob_le_one

/-- The false coverage proportion at the stopping time. -/
lemma fcp6 (ω : Fin 4 × Fin 4) :
    fcp cHalf ∅ (fun j => stoppedValue (p6 j) T6 ω)
      {x | ω ∈ hitLe (g6 x.1) T6 (cHalf x.2)} =
    if ω.1 = 0 then 1 else if ω.1 = 1 then (1 + if ω.2 = 0 ∨ ω.2 = 1 then 1 else 0) / 2
      else if ω.2 = 0 then 1 else 0 := by
  obtain ⟨a, b⟩ := ω
  have hq : (fun i => stoppedValue (p6 i) T6 (a, b)) =
      fun i : Fin 2 => if i = 0 then quarter a else if a = 0 then 1 else 0 := by
    funext i
    by_cases h : a = 0
    · rw [stoppedValue_of_eq _ (show T6 (a, b) = ((0 : ℕ) : WithTop ℕ) by simp [T6, h])]
      fin_cases i <;> simp [p6, h]
    · rw [stoppedValue_of_eq _ (show T6 (a, b) = ((1 : ℕ) : WithTop ℕ) by simp [T6, h])]
      fin_cases i <;> simp [p6, h]
  have hnc : ∀ (i : Fin 2) (r : ℕ), (a, b) ∈ hitLe (g6 i) T6 (cHalf r) ↔
      (if i = 0 then quarter a else quarter b) ≤ cHalf r := by
    intro i r
    simp only [hitLe, Set.mem_ofPred_eq, g6]
    refine ⟨fun ⟨_, _, h⟩ => h, fun h => ?_⟩
    by_cases h0 : a = 0
    · exact ⟨0, by simp [T6, h0], h⟩
    · exact ⟨1, by simp [T6, h0], h⟩
  have hS : ∀ q : Fin 2 → ℝ, stepUpRej cHalf q =
      univ.filter fun i => q i ≤ cHalf (stepUpR cHalf q) := fun _ => rfl
  rw [hq]
  unfold fcp fcrIndex
  simp only [Set.indicator, Set.mem_ofPred_eq, hnc, empty_union]
  fin_cases a
  · have hR := stepUpR_one (c := cHalf)
      (q := fun i : Fin 2 => if i = 0 then quarter 0 else if (0 : Fin 4) = 0 then 1 else 0)
      (Or.inl (by norm_num [quarter, cHalf_one])) (Or.inr (by norm_num [cHalf_two]))
    have hrej : stepUpRej cHalf
        (fun i : Fin 2 => if i = 0 then quarter 0 else if (0 : Fin 4) = 0 then 1 else 0) = {0} := by
      rw [hS, hR]
      ext i
      fin_cases i <;> norm_num [quarter, cHalf_one]
    simp only [Fin.zero_eta, Fin.isValue] at hR hrej ⊢
    rw [hrej, hR]
    simp only [sum_singleton, card_singleton, mem_singleton, if_true]
    norm_num [quarter, cHalf_one]
  · have hR := stepUpR_two (c := cHalf)
      (q := fun i : Fin 2 => if i = 0 then quarter 1 else if (1 : Fin 4) = 0 then 1 else 0)
      (by norm_num [quarter, cHalf_two]) (by norm_num [cHalf_two])
    have hrej : stepUpRej cHalf
        (fun i : Fin 2 => if i = 0 then quarter 1 else if (1 : Fin 4) = 0 then 1 else 0) =
          {0, 1} := by
      rw [hS, hR]
      ext i
      fin_cases i <;> norm_num [quarter, cHalf_two]
    simp only [Fin.mk_one, Fin.isValue] at hR hrej ⊢
    rw [hrej, hR]
    simp only [sum_pair (zero_ne_one' (Fin 2)), card_pair (zero_ne_one' (Fin 2)), mem_insert,
      mem_singleton, true_or, or_true, if_true]
    fin_cases b <;> norm_num [quarter, cHalf_two]
  · have hR := stepUpR_one (c := cHalf)
      (q := fun i : Fin 2 => if i = 0 then quarter 2 else if (2 : Fin 4) = 0 then 1 else 0)
      (Or.inr (by norm_num [cHalf_one])) (Or.inl (by norm_num [quarter, cHalf_two]))
    have hrej : stepUpRej cHalf
        (fun i : Fin 2 => if i = 0 then quarter 2 else if (2 : Fin 4) = 0 then 1 else 0) = {1} := by
      rw [hS, hR]
      ext i
      fin_cases i <;> norm_num [quarter, cHalf_one]
    simp only [Fin.reduceFinMk, Fin.isValue] at hR hrej ⊢
    rw [hrej, hR]
    simp only [sum_singleton, card_singleton, mem_singleton, if_true]
    fin_cases b <;> norm_num [quarter, cHalf_one]
  · have hR := stepUpR_one (c := cHalf)
      (q := fun i : Fin 2 => if i = 0 then quarter 3 else if (3 : Fin 4) = 0 then 1 else 0)
      (Or.inr (by norm_num [cHalf_one])) (Or.inl (by norm_num [quarter, cHalf_two]))
    have hrej : stepUpRej cHalf
        (fun i : Fin 2 => if i = 0 then quarter 3 else if (3 : Fin 4) = 0 then 1 else 0) = {1} := by
      rw [hS, hR]
      ext i
      fin_cases i <;> norm_num [quarter, cHalf_one]
    simp only [Fin.reduceFinMk, Fin.isValue] at hR hrej ⊢
    rw [hrej, hR]
    simp only [sum_singleton, card_singleton, mem_singleton, if_true]
    fin_cases b <;> norm_num [quarter, cHalf_one]

/-- The FCR is `9/16`. -/
lemma fcr6 : fcrOn unif16 cHalf ∅ {ω | T6 ω ≠ ⊤} (fun ω j => stoppedValue (p6 j) T6 ω)
    (fun i r => hitLe (g6 i) T6 (cHalf r)) = ENNReal.ofReal (9 / 16) := by
  have hT : {ω | T6 ω ≠ ⊤} = Set.univ := by
    ext ω
    by_cases h : ω.1 = 0 <;> simp [T6, h]
  rw [fcrOn, hT]
  simp only [Set.indicator_univ, fcp6]
  rw [unif16, lintegral_prod _ (measurable_of_finite _).aemeasurable]
  have hin : ∀ a : Fin 4, ∫⁻ b, ENNReal.ofReal (if a = 0 then 1 else if a = 1 then
      (1 + if b = 0 ∨ b = 1 then 1 else 0) / 2 else if b = 0 then 1 else 0) ∂unif4 =
      ENNReal.ofReal (if a = 0 then 1 else if a = 1 then 3 / 4 else 1 / 4) := by
    intro a
    rw [lintegral_unif4_ofReal fun ω => by split_ifs <;> norm_num]
    congr 1
    fin_cases a <;> norm_num
  simp only [hin]
  rw [lintegral_unif4_ofReal fun ω => by split_ifs <;> norm_num]
  norm_num

/-- **Theorem 6 is false as printed.** There are two independent experiments, with always valid
p-values that are nonincreasing in `n`, and a stopping time `T`, such that conditions (16) and (17)
hold for every `i` with `J = ∅` when they are read as printed, with `r` other experiments selected.
At `α = 1/2` the corrected intervals at `T` have FCR `9/16 > α(1 + 0/2)`. -/
theorem thm6_printed_fails :
    (∀ j, IsAlwaysValidPValue 𝒢6 unif16 (g6 j)) ∧ (∀ n ω, p6 0 n ω = g6 0 n ω) ∧
      (∀ j, Adapted 𝒢6 (p6 j)) ∧ (∀ j n ω, p6 j n ω ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ j ω, Antitone fun n => p6 j n ω) ∧
      IndepFun (fun ω n => (p6 0 n ω, g6 0 n ω)) (fun ω n => (p6 1 n ω, g6 1 n ω)) unif16 ∧
      IsStoppingTime 𝒢6 T6 ∧
      (∀ i, ∀ v ∈ ({0, 1} : Set ℝ),
        ∑ r ∈ Icc (1 : ℕ) 2,
          unif16[othersWindow (fun k => 1 / 2 / ((2 : ℕ) : ℝ) * k) ∅ p6 T6 i v r |
          hitBy (g6 i) T6 (1 / 2 / ((2 : ℕ) : ℝ) * r)] ≤ 1) ∧
      ENNReal.ofReal (1 / 2) < fcrOn unif16 (fun k => 1 / 2 / ((2 : ℕ) : ℝ) * k) ∅
        {ω | T6 ω ≠ ⊤} (fun ω j => stoppedValue (p6 j) T6 ω)
        (fun i r => hitLe (g6 i) T6 (1 / 2 / ((2 : ℕ) : ℝ) * r)) := by
  have hdisc : ∀ f : Fin 4 × Fin 4 → ℝ, Measurable f := fun f => measurable_of_finite f
  refine ⟨fun j => ?_, fun n ω => by simp [p6, g6], fun j n => hdisc _, fun j n ω => ?_,
    fun j ω => ?_, ?_, fun n =>
    (Set.toFinite _ : Set.Finite {ω | T6 ω ≤ n}).measurableSet, fun i v _ => cond6 i v, ?_⟩
  · refine isAlwaysValid_const (P := fun ω => if j = 0 then quarter ω.1 else quarter ω.2)
      (hdisc _) (fun ω => ?_) fun s hs => ?_
    · by_cases hj : j = 0 <;> simp only [hj, if_true, if_false] <;> exact quarter_mem _
    · have hm : MeasurableSet {a : Fin 4 | quarter a ≤ s} := (Set.toFinite _).measurableSet
      by_cases hj : j = 0
      · simp only [hj, if_true]
        have := (measurePreserving_fst (μ := unif4) (ν := unif4)).measure_preimage
          hm.nullMeasurableSet
        exact this.trans_le (quarter_superuniform hs)
      · simp only [hj, if_false]
        have := (measurePreserving_snd (μ := unif4) (ν := unif4)).measure_preimage
          hm.nullMeasurableSet
        exact this.trans_le (quarter_superuniform hs)
  · by_cases hj : j = 0
    · simp only [p6, hj, if_true]; exact quarter_mem _
    · simp only [p6, hj, if_false]; split_ifs <;> norm_num
  · intro n n' hn
    by_cases hj : j = 0
    · simp [p6, hj]
    · simp only [p6, hj, if_false]
      by_cases h0 : n = 0
      · rw [if_pos h0]; split_ifs <;> norm_num
      · rw [if_neg h0, if_neg (by omega)]
  · have h : IndepFun (Prod.fst : Fin 4 × Fin 4 → Fin 4) Prod.snd unif16 := indepFun_prod₀
      aemeasurable_id aemeasurable_id
    have h1 := h.comp (φ := fun a (_ : ℕ) => (quarter a, quarter a))
      (ψ := fun b (n : ℕ) => ((if n = 0 then (1 : ℝ) else 0), quarter b))
      (measurable_of_finite _) (measurable_of_finite _)
    exact h1
  · refine lt_of_lt_of_eq ?_ fcr6.symm
    rw [ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
    norm_num

end Counterexamples
end JohariKoomenPekelisWalsh
end ExperimentLib
