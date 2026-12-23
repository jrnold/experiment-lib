/-
Always valid p-values and confidence sequences (Johari, Pekelis & Walsh, arXiv:1512.04922v3,
§4).

Definition 1 (`IsAlwaysValidPValue`), anytime validity (`IsAnytimeValid`), their equivalence
(`isAlwaysValidPValue_iff`) and the supermartingale p-value `mPValue` with
`mPValue_isAlwaysValid` are general and live in `Statistics/Sequential/AlwaysValid.lean`.

Definitions:
* `confSeq p α n ω = {θ | α < p θ n ω}`: the confidence set obtained by inverting a family of
  p-value processes (**Proposition 1**). `IsAlwaysValidCI` is **Definition 2**.

Results:
* `confSeq_coverage_stopping`, `confSeq_isAlwaysValidCI`, `confSeq_coverage_uniform`:
  Proposition 1, at a stopping time and uniformly in time.
* `seqPValue_isAlwaysValid`, `seqPValue_anytime`, `seqPValue_anytime_ae`: **Theorem 1(1)**, the
  p-value `inf {α : T(α) ≤ n, δ(α) = 1}` of a sequential test is always valid.
* `pTest_isSequentialTest`: **Theorem 1(2)**, the test `T̃(α) = inf {n : p_n ≤ α}` recovered from
  an always valid p-value. `pTest_seqPValue_le`, `le_pTest_seqPValue` and `seqPValue_pTest`
  are the two round trips; the paper's `T̃ = T` needs `T(·)` right-continuous in `α`
  (`pTest_seqPValue_eq`, `pTest_rightContinuous`).
  `seqPValue_pTest_le` is the minimality claim of the remark after Theorem 1.
* `threshold_isSequentialTest`, `seqPValue_threshold`: the test that stops when a nonnegative
  supermartingale reaches `1/α` (the mSPRT, eqs. (8)–(9)) is a sequential test, and its
  Theorem 1(1) p-value is `mPValue`. `pTest_mPValue`: for it the round trip is exact.
-/
module

public import ExperimentLib.Statistics.Sequential.AlwaysValid

@[expose] public section

open MeasureTheory Finset Filter Topology
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory

namespace ExperimentLib
namespace JohariKoomenPekelisWalsh

open Statistics.Sequential Probability.Martingale

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {𝒢 : Filtration ℕ m0}

/-! ### Confidence sequences (Definition 2, Proposition 1) -/

variable {Θ : Type*}

/-- The confidence set at time `n` from a family of p-value processes, one per null value:
`CI_n = {θ | α < p^θ_n}` (**Proposition 1**). -/
def confSeq (p : Θ → ℕ → Ω → ℝ) (α : ℝ) (n : ℕ) (ω : Ω) : Set Θ := {θ | α < p θ n ω}

/-- **Proposition 1.** If `p^θ` is an always valid p-value process under `P θ` for every `θ`,
then `CI_n = {θ | α < p^θ_n}` covers the true `θ` at every stopping time `T` with probability at
least `1 − α`: `P_θ(T < ∞, θ ∉ CI_T) ≤ α`. -/
theorem confSeq_coverage_stopping (P : Θ → Measure Ω) (p : Θ → ℕ → Ω → ℝ)
    (hp : ∀ θ, IsAlwaysValidPValue 𝒢 (P θ) (p θ)) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (θ : Θ) (T : Ω → WithTop ℕ) (hT : IsStoppingTime 𝒢 T) :
    P θ {ω | ∃ n : ℕ, T ω = n ∧ θ ∉ confSeq p α n ω} ≤ ENNReal.ofReal α := by
  have h := (hp θ).valid T hT α hα0 hα1
  refine le_trans (measure_mono ?_) h
  rintro ω ⟨n, hn, hθ⟩
  exact ⟨n, hn, not_lt.1 hθ⟩

/-- **Definition 2** (always valid `(1 − α)`-level confidence interval process): for every `θ`
and every stopping time `T`, `P_θ(T < ∞, θ ∉ CI_T) ≤ α`. -/
def IsAlwaysValidCI (𝒢 : Filtration ℕ m0) (P : Θ → Measure Ω) (CI : ℕ → Ω → Set Θ) (α : ℝ) :
    Prop :=
  ∀ (θ : Θ) (T : Ω → WithTop ℕ), IsStoppingTime 𝒢 T →
    P θ {ω | ∃ n : ℕ, T ω = n ∧ θ ∉ CI n ω} ≤ ENNReal.ofReal α

/-- **Proposition 1** in the terms of Definition 2: `CI_n = {θ | α < p^θ_n}` is an always valid
`(1 − α)`-level confidence interval process. -/
theorem confSeq_isAlwaysValidCI (P : Θ → Measure Ω) (p : Θ → ℕ → Ω → ℝ)
    (hp : ∀ θ, IsAlwaysValidPValue 𝒢 (P θ) (p θ)) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    IsAlwaysValidCI 𝒢 P (confSeq p α) α :=
  fun θ T hT => confSeq_coverage_stopping P p hp hα0 hα1 θ T hT

/-- **Proposition 1, uniform in time.** Under the same hypotheses the confidence sequence covers
`θ` at all times simultaneously with probability at least `1 − α`. -/
theorem confSeq_coverage_uniform (P : Θ → Measure Ω) (p : Θ → ℕ → Ω → ℝ)
    (hp : ∀ θ, IsAlwaysValidPValue 𝒢 (P θ) (p θ)) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (θ : Θ) :
    P θ {ω | ∃ n, θ ∉ confSeq p α n ω} ≤ ENNReal.ofReal α := by
  have h := ((isAlwaysValidPValue_iff.1 (hp θ)).2.2) α hα0 hα1
  refine le_trans (measure_mono ?_) h
  rintro ω ⟨n, hθ⟩
  exact ⟨n, not_lt.1 hθ⟩

/-- Confidence sequences from nonnegative supermartingales: if for every `θ` the process `M θ`
is a nonnegative `P θ`-supermartingale with `E M θ 0 ≤ 1`, the set
`{θ | max_{k ≤ n} M θ k < 1/α}` contains the true `θ` at all times with probability at
least `1 − α`. -/
theorem supermartingale_confSeq (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    (M : Θ → ℕ → Ω → ℝ) (hsup : ∀ θ, Supermartingale (M θ) 𝒢 (P θ)) (hnn : ∀ θ, 0 ≤ M θ)
    (h0 : ∀ θ, (P θ)[M θ 0] ≤ 1) {α : ℝ} (hα0 : 0 < α) (θ : Θ) :
    P θ {ω | ∃ n, 1 / α ≤ runMax (M θ) n ω} ≤ ENNReal.ofReal α := by
  calc P θ {ω | ∃ n, 1 / α ≤ runMax (M θ) n ω} ≤ P θ {ω | ∃ k, 1 / α ≤ M θ k ω} := by
        refine measure_mono ?_
        rintro ω ⟨n, hn⟩
        obtain ⟨k, _, hk⟩ := (le_runMax_iff _ n ω _).1 hn
        exact ⟨k, hk⟩
    _ ≤ ENNReal.ofReal (1 / (1 / α)) := ville_prob (hsup θ) (hnn θ) (h0 θ) (by positivity)
    _ = ENNReal.ofReal α := by rw [one_div_one_div]

/-! ### Theorem 1: sequential tests and always valid p-values -/

/-- **Section 3, sequential test.** A family of decision rules `(T(α), δ(α))`, `α ∈ (0,1)`:
`T(α)` is a (possibly infinite) stopping time, `δ(α)` is measurable with respect to the past at
`T(α)`, and `δ(α) = 0` almost surely where `T(α) = ∞`. The rules are nested in `α` and of size
at most `α`.

Nesting is asked at every sample point, where the paper asks for almost-sure nesting.
`seqPValue_anytime_ae` covers nesting off one null set, and
`Counterexamples.not_isAnytimeValid_of_ae_nesting` shows that nesting of each pair off a
pair-dependent null set is not enough for Theorem 1(1). -/
structure IsSequentialTest (𝒢 : Filtration ℕ m0) (μ : Measure Ω) (T : ℝ → Ω → WithTop ℕ)
    (δ : ℝ → Ω → Bool) : Prop where
  isStoppingTime : ∀ α, 0 < α → α < 1 → IsStoppingTime 𝒢 (T α)
  measurable_past : ∀ α (h0 : 0 < α) (h1 : α < 1),
    MeasurableSet[(isStoppingTime α h0 h1).measurableSpace] {ω | δ α ω = true}
  δ_eq_false : ∀ α, 0 < α → α < 1 → ∀ᵐ ω ∂μ, T α ω = ⊤ → δ α ω = false
  T_anti : ∀ ω α β, 0 < α → α ≤ β → β < 1 → T β ω ≤ T α ω
  δ_mono : ∀ ω α β, 0 < α → α ≤ β → β < 1 → δ α ω = true → δ β ω = true
  typeI : ∀ α, 0 < α → α < 1 → μ {ω | δ α ω = true} ≤ ENNReal.ofReal α

/-- The event `{T(α) ≤ n, δ(α) = 1}` that a sequential test has rejected by time `n` belongs to
`𝒢 n`. -/
lemma IsSequentialTest.measurableSet_rejected {T : ℝ → Ω → WithTop ℕ} {δ : ℝ → Ω → Bool}
    (h : IsSequentialTest 𝒢 μ T δ) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (n : ℕ) :
    MeasurableSet[𝒢 n] {ω | T α ω ≤ n ∧ δ α ω = true} := by
  have h2 := (((h.isStoppingTime α h0 h1).measurableSet _).1 (h.measurable_past α h0 h1)).2 n
  convert h2 using 1
  ext ω
  exact and_comm

/-- If the test rejects exactly when it stops, `δ = 1{T < ∞}`, then `δ` is measurable with
respect to the past at `T`. -/
lemma measurableSet_past_of_iff {T : Ω → WithTop ℕ} (hT : IsStoppingTime 𝒢 T) {δ : Ω → Bool}
    (hδ : ∀ ω, δ ω = true ↔ T ω ≠ ⊤) : MeasurableSet[hT.measurableSpace] {ω | δ ω = true} := by
  have hn : ∀ n : ℕ, MeasurableSet[𝒢 n] ({ω | δ ω = true} ∩ {ω | T ω ≤ n}) := by
    intro n
    convert hT.measurableSet_le n using 1
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hδ]
    exact ⟨And.right, fun h => ⟨ne_top_of_le_ne_top WithTop.coe_ne_top h, h⟩⟩
  refine (hT.measurableSet _).2 ⟨?_, hn⟩
  have hU : {ω | δ ω = true} = ⋃ n : ℕ, ({ω | δ ω = true} ∩ {ω | T ω ≤ n}) := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, exists_and_left]
    refine ⟨fun h => ⟨h, ?_⟩, And.left⟩
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 ((hδ ω).1 h)
    exact ⟨n, hn.symm.le⟩
  rw [hU]
  exact MeasurableSet.iUnion fun n => le_iSup (fun t => (𝒢 t : MeasurableSpace Ω)) n _ (hn n)

/-- The p-value of a sequential test, **Theorem 1(1)**:
`p_n = inf {α ∈ (0,1) : T(α) ≤ n, δ(α) = 1}`, with `inf ∅ = 1`. -/
noncomputable def seqPValue (T : ℝ → Ω → WithTop ℕ) (δ : ℝ → Ω → Bool) (n : ℕ) (ω : Ω) : ℝ :=
  sInf (insert 1 {α : ℝ | 0 < α ∧ α < 1 ∧ T α ω ≤ n ∧ δ α ω = true})

lemma seqPValue_bddBelow (T : ℝ → Ω → WithTop ℕ) (δ : ℝ → Ω → Bool) (n : ℕ) (ω : Ω) :
    BddBelow (insert 1 {α : ℝ | 0 < α ∧ α < 1 ∧ T α ω ≤ n ∧ δ α ω = true}) := by
  refine ⟨0, ?_⟩
  rintro x (rfl | ⟨hx, -⟩)
  · exact zero_le_one
  · exact hx.le

lemma seqPValue_nonneg (T : ℝ → Ω → WithTop ℕ) (δ : ℝ → Ω → Bool) (n : ℕ) (ω : Ω) :
    0 ≤ seqPValue T δ n ω := by
  refine le_csInf (Set.insert_nonempty _ _) ?_
  rintro x (rfl | ⟨hx, -⟩)
  · exact zero_le_one
  · exact hx.le

lemma seqPValue_le_one (T : ℝ → Ω → WithTop ℕ) (δ : ℝ → Ω → Bool) (n : ℕ) (ω : Ω) :
    seqPValue T δ n ω ≤ 1 :=
  csInf_le (seqPValue_bddBelow T δ n ω) (Set.mem_insert _ _)

/-- `p_n < β ≤ 1` forces `δ(α) = 1` and `T(α) ≤ n` at some `α < β` in `(0,1)`. -/
lemma exists_of_seqPValue_lt {T : ℝ → Ω → WithTop ℕ} {δ : ℝ → Ω → Bool} {n : ℕ} {ω : Ω}
    {β : ℝ} (hβ : β ≤ 1) (h : seqPValue T δ n ω < β) :
    ∃ α, α < β ∧ 0 < α ∧ α < 1 ∧ T α ω ≤ n ∧ δ α ω = true := by
  obtain ⟨x, hx, hxβ⟩ := exists_lt_of_csInf_lt (Set.insert_nonempty _ _) h
  rcases hx with rfl | hx
  · exact absurd hβ (not_le.2 hxβ)
  · exact ⟨x, hxβ, hx⟩

/-- The p-value of a family of decision rules is nonincreasing in `n` (the remark after
Theorem 1); no nesting is needed. -/
lemma seqPValue_anti (T : ℝ → Ω → WithTop ℕ) (δ : ℝ → Ω → Bool) (ω : Ω) :
    Antitone fun n => seqPValue T δ n ω := by
  intro n m hnm
  refine csInf_le_csInf (seqPValue_bddBelow T δ m ω) (Set.insert_nonempty _ _)
    (Set.insert_subset_insert ?_)
  rintro α ⟨h0, h1, hT, hδ⟩
  exact ⟨h0, h1, hT.trans (by exact_mod_cast hnm), hδ⟩

/-- **Theorem 1(1), validity, with almost-sure nesting.** If off a null set `δ(α)` is
nondecreasing in `α ∈ (0,1)`, and each `δ(α)` has size at most `α`, then
`p_n = inf {α : T(α) ≤ n, δ(α) = 1}` is anytime valid: `μ{∃ n, p_n ≤ s} ≤ s` for every
`s ∈ [0,1]`. Nesting of `T` is not used. -/
theorem seqPValue_anytime_ae [IsProbabilityMeasure μ] {T : ℝ → Ω → WithTop ℕ}
    {δ : ℝ → Ω → Bool}
    (hδ : ∀ᵐ ω ∂μ, ∀ α β : ℝ, 0 < α → α ≤ β → β < 1 → δ α ω = true → δ β ω = true)
    (htypeI : ∀ α, 0 < α → α < 1 → μ {ω | δ α ω = true} ≤ ENNReal.ofReal α) :
    IsAnytimeValid μ (seqPValue T δ) := by
  intro s hs0 hs1
  have hN : μ {ω | ¬ ∀ α β : ℝ, 0 < α → α ≤ β → β < 1 → δ α ω = true → δ β ω = true} = 0 :=
    ae_iff.1 hδ
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  by_cases hlt : s + ε < 1
  · have hsub : {ω | ∃ n, seqPValue T δ n ω ≤ s} ⊆ {ω | δ (s + ε) ω = true} ∪
        {ω | ¬ ∀ α β : ℝ, 0 < α → α ≤ β → β < 1 → δ α ω = true → δ β ω = true} := by
      rintro ω ⟨n, hn⟩
      by_cases hω : ∀ α β : ℝ, 0 < α → α ≤ β → β < 1 → δ α ω = true → δ β ω = true
      · left
        have hlt' : seqPValue T δ n ω < s + ε := lt_of_le_of_lt hn (by simpa using hε)
        obtain ⟨α, hαβ, hα0, -, -, hδα⟩ := exists_of_seqPValue_lt hlt.le hlt'
        exact hω α (s + ε) hα0 hαβ.le hlt hδα
      · right
        exact hω
    calc μ {ω | ∃ n, seqPValue T δ n ω ≤ s}
        ≤ μ ({ω | δ (s + ε) ω = true} ∪
            {ω | ¬ ∀ α β : ℝ, 0 < α → α ≤ β → β < 1 → δ α ω = true → δ β ω = true}) :=
          measure_mono hsub
      _ ≤ μ {ω | δ (s + ε) ω = true} +
            μ {ω | ¬ ∀ α β : ℝ, 0 < α → α ≤ β → β < 1 → δ α ω = true → δ β ω = true} :=
          measure_union_le _ _
      _ = μ {ω | δ (s + ε) ω = true} := by rw [hN, add_zero]
      _ ≤ ENNReal.ofReal (s + ε) := htypeI _ (by positivity) hlt
      _ = ENNReal.ofReal s + ε := by
          rw [ENNReal.ofReal_add hs0 ε.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  · calc μ _ ≤ 1 := prob_le_one
      _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ ENNReal.ofReal (s + ε) := ENNReal.ofReal_le_ofReal (not_lt.1 hlt)
      _ = ENNReal.ofReal s + ε := by
          rw [ENNReal.ofReal_add hs0 ε.coe_nonneg, ENNReal.ofReal_coe_nnreal]

/-- **Theorem 1(1), validity.** The p-value of a sequential test is anytime valid: for every
`s ∈ [0,1]`, `μ{∃ n, p_n ≤ s} ≤ s`. The bound holds at every random time
(`IsAnytimeValid.at_randomTime`), stopping time or not. -/
theorem seqPValue_anytime [IsProbabilityMeasure μ] {T : ℝ → Ω → WithTop ℕ} {δ : ℝ → Ω → Bool}
    (h : IsSequentialTest 𝒢 μ T δ) : IsAnytimeValid μ (seqPValue T δ) :=
  seqPValue_anytime_ae (Filter.Eventually.of_forall h.δ_mono) h.typeI

/-- Measurability of the test p-value. For a surely nested family, `{p_n < s}` is the union over
rational `q ∈ (0, s)` of the rejection events `{T(q) ≤ n, δ(q) = 1}`. -/
lemma measurable_seqPValue {Ω' : Type*} [MeasurableSpace Ω'] {T : ℝ → Ω' → WithTop ℕ}
    {δ : ℝ → Ω' → Bool} (hT : ∀ ω α β, 0 < α → α ≤ β → β < 1 → T β ω ≤ T α ω)
    (hδ : ∀ ω α β, 0 < α → α ≤ β → β < 1 → δ α ω = true → δ β ω = true) (n : ℕ)
    (hmeas : ∀ α : ℝ, 0 < α → α < 1 → MeasurableSet {ω | T α ω ≤ n ∧ δ α ω = true}) :
    Measurable (seqPValue T δ n) := by
  refine measurable_of_Iio fun s => ?_
  by_cases hs1 : 1 < s
  · have hall : seqPValue T δ n ⁻¹' Set.Iio s = Set.univ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_univ, iff_true]
      exact lt_of_le_of_lt (seqPValue_le_one T δ n ω) hs1
    rw [hall]
    exact MeasurableSet.univ
  · have hs1' : s ≤ 1 := not_lt.1 hs1
    have hU : seqPValue T δ n ⁻¹' Set.Iio s =
        ⋃ q : ℚ, {ω | (0 < (q : ℝ) ∧ (q : ℝ) < s) ∧ T (q : ℝ) ω ≤ n ∧ δ (q : ℝ) ω = true} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_iUnion, Set.mem_ofPred_eq]
      constructor
      · intro h
        obtain ⟨α, hαs, hα0, -, hTα, hδα⟩ := exists_of_seqPValue_lt hs1' h
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hαs
        have hq3 : (q : ℝ) < 1 := lt_of_lt_of_le hq2 hs1'
        exact ⟨q, ⟨hα0.trans hq1, hq2⟩, (hT ω α q hα0 hq1.le hq3).trans hTα,
          hδ ω α q hα0 hq1.le hq3 hδα⟩
      · rintro ⟨q, ⟨hq0, hqs⟩, hTq, hδq⟩
        exact lt_of_le_of_lt (csInf_le (seqPValue_bddBelow T δ n ω)
          (Set.mem_insert_of_mem _ ⟨hq0, lt_of_lt_of_le hqs hs1', hTq, hδq⟩)) hqs
    rw [hU]
    refine MeasurableSet.iUnion fun q => ?_
    by_cases hq : 0 < (q : ℝ) ∧ (q : ℝ) < s
    · have hset : {ω | (0 < (q : ℝ) ∧ (q : ℝ) < s) ∧ T (q : ℝ) ω ≤ n ∧ δ (q : ℝ) ω = true} =
          {ω | T (q : ℝ) ω ≤ n ∧ δ (q : ℝ) ω = true} := by
        ext ω
        simp only [Set.mem_ofPred_eq, hq, true_and]
      rw [hset]
      exact hmeas q hq.1 (lt_of_lt_of_le hq.2 hs1')
    · have hset : {ω | (0 < (q : ℝ) ∧ (q : ℝ) < s) ∧ T (q : ℝ) ω ≤ n ∧ δ (q : ℝ) ω = true} =
          ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, hq, false_and, Set.mem_empty_iff_false]
      rw [hset]
      exact MeasurableSet.empty

/-- **Theorem 1(1).** The p-value `p_n = inf {α : T(α) ≤ n, δ(α) = 1}` of a sequential test is
an always valid p-value process (Definition 1). -/
theorem seqPValue_isAlwaysValid [IsProbabilityMeasure μ] {T : ℝ → Ω → WithTop ℕ}
    {δ : ℝ → Ω → Bool} (h : IsSequentialTest 𝒢 μ T δ) :
    IsAlwaysValidPValue 𝒢 μ (seqPValue T δ) :=
  isAlwaysValidPValue_iff.2
    ⟨fun n ω => ⟨seqPValue_nonneg T δ n ω, seqPValue_le_one T δ n ω⟩,
      fun n => @measurable_seqPValue Ω (𝒢 n) T δ h.T_anti h.δ_mono n fun _ h0 h1 =>
        h.measurableSet_rejected h0 h1 n,
      seqPValue_anytime h⟩

/-- The stopping rule of **Theorem 1(2)**, eq. (4): `T̃(α) = inf {n : p_n ≤ α}`. -/
noncomputable def pTest (p : ℕ → Ω → ℝ) (α : ℝ) : Ω → WithTop ℕ :=
  hittingAfter p (Set.Iic α) 0

/-- The decision of **Theorem 1(2)**, eq. (5): `δ̃(α) = 1{T̃(α) < ∞}`. -/
noncomputable def pDecision (p : ℕ → Ω → ℝ) (α : ℝ) (ω : Ω) : Bool :=
  decide (pTest p α ω ≠ ⊤)

/-- **Theorem 1(2).** From an always valid p-value process, `(T̃(α), δ̃(α))` is a sequential
test, and `δ̃(α) = 0` exactly when `T̃(α) = ∞`. `T̃(α)` is a stopping time for every real `α`. -/
theorem pTest_isSequentialTest {p : ℕ → Ω → ℝ} (hp : IsAlwaysValidPValue 𝒢 μ p) :
    (∀ α, IsStoppingTime 𝒢 (pTest p α)) ∧ IsSequentialTest 𝒢 μ (pTest p) (pDecision p) ∧
      (∀ α ω, pDecision p α ω = false ↔ pTest p α ω = ⊤) := by
  have hany := (isAlwaysValidPValue_iff.1 hp).2.2
  have hst : ∀ α, IsStoppingTime 𝒢 (pTest p α) := fun α =>
    hp.adapted.isStoppingTime_hittingAfter measurableSet_Iic
  refine ⟨hst, ⟨fun α _ _ => hst α, fun α _ _ => measurableSet_past_of_iff (hst α) fun ω => ?_,
    fun α _ _ => Eventually.of_forall fun ω hω => ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [pDecision]
  · simp [pDecision, hω]
  · intro ω α β _ hαβ _
    exact hittingAfter_apply_anti p 0 ω (Set.Iic_subset_Iic.2 hαβ)
  · intro ω α β _ hαβ _ h
    simp only [pDecision, decide_eq_true_eq] at h ⊢
    exact ne_top_of_le_ne_top h (hittingAfter_apply_anti p 0 ω (Set.Iic_subset_Iic.2 hαβ))
  · intro α hα0 hα1
    refine le_trans (measure_mono ?_) (hany α hα0.le hα1.le)
    intro ω hω
    simp only [pDecision, pTest, Set.mem_ofPred_eq] at hω
    have hω' : hittingAfter p (Set.Iic α) 0 ω ≠ ⊤ := of_decide_eq_true hω
    rw [Ne, hittingAfter_eq_top_iff] at hω'
    push Not at hω'
    obtain ⟨j, -, hj⟩ := hω'
    exact ⟨j, hj⟩
  · intro α ω
    simp [pDecision]

/-- **Theorem 1(2), last claim, repaired.** Starting from a test, the derived stopping rule
never stops later than the original: `δ(α) = 1` gives `T̃(α) ≤ T(α)`. -/
theorem pTest_seqPValue_le {T : ℝ → Ω → WithTop ℕ} {δ : ℝ → Ω → Bool} {α : ℝ} {ω : Ω}
    (hα0 : 0 < α) (hα1 : α < 1) (hδ : δ α ω = true) :
    pTest (seqPValue T δ) α ω ≤ T α ω := by
  cases hT : T α ω with
  | top => exact le_top
  | coe n =>
    refine hittingAfter_le_of_mem (Nat.zero_le n) ?_
    exact csInf_le (seqPValue_bddBelow T δ n ω) (Set.mem_insert_of_mem _ ⟨hα0, hα1, hT.le, hδ⟩)

/-- **Theorem 1(2), last claim, repaired.** For every `α' ∈ (α, 1)`, `T(α') ≤ T̃(α)`. So
`T̃(α) = T(α)` wherever `T(·)` is right-continuous at `α` (all but countably many `α`); at a
jump the printed identity fails (`Counterexamples.seqPValue_roundtrip_ne`). -/
theorem le_pTest_seqPValue {T : ℝ → Ω → WithTop ℕ} {δ : ℝ → Ω → Bool}
    (hT : ∀ ω α β, 0 < α → α ≤ β → β < 1 → T β ω ≤ T α ω) {α α' : ℝ} (hαα' : α < α')
    (hα' : α' < 1) (ω : Ω) :
    T α' ω ≤ pTest (seqPValue T δ) α ω := by
  cases h : pTest (seqPValue T δ) α ω with
  | top => exact le_top
  | coe m =>
    have hne : pTest (seqPValue T δ) α ω ≠ ⊤ := by simp [h]
    have hmem := hittingAfter_mem_set_of_ne_top (u := seqPValue T δ) (s := Set.Iic α) (n := 0)
      hne
    simp only [pTest] at h
    simp only [h, Set.mem_Iic] at hmem
    obtain ⟨x, hxα', hx0, -, hTx, -⟩ :=
      exists_of_seqPValue_lt hα'.le (lt_of_le_of_lt hmem hαα')
    exact le_trans (hT ω x α' hx0 hxα'.le hα') hTx

/-- **Theorem 1(2), last claim, under right-continuity.** Take a nested test that never gives up,
`δ(α) = 0` only where `T(α) = ∞`. If at this sample point `T(·)` is right-continuous at `α` (for
every `n < T(α)` some `α' ∈ (α, 1)` has `T(α') > n`), the recovered rule is the original one:
`T̃(α) = T(α)`. -/
theorem pTest_seqPValue_eq {T : ℝ → Ω → WithTop ℕ} {δ : ℝ → Ω → Bool}
    (hT : ∀ ω α β, 0 < α → α ≤ β → β < 1 → T β ω ≤ T α ω) {α : ℝ} {ω : Ω}
    (hα0 : 0 < α) (hα1 : α < 1) (hgive : δ α ω = false → T α ω = ⊤)
    (hright : ∀ n : ℕ, (n : WithTop ℕ) < T α ω → ∃ α', α < α' ∧ α' < 1 ∧ n < T α' ω) :
    pTest (seqPValue T δ) α ω = T α ω := by
  refine le_antisymm ?_ ?_
  · cases hδ : δ α ω with
    | true => exact pTest_seqPValue_le hα0 hα1 hδ
    | false => rw [hgive hδ]; exact le_top
  · by_contra hcon
    rw [not_le] at hcon
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hcon)
    rw [← hn] at hcon
    obtain ⟨α', h1, h2, h3⟩ := hright n hcon
    have h4 := le_pTest_seqPValue (δ := δ) hT h1 h2 ω
    rw [← hn] at h4
    exact absurd h3 (not_lt.2 h4)

/-- The stopping rules of Theorem 1(2) are right-continuous in `α` when the p-value is
nonincreasing in `n`: if `T̃(α) > n` then `T̃(α') > n` for some `α' > α`. -/
theorem pTest_rightContinuous {p : ℕ → Ω → ℝ} {ω : Ω} (hanti : Antitone fun n => p n ω) {α : ℝ}
    (hα1 : α < 1) {n : ℕ} (hn : (n : WithTop ℕ) < pTest p α ω) :
    ∃ α', α < α' ∧ α' < 1 ∧ n < pTest p α' ω := by
  have h1 : α < p n ω := by
    by_contra hcon
    exact absurd (hittingAfter_le_of_mem (Nat.zero_le n) (not_lt.1 hcon)) (not_le.2 hn)
  obtain ⟨β, hβ1, hβ2⟩ := exists_between (lt_min h1 hα1)
  refine ⟨β, hβ1, hβ2.trans_le (min_le_right _ _), ?_⟩
  by_contra hcon
  obtain ⟨j, hj, hpj⟩ := hittingAfter_le_iff.1 (not_lt.1 hcon)
  have h2 : p n ω ≤ β := (hanti hj.2).trans hpj
  exact absurd (hβ2.trans_le (min_le_left _ _)) (not_lt.2 h2)

/-- **Minimality of the Theorem 1(1) p-value** (the remark after Theorem 1). If a test is
derived from a `[0,1]`-valued process `p` by eqs. (4)–(5), the Theorem 1(1) p-value of that test
is at most `p`: among the p-value processes that represent a given test it is the smallest. -/
theorem seqPValue_pTest_le {p : ℕ → Ω → ℝ} (h01 : ∀ n ω, p n ω ∈ Set.Icc (0 : ℝ) 1) (n : ℕ)
    (ω : Ω) : seqPValue (pTest p) (pDecision p) n ω ≤ p n ω := by
  have hmem : ∀ α : ℝ, p n ω ≤ α → pTest p α ω ≤ n ∧ pDecision p α ω = true := by
    intro α h
    have hle : pTest p α ω ≤ n := hittingAfter_le_of_mem (Nat.zero_le n) h
    refine ⟨hle, ?_⟩
    simp only [pDecision, decide_eq_true_eq]
    exact ne_top_of_le_ne_top (by simp) hle
  rcases eq_or_lt_of_le (h01 n ω).2 with h1 | h1
  · rw [h1]
    exact seqPValue_le_one _ _ n ω
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have hm0 : 0 < min ε (1 / 2) := lt_min hε (by norm_num)
    have hm1 : min ε (1 / 2) ≤ 1 / 2 := min_le_right _ _
    have hα0 : 0 < max (p n ω) (min ε (1 / 2)) := lt_max_of_lt_right hm0
    have hα1 : max (p n ω) (min ε (1 / 2)) < 1 := max_lt h1 (by linarith)
    have hin : max (p n ω) (min ε (1 / 2)) ∈ insert (1 : ℝ)
        {α : ℝ | 0 < α ∧ α < 1 ∧ pTest p α ω ≤ n ∧ pDecision p α ω = true} :=
      Set.mem_insert_of_mem _ ⟨hα0, hα1, hmem _ (le_max_left _ _)⟩
    calc seqPValue (pTest p) (pDecision p) n ω
        ≤ max (p n ω) (min ε (1 / 2)) := csInf_le (seqPValue_bddBelow _ _ n ω) hin
      _ ≤ p n ω + ε :=
        max_le (by linarith) ((min_le_left _ _).trans (by linarith [(h01 n ω).1]))

/-- **The round trip p-value → test → p-value is the identity** on nonincreasing `[0,1]`-valued
processes: `inf {α ∈ (0,1) : T̃(α) ≤ n, δ̃(α) = 1} = p_n`. So the map from monotone p-values to
tests is injective. With `pTest_seqPValue_eq` and `pTest_rightContinuous` its image is the tests
that never give up and have `T(·)` right-continuous in `α`; the paper claims all tests that never
give up. -/
theorem seqPValue_pTest {p : ℕ → Ω → ℝ} (h01 : ∀ n ω, p n ω ∈ Set.Icc (0 : ℝ) 1)
    (hanti : ∀ ω, Antitone fun n => p n ω) (n : ℕ) (ω : Ω) :
    seqPValue (pTest p) (pDecision p) n ω = p n ω := by
  have hmem : ∀ α : ℝ, (pTest p α ω ≤ n ∧ pDecision p α ω = true) ↔ p n ω ≤ α := by
    intro α
    constructor
    · rintro ⟨hT, -⟩
      obtain ⟨j, hj, hpj⟩ := hittingAfter_le_iff.1 hT
      have hpj' : p j ω ≤ α := hpj
      exact (hanti ω hj.2).trans hpj'
    · intro h
      have hle : pTest p α ω ≤ n := hittingAfter_le_of_mem (Nat.zero_le n) h
      refine ⟨hle, ?_⟩
      simp only [pDecision, decide_eq_true_eq]
      exact ne_top_of_le_ne_top (by simp) hle
  refine le_antisymm ?_ ?_
  · rcases eq_or_lt_of_le (h01 n ω).2 with h1 | h1
    · rw [h1]
      exact seqPValue_le_one _ _ n ω
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      have hm0 : 0 < min ε (1 / 2) := lt_min hε (by norm_num)
      have hm1 : min ε (1 / 2) ≤ 1 / 2 := min_le_right _ _
      have hα0 : 0 < max (p n ω) (min ε (1 / 2)) := lt_max_of_lt_right hm0
      have hα1 : max (p n ω) (min ε (1 / 2)) < 1 := max_lt h1 (by linarith)
      have hin : max (p n ω) (min ε (1 / 2)) ∈ insert (1 : ℝ)
          {α : ℝ | 0 < α ∧ α < 1 ∧ pTest p α ω ≤ n ∧ pDecision p α ω = true} :=
        Set.mem_insert_of_mem _ ⟨hα0, hα1, (hmem _).2 (le_max_left _ _)⟩
      calc seqPValue (pTest p) (pDecision p) n ω
          ≤ max (p n ω) (min ε (1 / 2)) := csInf_le (seqPValue_bddBelow _ _ n ω) hin
        _ ≤ p n ω + ε :=
          max_le (by linarith) ((min_le_left _ _).trans (by linarith [(h01 n ω).1]))
  · refine le_csInf (Set.insert_nonempty _ _) ?_
    rintro x (rfl | ⟨-, -, hx⟩)
    · exact (h01 n ω).2
    · exact (hmem x).1 hx

/-- **The correspondence of the remark after Theorem 1, repaired.** Eqs. (4) and (5) and
Theorem 1(1) are inverse maps between the `[0,1]`-valued processes nonincreasing in `n` and the
nested tests that never give up (`δ(α) = 0` only where `T(α) = ∞`) and whose `T(·)` is
right-continuous in `α`. First part: the test of such a process is right-continuous and gives the
process back. Second part: the stopping rule `T(α)` of such a test is recovered from its p-value at
every `α ∈ (0,1)`; that `δ(α) = 1{T(α) < ∞}` almost surely is then part of the definition of a
sequential test, and is not restated here. The paper leaves out right-continuity, and without it the
map is not onto (`Counterexamples.rt_not_represented`). -/
theorem pTest_seqPValue_correspondence :
    (∀ p : ℕ → Ω → ℝ, (∀ n ω, p n ω ∈ Set.Icc (0 : ℝ) 1) → (∀ ω, Antitone fun n => p n ω) →
      (∀ n ω, seqPValue (pTest p) (pDecision p) n ω = p n ω) ∧
        ∀ ω α (n : ℕ), α < 1 → (n : WithTop ℕ) < pTest p α ω →
          ∃ α', α < α' ∧ α' < 1 ∧ n < pTest p α' ω) ∧
    ∀ (T : ℝ → Ω → WithTop ℕ) (δ : ℝ → Ω → Bool),
      (∀ ω α β, 0 < α → α ≤ β → β < 1 → T β ω ≤ T α ω) →
      (∀ ω α, 0 < α → α < 1 → δ α ω = false → T α ω = ⊤) →
      (∀ ω α (n : ℕ), 0 < α → α < 1 → (n : WithTop ℕ) < T α ω →
        ∃ α', α < α' ∧ α' < 1 ∧ n < T α' ω) →
      ∀ ω α, 0 < α → α < 1 → pTest (seqPValue T δ) α ω = T α ω :=
  ⟨fun _ h01 hanti => ⟨fun n ω => seqPValue_pTest h01 hanti n ω,
      fun ω _ _ hα1 hn => pTest_rightContinuous (hanti ω) hα1 hn⟩,
    fun _ _ hT hgive hright ω α h0 h1 =>
      pTest_seqPValue_eq hT h0 h1 (hgive ω α h0 h1) fun n hn => hright ω α n h0 h1 hn⟩

/-! ### Threshold tests: the mSPRT as a sequential test -/

/-- The stopping rule that waits for `f` to reach `1/α`: `T(α) = inf {n : f n ≥ 1/α}`. With `f`
the mixture likelihood ratio this is the mSPRT, eq. (8) of the paper. -/
noncomputable def thresholdT (f : ℕ → Ω → ℝ) (α : ℝ) : Ω → WithTop ℕ :=
  hittingAfter f (Set.Ici (1 / α)) 0

/-- The decision of the threshold test, eq. (9): reject iff the threshold is ever reached. -/
noncomputable def thresholdδ (f : ℕ → Ω → ℝ) (α : ℝ) (ω : Ω) : Bool :=
  decide (thresholdT f α ω ≠ ⊤)

lemma thresholdT_le_iff (f : ℕ → Ω → ℝ) (α : ℝ) (n : ℕ) (ω : Ω) :
    thresholdT f α ω ≤ n ↔ 1 / α ≤ runMax f n ω := by
  constructor
  · intro h
    obtain ⟨j, hj, hfj⟩ := hittingAfter_le_iff.1 h
    exact (le_runMax_iff f n ω _).2 ⟨j, hj.2, hfj⟩
  · intro h
    obtain ⟨k, hk, hfk⟩ := (le_runMax_iff f n ω _).1 h
    exact (hittingAfter_le_of_mem (Nat.zero_le k) hfk).trans (WithTop.coe_le_coe.2 hk)

lemma thresholdδ_eq_true_iff (f : ℕ → Ω → ℝ) (α : ℝ) (ω : Ω) :
    thresholdδ f α ω = true ↔ ∃ n, 1 / α ≤ f n ω := by
  simp only [thresholdδ, decide_eq_true_eq]
  constructor
  · intro h
    rw [thresholdT, Ne, hittingAfter_eq_top_iff] at h
    push Not at h
    obtain ⟨j, -, hj⟩ := h
    exact ⟨j, hj⟩
  · rintro ⟨j, hj⟩
    exact ne_top_of_le_ne_top (by simp)
      (hittingAfter_le_of_mem (i := j) (Nat.zero_le j) hj)

/-- **The mSPRT is a sequential test.** For a nonnegative supermartingale `f` with `E f 0 ≤ 1`,
the threshold rules are stopping times, nested, and of size at most `α` (Ville's inequality). -/
theorem threshold_isSequentialTest [IsProbabilityMeasure μ] {f : ℕ → Ω → ℝ}
    (hsup : Supermartingale f 𝒢 μ) (hnn : 0 ≤ f) (h0 : μ[f 0] ≤ 1) :
    IsSequentialTest 𝒢 μ (thresholdT f) (thresholdδ f) := by
  have hanti : ∀ ω α β, 0 < α → α ≤ β → thresholdT f β ω ≤ thresholdT f α ω :=
    fun ω α β hα hαβ => hittingAfter_apply_anti f 0 ω
      (Set.Ici_subset_Ici.2 (one_div_le_one_div_of_le hα hαβ))
  have hst : ∀ α, IsStoppingTime 𝒢 (thresholdT f α) := fun α =>
    hsup.stronglyAdapted.adapted.isStoppingTime_hittingAfter measurableSet_Ici
  refine ⟨fun α _ _ => hst α, fun α _ _ => measurableSet_past_of_iff (hst α) fun ω => ?_,
    fun α _ _ => Eventually.of_forall fun ω hω => ?_,
    fun ω α β hα hαβ _ => hanti ω α β hα hαβ, ?_, ?_⟩
  · simp [thresholdδ]
  · simp [thresholdδ, hω]
  · intro ω α β hα hαβ _ h
    simp only [thresholdδ, decide_eq_true_eq] at h ⊢
    exact ne_top_of_le_ne_top h (hanti ω α β hα hαβ)
  · intro α hα0 _
    have hset : {ω | thresholdδ f α ω = true} = {ω | ∃ n, 1 / α ≤ f n ω} := by
      ext ω
      exact thresholdδ_eq_true_iff f α ω
    rw [hset]
    have := ville_prob hsup hnn h0 (c := 1 / α) (by positivity)
    rwa [one_div_one_div] at this

/-- **The mSPRT p-value.** The Theorem 1(1) p-value of the threshold test is
`1 / max(1, max_{k ≤ n} f k)`: for a mixture likelihood ratio `f` this is the always valid
p-value of the mSPRT. -/
theorem seqPValue_threshold (f : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    seqPValue (thresholdT f) (thresholdδ f) n ω = mPValue f n ω := by
  have hmem : ∀ α : ℝ, (thresholdT f α ω ≤ n ∧ thresholdδ f α ω = true) ↔
      1 / α ≤ runMax f n ω := by
    intro α
    rw [← thresholdT_le_iff]
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    simp only [thresholdδ, decide_eq_true_eq]
    exact ne_top_of_le_ne_top (by simp) h
  unfold mPValue
  rcases le_or_gt (runMax f n ω) 1 with hR1 | hR1
  · rw [max_eq_left hR1, div_one]
    refine le_antisymm (seqPValue_le_one _ _ n ω) (le_csInf (Set.insert_nonempty _ _) ?_)
    rintro x (rfl | ⟨hx0, hx1, hx⟩)
    · exact le_rfl
    · have h1 : 1 / x ≤ runMax f n ω := (hmem x).1 hx
      have h2 : 1 < 1 / x := by
        rw [lt_div_iff₀ hx0]
        linarith
      linarith
  · rw [max_eq_right hR1.le]
    have hRpos : 0 < runMax f n ω := lt_trans one_pos hR1
    refine le_antisymm ?_ (le_csInf (Set.insert_nonempty _ _) ?_)
    · refine csInf_le (seqPValue_bddBelow _ _ n ω)
        (Set.mem_insert_of_mem _ ⟨one_div_pos.2 hRpos, ?_, (hmem _).2 ?_⟩)
      · rw [div_lt_one hRpos]
        exact hR1
      · rw [one_div_one_div]
    · rintro x (rfl | ⟨hx0, -, hx⟩)
      · rw [div_le_one hRpos]
        exact hR1.le
      · have h1 : 1 / x ≤ runMax f n ω := (hmem x).1 hx
        rw [div_le_iff₀ hx0] at h1
        rw [div_le_iff₀ hRpos, mul_comm]
        exact h1

/-- Two extended natural numbers with the same lower sets are equal. -/
lemma withTop_eq_of_le_iff {a b : WithTop ℕ} (h : ∀ n : ℕ, a ≤ n ↔ b ≤ n) : a = b := by
  cases a with
  | top =>
    cases b with
    | top => rfl
    | coe m => exact absurd ((h m).2 le_rfl) (by simp)
  | coe k =>
    cases b with
    | top => exact absurd ((h k).1 le_rfl) (by simp)
    | coe m => exact le_antisymm ((h m).2 le_rfl) ((h k).1 le_rfl)

/-- **For the mSPRT the round trip of Theorem 1(2) is exact.** The test recovered from the
p-value `1 / max(1, max_{k ≤ n} f k)` is the threshold test itself, for every `α ∈ (0,1)`:
`α ↦ T(α)` is right-continuous because the threshold `f n ≥ 1/α` is not strict. -/
theorem pTest_mPValue (f : ℕ → Ω → ℝ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ω : Ω) :
    pTest (mPValue f) α ω = thresholdT f α ω ∧
      pDecision (mPValue f) α ω = thresholdδ f α ω := by
  have hT : pTest (mPValue f) α ω = thresholdT f α ω := by
    refine withTop_eq_of_le_iff fun n => ?_
    rw [thresholdT_le_iff]
    constructor
    · intro h
      obtain ⟨j, hj, hpj⟩ := hittingAfter_le_iff.1 h
      have hpj' : mPValue f j ω ≤ α := hpj
      exact le_trans ((mPValue_le_iff f j ω hα0 hα1).1 hpj') (runMax_mono f ω hj.2)
    · intro h
      exact hittingAfter_le_of_mem (Nat.zero_le n) ((mPValue_le_iff f n ω hα0 hα1).2 h)
  refine ⟨hT, ?_⟩
  simp only [pDecision, thresholdδ, hT]

end JohariKoomenPekelisWalsh
end ExperimentLib
