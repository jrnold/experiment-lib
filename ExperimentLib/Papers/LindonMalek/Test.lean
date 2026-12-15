/-
The anytime-valid test, p-value and confidence sequences of Lindon & Malek
(arXiv:2011.03567v2, §2 and Appendix A.7).

* `ville_maximal`: **Lemma A.1** (Ville's maximal inequality), with `E[Z_0]/u` for the paper's
  `Z_0/u`; `ville_maximal_of_const` is the printed form when `Z_0` is a constant.
* `measure_exists_le_bfProc_le`: **Theorem 2.2**, `P_{θ₀}(∃ n, O_n(θ₀) ≥ 1/u) ≤ u`, for every null
  `θ₀` in the closed simplex and every `u > 0`. `measure_exists_prod_pow_eq_zero` is `u = 0` under
  the paper's `1/0 = ∞`: the event `O_n(θ₀) = ∞` (`θ₀^{Sₙ} = 0`) is null.
* `seqP`, `isAnytimeValid_seqP`, `isAlwaysValidPValue_seqP`: the sequential p-value `p_0 = 1`,
  `p_n = min(p_{n−1}, 1/O_n(θ₀))` and **eq. (7)**, `P(∃ n, p_n ≤ u) ≤ u` (`seqP_eq_mPValue`: it is
  the running-supremum p-value `Statistics.Sequential.mPValue`).
* `confSet`, `confSet_coverage_of_pos`: **Theorem 2.4**, the confidence sequence
  `C_n(u) = {θ ∈ Δ : O_n(θ) < 1/u}` covers the true `θ` at all times with probability `≥ 1 − u`.
  `confSet` multiplies out `O_n(θ) < 1/u` as `u · B(α+S)/B(α) < θ^S`, which is the paper's set
  under its convention `O_n(θ) = ∞` when `θ^S = 0` (`mem_confSet_iff`).
  `measure_exists_notMem_confSet_zero` is `u = 0` (`C_n(0) = {θ : O_n(θ) < ∞}`), and
  `confSet_coverage_of_nonneg` covers every `u ∈ [0, 1]` as printed.
* `convex_confSet`: the remark after Theorem 2.4, `C_n(u)` is convex.
* `jUpper`, `jLower`, `jInterval_coverage`: **Corollary 2.5**, the coordinate projections of
  `C_n(u)` are simultaneous confidence sequences.
-/
module

public import ExperimentLib.Papers.LindonMalek.Martingale
public import ExperimentLib.Statistics.Sequential.AlwaysValid
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace ExperimentLib
namespace LindonMalek

open Statistics.Sequential Probability.Martingale


variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}

/-! ### Lemma A.1 -/

/-- **Lemma A.1 (Ville's maximal inequality).** For a nonnegative supermartingale `Z` and `u > 0`,
`P(∃ n, Z_n ≥ u) ≤ E[Z_0]/u`. The paper prints `Z_0/u`; the two agree when `Z_0` is a constant
(`ville_maximal_of_const`), as in the application, where `O_0 = 1`. This restates
`ville_real` (`Probability/Martingale/Ville.lean`) in the paper's `E[Z_0]/u` form. -/
theorem ville_maximal [IsFiniteMeasure μ] {𝒢 : Filtration ℕ m0} {Z : ℕ → Ω → ℝ}
    (hsup : Supermartingale Z 𝒢 μ) (hnn : 0 ≤ Z) {u : ℝ} (hu : 0 < u) :
    μ.real {ω | ∃ n, u ≤ Z n ω} ≤ μ[Z 0] / u :=
  ville_real hsup hnn hu

/-- Lemma A.1 as printed, for a constant starting value `Z_0 = c`. -/
theorem ville_maximal_of_const [IsProbabilityMeasure μ] {𝒢 : Filtration ℕ m0} {Z : ℕ → Ω → ℝ}
    (hsup : Supermartingale Z 𝒢 μ) (hnn : 0 ≤ Z) {c : ℝ} (h0 : ∀ ω, Z 0 ω = c) {u : ℝ}
    (hu : 0 < u) : μ.real {ω | ∃ n, u ≤ Z n ω} ≤ c / u := by
  have h := ville_real hsup hnn hu
  have hc : μ[Z 0] = c := by
    rw [show Z 0 = fun _ => c from funext h0, integral_const, probReal_univ, smul_eq_mul,
      one_mul]
  rwa [hc] at h

/-! ### A null set and a complement bound -/

/-- Almost surely no observation falls in a category of probability zero. -/
lemma IsIIDCat.null_zero {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [IsFiniteMeasure μ] {X : ℕ → Ω → ι} {θ : ι → ℝ}
    (h : IsIIDCat μ X θ) : μ {ω | ∃ k, θ (X k ω) = 0} = 0 := by
  have hU : {ω | ∃ k, θ (X k ω) = 0} = ⋃ k, ⋃ j ∈ {j | θ j = 0}, {ω | X k ω = j} := by
    ext ω; simp
  rw [hU, measure_iUnion_null_iff]
  intro k
  refine (measure_biUnion_null_iff (Set.to_countable _)).2 fun j hj => ?_
  have hj' : θ j = 0 := hj
  have hl := h.law k j
  rw [hj'] at hl
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 hl

/-- If the complement of an event has probability at most `u`, the event has probability at
least `1 − u` (no measurability needed). -/
lemma one_sub_le_measureReal [IsProbabilityMeasure μ] {P : Ω → Prop} {u : ℝ} (hu : 0 ≤ u)
    (h : μ {ω | ¬ P ω} ≤ ENNReal.ofReal u) : 1 - u ≤ μ.real {ω | P ω} := by
  have h1 : (1 : ℝ≥0∞) ≤ μ {ω | P ω} + ENNReal.ofReal u := by
    calc (1 : ℝ≥0∞) = μ Set.univ := measure_univ.symm
      _ ≤ μ ({ω | P ω} ∪ {ω | ¬ P ω}) := measure_mono fun ω _ => em (P ω)
      _ ≤ μ {ω | P ω} + μ {ω | ¬ P ω} := measure_union_le _ _
      _ ≤ μ {ω | P ω} + ENNReal.ofReal u := add_le_add le_rfl h
  have h2 := ENNReal.toReal_mono
    (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩) h1
  rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hu,
    ENNReal.toReal_one] at h2
  rw [measureReal_def]
  linarith

/-! ### Eq. (7): the sequential p-value -/

/-- The sequential p-value of eq. (7): `p_0 = 1` and `p_n = min(p_{n−1}, 1/O_n)`. -/
noncomputable def seqP (O : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0, _ => 1
  | n + 1, ω => min (seqP O n ω) (1 / O (n + 1) ω)

lemma runMax_succ (f : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    runMax f (n + 1) ω = max (runMax f n ω) (f (n + 1) ω) := by
  refine le_antisymm ?_ (max_le (runMax_mono f ω (Nat.le_succ n)) (le_runMax f le_rfl ω))
  have hb : ∀ k ∈ range (n + 1 + 1), f k ω ≤ max (runMax f n ω) (f (n + 1) ω) := by
    intro k hk
    rcases Nat.lt_or_ge k (n + 1) with hk' | hk'
    · exact le_max_of_le_left (le_runMax f (Nat.lt_succ_iff.1 hk') ω)
    · have hkn : k = n + 1 := le_antisymm (Nat.lt_succ_iff.1 (mem_range.1 hk)) hk'
      rw [hkn]
      exact le_max_right _ _
  exact Finset.sup'_le _ _ hb

lemma runMax_zero (f : ℕ → Ω → ℝ) (ω : Ω) : runMax f 0 ω = f 0 ω := by
  refine le_antisymm ?_ (le_runMax f le_rfl ω)
  refine Finset.sup'_le _ _ fun k hk => ?_
  rw [Nat.lt_one_iff.1 (mem_range.1 hk)]

/-- At a sample point where every `O_k` is positive and `O_0 = 1`, the recursion of eq. (7) is
the running-supremum p-value `1 / max(1, max_{k ≤ n} O_k)`. -/
theorem seqP_eq_mPValue {O : ℕ → Ω → ℝ} {ω : Ω} (h0 : O 0 ω = 1) (hpos : ∀ n, 0 < O n ω)
    (n : ℕ) : seqP O n ω = mPValue O n ω := by
  induction n with
  | zero => simp [seqP, mPValue, runMax_zero, h0]
  | succ n ih =>
    rw [seqP, ih, mPValue, mPValue, runMax_succ]
    have hR : 0 < max 1 (runMax O n ω) := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hx := hpos (n + 1)
    rw [show max 1 (max (runMax O n ω) (O (n + 1) ω)) =
        max (max 1 (runMax O n ω)) (O (n + 1) ω) from (max_assoc _ _ _).symm]
    rcases le_total (max 1 (runMax O n ω)) (O (n + 1) ω) with hle | hle
    · rw [max_eq_right hle, min_eq_right (one_div_le_one_div_of_le hR hle)]
    · rw [max_eq_left hle, min_eq_left (one_div_le_one_div_of_le hx hle)]

variable {ι : Type*} [Fintype ι]

/-! ### Theorem 2.4: confidence sequences -/

/-- `C_n(u)` for the counts `s`: the `θ` in the simplex with `O_n(θ) < 1/u`, multiplied out as
`u · B(α+s)/B(α) < θ^s`. -/
def confSet (α : ι → ℝ) (u : ℝ) (s : ι → ℕ) : Set (ι → ℝ) :=
  {θ | (∀ j, 0 ≤ θ j) ∧ ∑ j, θ j = 1 ∧ u * dirRatio α s < ∏ j, θ j ^ s j}

/-- Off the boundary `θ^s = 0`, membership in `confSet` is the paper's `O_n(θ) < 1/u`. -/
theorem mem_confSet_iff {α : ι → ℝ} {u : ℝ} (hu : 0 < u) {s : ι → ℕ} {θ : ι → ℝ}
    (hθ : 0 < ∏ j, θ j ^ s j) :
    θ ∈ confSet α u s ↔ (∀ j, 0 ≤ θ j) ∧ ∑ j, θ j = 1 ∧ bayesFactor α θ s < 1 / u := by
  simp only [confSet, Set.mem_ofPred_eq, bayesFactor]
  rw [div_lt_div_iff₀ hθ hu, one_mul, mul_comm]

/-- On the boundary `θ^s = 0` (the paper's `O_n(θ) = ∞`), `θ ∉ C_n(u)`. -/
theorem not_mem_confSet_of_prod_eq_zero [Nonempty ι] {α : ι → ℝ} (hα : ∀ i, 0 < α i) {u : ℝ}
    (hu : 0 < u) {s : ι → ℕ} {θ : ι → ℝ} (hθ : ∏ j, θ j ^ s j = 0) : θ ∉ confSet α u s := by
  rintro ⟨-, -, h⟩
  rw [hθ] at h
  exact absurd h (not_lt.2 (mul_pos hu (dirRatio_pos hα s)).le)

/-- `C_n(u)` shrinks as `u` grows. -/
theorem confSet_anti [Nonempty ι] {α : ι → ℝ} (hα : ∀ i, 0 < α i) {u v : ℝ} (huv : u ≤ v)
    (s : ι → ℕ) : confSet α v s ⊆ confSet α u s := fun _ ⟨h0, h1, h2⟩ =>
  ⟨h0, h1, lt_of_le_of_lt (mul_le_mul_of_nonneg_right huv (dirRatio_pos hα s).le) h2⟩

/-! ### Convexity of `C_n(u)` (remark after Theorem 2.4) -/

/-- Weighted AM–GM for the likelihood: `(θ^s)^a (θ'^s)^b ≤ (aθ + bθ')^s` for `a + b = 1`. -/
lemma prod_rpow_le_prod_add {θ θ' : ι → ℝ} (h0 : ∀ j, 0 ≤ θ j) (h0' : ∀ j, 0 ≤ θ' j)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (s : ι → ℕ) :
    (∏ j, θ j ^ s j) ^ a * (∏ j, θ' j ^ s j) ^ b ≤ ∏ j, (a * θ j + b * θ' j) ^ s j := by
  rw [← Real.finsetProd_rpow _ _ (fun j _ => pow_nonneg (h0 j) _),
    ← Real.finsetProd_rpow _ _ (fun j _ => pow_nonneg (h0' j) _), ← prod_mul_distrib]
  refine prod_le_prod₀ (fun j _ => ?_) fun j _ => ?_
  · exact mul_nonneg (Real.rpow_nonneg (pow_nonneg (h0 j) _) _)
      (Real.rpow_nonneg (pow_nonneg (h0' j) _) _)
  · rw [← Real.rpow_pow_comm (h0 j), ← Real.rpow_pow_comm (h0' j), ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg (h0 j) _) (Real.rpow_nonneg (h0' j) _))
      (Real.geom_mean_le_arith_mean2_weighted ha hb (h0 j) (h0' j) hab) _

/-- **Remark after Theorem 2.4.** `C_n(u)` is a convex subset of the simplex. -/
theorem convex_confSet [Nonempty ι] {α : ι → ℝ} (hα : ∀ i, 0 < α i) {u : ℝ} (hu : 0 ≤ u)
    (s : ι → ℕ) : Convex ℝ (confSet α u s) := by
  refine convex_iff_forall_pos.2 fun θ hθ θ' hθ' a b ha hb hab => ?_
  obtain ⟨h0, h1, h2⟩ := hθ
  obtain ⟨h0', h1', h2'⟩ := hθ'
  have hc : 0 ≤ u * dirRatio α s := mul_nonneg hu (dirRatio_pos hα s).le
  refine ⟨fun j => ?_, ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha.le (h0 j)) (mul_nonneg hb.le (h0' j))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, h1, h1',
      mul_one, hab]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hlt : (u * dirRatio α s) ^ a * (u * dirRatio α s) ^ b <
        (∏ j, θ j ^ s j) ^ a * (∏ j, θ' j ^ s j) ^ b :=
      mul_lt_mul'' (Real.rpow_lt_rpow hc h2 ha) (Real.rpow_lt_rpow hc h2' hb)
        (Real.rpow_nonneg hc _) (Real.rpow_nonneg hc _)
    have hcc : (u * dirRatio α s) ^ a * (u * dirRatio α s) ^ b = u * dirRatio α s := by
      rw [← Real.rpow_add' hc (by rw [hab]; exact one_ne_zero), hab, Real.rpow_one]
    rw [hcc] at hlt
    exact hlt.trans_le (prod_rpow_le_prod_add h0 h0' ha.le hb.le hab s)

/-! ### Corollary 2.5: marginal confidence sequences -/

/-- `j⁺_{n,i}(u) = sup {θ_i : θ ∈ C_n(u)}`. -/
noncomputable def jUpper (α : ι → ℝ) (u : ℝ) (s : ι → ℕ) (i : ι) : ℝ :=
  sSup ((fun θ : ι → ℝ => θ i) '' confSet α u s)

/-- `j⁻_{n,i}(u) = inf {θ_i : θ ∈ C_n(u)}`. -/
noncomputable def jLower (α : ι → ℝ) (u : ℝ) (s : ι → ℕ) (i : ι) : ℝ :=
  sInf ((fun θ : ι → ℝ => θ i) '' confSet α u s)

lemma bddAbove_confSet (α : ι → ℝ) (u : ℝ) (s : ι → ℕ) (i : ι) :
    BddAbove ((fun θ : ι → ℝ => θ i) '' confSet α u s) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨θ, ⟨h0, h1, -⟩, rfl⟩
  exact (single_le_sum (fun j _ => h0 j) (mem_univ i)).trans h1.le

lemma bddBelow_confSet (α : ι → ℝ) (u : ℝ) (s : ι → ℕ) (i : ι) :
    BddBelow ((fun θ : ι → ℝ => θ i) '' confSet α u s) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨θ, ⟨h0, -, -⟩, rfl⟩
  exact h0 i

section Probability

variable [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] [Nonempty ι]

/-! ### Theorem 2.2 -/

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
lemma integral_bfProc_zero [IsProbabilityMeasure μ] {α : ι → ℝ} (hα : ∀ i, 0 < α i)
    (θ₀ : ι → ℝ) (X : ℕ → Ω → ι) : μ[bfProc α θ₀ X 0] = 1 := by
  simp [bfProc_zero hα]

/-- **Theorem 2.2.** Under independent `Multinomial(1, θ₀)` observations the posterior odds reach
`1/u` with probability at most `u`: `P_{θ₀}(∃ n, O_n(θ₀) ≥ 1/u) ≤ u`, for every `u > 0` and
every `θ₀` in the closed simplex (zero entries allowed). The paper's `u = 0` reads `1/0 = ∞`; here
`1/0 = 0`, so it is stated separately as `measure_exists_prod_pow_eq_zero`. -/
theorem measure_exists_le_bfProc_le [IsProbabilityMeasure μ] {X : ℕ → Ω → ι} {θ₀ : ι → ℝ}
    (h : IsIIDCat μ X θ₀)
    {α : ι → ℝ} (hα : ∀ i, 0 < α i) {u : ℝ} (hu : 0 < u) :
    μ {ω | ∃ n, 1 / u ≤ bfProc α θ₀ X n ω} ≤ ENNReal.ofReal u := by
  have h1 := ville_prob (supermartingale_bfProc h hα)
    (fun n ω => bfProc_nonneg hα h.nonneg X n ω) (integral_bfProc_zero hα θ₀ X).le
    (one_div_pos.2 hu)
  rwa [one_div_one_div] at h1

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- `O_n(θ₀) > 0` as long as every observation so far has positive null probability. -/
lemma bfProc_pos_of {α θ₀ : ι → ℝ} (hα : ∀ i, 0 < α i) (hθ : ∀ j, 0 ≤ θ₀ j)
    {X : ℕ → Ω → ι} {ω : Ω} (hX : ∀ k, θ₀ (X k ω) ≠ 0) (n : ℕ) : 0 < bfProc α θ₀ X n ω := by
  rw [bfProc_eq_predLR hα]
  refine prod_pos fun k _ => div_pos ?_ (lt_of_le_of_ne (hθ _) (Ne.symm (hX (k + 1))))
  unfold pred
  have hs : 0 < ∑ i, α i := sum_pos (fun i _ => hα i) univ_nonempty
  have hc : (0 : ℝ) ≤ ∑ i, (counts X k ω i : ℝ) := sum_nonneg fun i _ => Nat.cast_nonneg _
  have hj : (0 : ℝ) ≤ (counts X k ω (X (k + 1) ω) : ℝ) := Nat.cast_nonneg _
  exact div_pos (add_pos_of_pos_of_nonneg (hα _) hj) (add_pos_of_pos_of_nonneg hs hc)

/-! ### Eq. (7) and Theorem 2.4 -/

/-- **Eq. (7).** The sequential p-value `p_0 = 1`, `p_n = min(p_{n−1}, 1/O_n(θ₀))` is anytime
valid: `P_{θ₀}(∃ n, p_n ≤ u) ≤ u` for every `u ∈ [0, 1]`, for every null `θ₀` in the closed
simplex. -/
theorem isAnytimeValid_seqP [IsProbabilityMeasure μ] {X : ℕ → Ω → ι} {θ₀ : ι → ℝ}
    (h : IsIIDCat μ X θ₀) {α : ι → ℝ} (hα : ∀ i, 0 < α i) :
    IsAnytimeValid μ (seqP (bfProc α θ₀ X)) := by
  intro s hs0 hs1
  have hv := mPValue_anytime (supermartingale_bfProc h hα)
    (fun n ω => bfProc_nonneg hα h.nonneg X n ω) (integral_bfProc_zero hα θ₀ X).le s hs0 hs1
  calc μ {ω | ∃ n, seqP (bfProc α θ₀ X) n ω ≤ s}
      ≤ μ ({ω | ∃ n, mPValue (bfProc α θ₀ X) n ω ≤ s} ∪ {ω | ∃ k, θ₀ (X k ω) = 0}) := by
        refine measure_mono fun ω ⟨n, hn⟩ => ?_
        by_cases hz : ∃ k, θ₀ (X k ω) = 0
        · exact Or.inr hz
        · push Not at hz
          refine Or.inl ⟨n, ?_⟩
          rwa [← seqP_eq_mPValue (bfProc_zero hα θ₀ X ω) (bfProc_pos_of hα h.nonneg hz)]
    _ ≤ μ {ω | ∃ n, mPValue (bfProc α θ₀ X) n ω ≤ s} + μ {ω | ∃ k, θ₀ (X k ω) = 0} :=
        measure_union_le _ _
    _ ≤ ENNReal.ofReal s := by rw [h.null_zero, add_zero]; exact hv

/-- Eq. (7) at stopping times: for `θ₀ > 0` the sequential p-value is an always valid p-value
process (Johari et al.'s Definition 1) for the data filtration. -/
theorem isAlwaysValidPValue_seqP [IsProbabilityMeasure μ] {X : ℕ → Ω → ι} {θ₀ : ι → ℝ}
    (h : IsIIDCat μ X θ₀) (hθ : ∀ j, 0 < θ₀ j) {α : ι → ℝ} (hα : ∀ i, 0 < α i) :
    IsAlwaysValidPValue (catFiltration X h.meas) μ (seqP (bfProc α θ₀ X)) := by
  have heq : seqP (bfProc α θ₀ X) = mPValue (bfProc α θ₀ X) := by
    funext n ω
    exact seqP_eq_mPValue (bfProc_zero hα θ₀ X ω)
      (bfProc_pos_of hα h.nonneg fun k => (hθ _).ne') n
  rw [heq]
  exact mPValue_isAlwaysValid (supermartingale_bfProc h hα)
    (fun n ω => bfProc_nonneg hα h.nonneg X n ω) (integral_bfProc_zero hα θ₀ X).le

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] [Nonempty ι] in
/-- `θ^{Sₙ} > 0` as long as every observation so far has positive probability under `θ`. -/
lemma prod_pow_counts_pos {X : ℕ → Ω → ι} {θ : ι → ℝ} (hθ : ∀ j, 0 ≤ θ j) {ω : Ω}
    (hz : ∀ k, θ (X k ω) ≠ 0) (n : ℕ) : 0 < ∏ j, θ j ^ counts X n ω j := by
  refine prod_pos fun j _ => ?_
  rcases Nat.eq_zero_or_pos (counts X n ω j) with h0 | h0
  · rw [h0, pow_zero]; exact one_pos
  · obtain ⟨k, hk⟩ := Finset.card_pos.1 h0
    have hkj : X (k + 1) ω = j := (Finset.mem_filter.1 hk).2
    have hne : θ j ≠ 0 := hkj ▸ hz (k + 1)
    exact pow_pos (lt_of_le_of_ne (hθ j) (Ne.symm hne)) _

omit [Nonempty ι] in
/-- Theorem 2.2 at `u = 0`, under the paper's convention `1/0 = ∞`: the event `O_n(θ₀) = ∞`,
that is `θ₀^{Sₙ} = 0`, has probability `0` under the null. -/
theorem measure_exists_prod_pow_eq_zero [IsProbabilityMeasure μ] {X : ℕ → Ω → ι} {θ₀ : ι → ℝ}
    (h : IsIIDCat μ X θ₀) : μ {ω | ∃ n, ∏ j, θ₀ j ^ counts X n ω j = 0} = 0 := by
  refine measure_mono_null (fun ω ⟨n, hn⟩ => ?_) h.null_zero
  show ∃ k, θ₀ (X k ω) = 0
  by_contra hz
  push Not at hz
  exact (prod_pow_counts_pos h.nonneg hz n).ne' hn

/-- **Theorem 2.4**, complement form: `P_θ(∃ n, θ ∉ C_n(u)) ≤ u` for `u > 0`. -/
theorem measure_exists_notMem_confSet_le [IsProbabilityMeasure μ] {X : ℕ → Ω → ι} {θ : ι → ℝ}
    (h : IsIIDCat μ X θ) {α : ι → ℝ} (hα : ∀ i, 0 < α i) {u : ℝ} (hu : 0 < u) :
    μ {ω | ∃ n, θ ∉ confSet α u (counts X n ω)} ≤ ENNReal.ofReal u := by
  calc μ {ω | ∃ n, θ ∉ confSet α u (counts X n ω)}
      ≤ μ ({ω | ∃ n, 1 / u ≤ bfProc α θ X n ω} ∪ {ω | ∃ k, θ (X k ω) = 0}) := by
        refine measure_mono fun ω ⟨n, hn⟩ => ?_
        by_cases hz : ∃ k, θ (X k ω) = 0
        · exact Or.inr hz
        · push Not at hz
          refine Or.inl ⟨n, ?_⟩
          have hP := prod_pow_counts_pos h.nonneg hz n
          rw [mem_confSet_iff hu hP] at hn
          push Not at hn
          exact hn h.nonneg h.sum_eq_one
    _ ≤ μ {ω | ∃ n, 1 / u ≤ bfProc α θ X n ω} + μ {ω | ∃ k, θ (X k ω) = 0} :=
        measure_union_le _ _
    _ ≤ ENNReal.ofReal u := by rw [h.null_zero, add_zero]; exact measure_exists_le_bfProc_le h hα hu

/-- **Theorem 2.4.** If `X 1, X 2, …` are independent `Multinomial(1, θ)`, the confidence
sequence `C_n(u) = {θ ∈ Δ : O_n(θ) < 1/u}` contains `θ` for all `n` with probability at least
`1 − u`, for every `u > 0` and every `θ` in the closed simplex. -/
theorem confSet_coverage_of_pos [IsProbabilityMeasure μ] {X : ℕ → Ω → ι} {θ : ι → ℝ}
    (h : IsIIDCat μ X θ)
    {α : ι → ℝ} (hα : ∀ i, 0 < α i) {u : ℝ} (hu : 0 < u) :
    1 - u ≤ μ.real {ω | ∀ n, θ ∈ confSet α u (counts X n ω)} := by
  refine one_sub_le_measureReal hu.le ?_
  simpa only [not_forall] using measure_exists_notMem_confSet_le h hα hu

omit [Nonempty ι] in
/-- Theorem 2.4 at `u = 0`: `C_n(0) = {θ : O_n(θ) < ∞}` contains the true `θ` for all `n`
almost surely. -/
theorem measure_exists_notMem_confSet_zero [IsProbabilityMeasure μ] {X : ℕ → Ω → ι} {θ : ι → ℝ}
    (h : IsIIDCat μ X θ)
    (α : ι → ℝ) : μ {ω | ∃ n, θ ∉ confSet α 0 (counts X n ω)} = 0 := by
  refine measure_mono_null (fun ω ⟨n, hn⟩ => ?_) h.null_zero
  show ∃ k, θ (X k ω) = 0
  by_contra hz
  push Not at hz
  refine hn ⟨h.nonneg, h.sum_eq_one, ?_⟩
  rw [zero_mul]
  exact prod_pow_counts_pos h.nonneg hz n

/-- **Theorem 2.4** for every `u ∈ [0, 1]`, as printed (`u = 0` read as `1/0 = ∞`). -/
theorem confSet_coverage_of_nonneg [IsProbabilityMeasure μ] {X : ℕ → Ω → ι} {θ : ι → ℝ}
    (h : IsIIDCat μ X θ) {α : ι → ℝ} (hα : ∀ i, 0 < α i) {u : ℝ} (hu : 0 ≤ u) :
    1 - u ≤ μ.real {ω | ∀ n, θ ∈ confSet α u (counts X n ω)} := by
  rcases hu.lt_or_eq with hu | hu
  · exact confSet_coverage_of_pos h hα hu
  · subst hu
    refine one_sub_le_measureReal le_rfl ?_
    simp only [not_forall, ENNReal.ofReal_zero, nonpos_iff_eq_zero]
    exact measure_exists_notMem_confSet_zero h α

/-- **Corollary 2.5.** With `j^±_{n,i}(u)` the extremes of `θ_i` over `C_n(u)`,
`P_θ(∀ i, θ_i ∈ ⋂_n [j⁻_{n,i}(u), j⁺_{n,i}(u)]) ≥ 1 − u`. -/
theorem jInterval_coverage [IsProbabilityMeasure μ] {X : ℕ → Ω → ι} {θ : ι → ℝ} (h : IsIIDCat μ X θ)
    {α : ι → ℝ} (hα : ∀ i, 0 < α i) {u : ℝ} (hu : 0 ≤ u) :
    1 - u ≤ μ.real {ω | ∀ i, ∀ n, θ i ∈
      Set.Icc (jLower α u (counts X n ω) i) (jUpper α u (counts X n ω) i)} := by
  refine le_trans (confSet_coverage_of_nonneg h hα hu) (measureReal_mono fun ω hω i n => ?_)
  exact ⟨csInf_le (bddBelow_confSet α u _ i) ⟨θ, hω n, rfl⟩,
    le_csSup (bddAbove_confSet α u _ i) ⟨θ, hω n, rfl⟩⟩

end Probability

end LindonMalek
end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.LindonMalek

@[deprecated (since := "2026-12-13")] alias thm_2_2 := measure_exists_le_bfProc_le
@[deprecated (since := "2026-12-13")] alias eq_7 := isAnytimeValid_seqP
@[deprecated (since := "2026-12-13")] alias eq_7_isAlwaysValid := isAlwaysValidPValue_seqP
@[deprecated (since := "2026-12-13")] alias thm_2_2_zero := measure_exists_prod_pow_eq_zero
@[deprecated (since := "2026-12-13")] alias thm_2_4_measure := measure_exists_notMem_confSet_le
@[deprecated (since := "2026-12-13")] alias thm_2_4 := confSet_coverage_of_pos
@[deprecated (since := "2026-12-13")] alias thm_2_4_zero := measure_exists_notMem_confSet_zero
@[deprecated (since := "2026-12-13")] alias thm_2_4_of_nonneg := confSet_coverage_of_nonneg
@[deprecated (since := "2026-12-13")] alias cor_2_5 := jInterval_coverage

end ExperimentLib.LindonMalek

namespace ExperimentLib.LindonMalek

@[deprecated (since := "2026-12-13")] alias lemma_A_1 := ville_maximal
@[deprecated (since := "2026-12-13")] alias lemma_A_1_const := ville_maximal_of_const

end ExperimentLib.LindonMalek
