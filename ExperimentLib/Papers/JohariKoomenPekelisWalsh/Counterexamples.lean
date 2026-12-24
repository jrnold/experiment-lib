/-
Counterexamples to two details of Theorem 1 of Johari, Pekelis & Walsh (arXiv:1512.04922v3).

* `not_isAnytimeValid_of_ae_nesting` (a caveat on **Theorem 1(1)**): the paper asks that `T(α)` be
  a.s. nonincreasing and `δ(α)` a.s. nondecreasing in `α`. Read as nesting of the whole family off
  one null set, the theorem holds (`seqPValue_anytime_ae`). Read for each pair `α ≤ β` separately,
  with a null set that depends on the pair, it fails. On `[0,1]` with Lebesgue measure, let
  `δ(α) = 1` and `T(α) = 1` exactly when `ω = 100α`. Each `δ(α)` has size `0`, each pair is
  nested off a null set, yet `p_1(ω) ≤ ω/100`, so `P(p_1 ≤ 1/1000) ≥ 1/10`.
* `seqPValue_roundtrip_ne` (**Theorem 1(2)**, last sentence): starting from a sequential test with
  `T = ∞` whenever `δ = 0`, the test recovered from its p-value need not be the original one. On
  a fair coin, reject at `n = 1` on heads iff `α > 1/2`. The p-value on heads is `1/2` from
  `n = 1` on, so `T̃(1/2) < ∞ = T(1/2)` on heads (probability `1/2`). The identity holds where
  `α ↦ T(α)` is right-continuous (`pTest_seqPValue_eq`). For the same reason the correspondence
  in the remark after Theorem 1 is not onto (`rt_not_represented`).
-/
module

public import ExperimentLib.Papers.JohariKoomenPekelisWalsh.AlwaysValid
public import ExperimentLib.Probability.FairCoin
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace ExperimentLib
namespace JohariKoomenPekelisWalsh

open Statistics.Sequential Probability
namespace Counterexamples

/-! ### Theorem 1(1) with pairwise almost-sure nesting -/

/-- `T(α)(ω) = 1` if `ω = 100α`, else `∞`. -/
noncomputable def aeT (α ω : ℝ) : WithTop ℕ := if ω = 100 * α then 1 else ⊤

/-- `δ(α)(ω) = 1` iff `ω = 100α`. -/
noncomputable def aeδ (α ω : ℝ) : Bool := decide (ω = 100 * α)

/-- Lebesgue measure on `[0,1]`. -/
noncomputable def aeμ : Measure ℝ := volume.restrict (Set.Icc 0 1)

instance : IsProbabilityMeasure aeμ := ⟨by simp [aeμ]⟩

lemma aeμ_singleton (x : ℝ) : aeμ {x} = 0 :=
  measure_mono_null (Set.Subset.refl _) (by
    rw [aeμ, Measure.restrict_apply (measurableSet_singleton x)]
    exact measure_mono_null Set.inter_subset_left (measure_singleton x))

/-- Each `δ(α)` has size `0`. -/
theorem aeδ_size (α : ℝ) : aeμ {ω | aeδ α ω = true} = 0 := by
  have : {ω | aeδ α ω = true} = {100 * α} := by
    ext ω; simp [aeδ]
  rw [this, aeμ_singleton]

/-- Each pair `α ≤ β` is nested off a null set: `T(β) ≤ T(α)` and `δ(α) ≤ δ(β)` a.s. -/
theorem ae_nested (α β : ℝ) :
    (∀ᵐ ω ∂aeμ, aeT β ω ≤ aeT α ω) ∧ (∀ᵐ ω ∂aeμ, aeδ α ω = true → aeδ β ω = true) := by
  constructor
  · refine ae_iff.2 (measure_mono_null ?_ (aeμ_singleton (100 * α)))
    intro ω hω
    simp only [Set.mem_ofPred_eq, not_le] at hω
    by_contra hne
    rw [Set.mem_singleton_iff] at hne
    have hT : aeT α ω = ⊤ := ite_eq_right hne
    rw [hT] at hω
    exact not_top_lt hω
  · refine ae_iff.2 (measure_mono_null ?_ (aeμ_singleton (100 * α)))
    intro ω hω
    simp only [Set.mem_ofPred_eq, aeδ, not_imp, decide_eq_true_eq] at hω
    exact hω.1

/-- **Theorem 1(1) fails if each pair is nested only off its own null set.** The derived
p-value is not anytime valid: `P(∃ n, p_n ≤ 1/1000) ≥ 1/10`. -/
theorem not_isAnytimeValid_of_ae_nesting : ¬ IsAnytimeValid aeμ (seqPValue aeT aeδ) := by
  intro h
  have hbound := h (1 / 1000) (by norm_num) (by norm_num)
  have hsub : Set.Ioc (0 : ℝ) (1 / 10) ⊆ {ω | ∃ n, seqPValue aeT aeδ n ω ≤ 1 / 1000} := by
    intro ω hω
    refine ⟨1, ?_⟩
    have hmem : ω / 100 ∈ insert (1 : ℝ)
        {α : ℝ | 0 < α ∧ α < 1 ∧ aeT α ω ≤ ((1 : ℕ) : WithTop ℕ) ∧ aeδ α ω = true} := by
      refine Set.mem_insert_of_mem _ ⟨by linarith [hω.1], by linarith [hω.2], ?_, ?_⟩
      · rw [aeT, ite_eq_left (by ring)]
        exact le_rfl
      · simp only [aeδ, decide_eq_true_eq]
        ring
    calc seqPValue aeT aeδ 1 ω ≤ ω / 100 := csInf_le (seqPValue_bddBelow _ _ _ _) hmem
      _ ≤ 1 / 1000 := by linarith [hω.2]
  have hμ : aeμ (Set.Ioc (0 : ℝ) (1 / 10)) = ENNReal.ofReal (1 / 10) := by
    rw [aeμ, Measure.restrict_apply measurableSet_Ioc,
      Set.inter_eq_left.2 (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc le_rfl (by norm_num))),
      Real.volume_Ioc]
    norm_num
  have := (measure_mono hsub).trans hbound
  rw [hμ] at this
  have h2 := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).1 this
  norm_num at h2

/-! ### Theorem 1(2): the round trip test → p-value → test -/

/-- Reject at `n = 1` on heads iff `α > 1/2`; otherwise never stop. -/
noncomputable def rtT (α : ℝ) (ω : Bool) : WithTop ℕ := if ω = true ∧ 1 / 2 < α then 1 else ⊤

/-- `δ(α) = 1` iff heads and `α > 1/2`; `T = ∞` whenever `δ = 0`. -/
noncomputable def rtδ (α : ℝ) (ω : Bool) : Bool := decide (ω = true ∧ 1 / 2 < α)

/-- The filtration that knows the coin from the start. -/
def rt𝒢 : Filtration ℕ (inferInstance : MeasurableSpace Bool) := Filtration.const ℕ _ le_rfl

/-- The coin test is a sequential test (nested for every outcome, size at most `α`), and it
never gives up: `δ = 0` implies `T = ∞`. -/
theorem rt_isSequentialTest : IsSequentialTest rt𝒢 fairCoin rtT rtδ ∧
    ∀ α ω, rtδ α ω = false → rtT α ω = ⊤ := by
  have hst : ∀ α, IsStoppingTime rt𝒢 (rtT α) := fun α n =>
    (Set.toFinite _ : Set.Finite {ω | rtT α ω ≤ n}).measurableSet
  refine ⟨⟨fun α _ _ => hst α, fun α _ _ => measurableSet_past_of_iff (hst α) fun ω => ?_,
    fun α _ _ => Filter.Eventually.of_forall fun ω hω => ?_, ?_, ?_, ?_⟩, ?_⟩
  · by_cases h : ω = true ∧ 1 / 2 < α <;> simp [rtδ, rtT, h]
  · by_cases h : ω = true ∧ 1 / 2 < α
    · rw [rtT, ite_eq_left h] at hω
      exact absurd hω (by decide)
    · simp only [rtδ, decide_eq_false_iff_not]
      exact h
  · intro ω α β _ hαβ _
    by_cases h : ω = true ∧ 1 / 2 < α
    · have h' : ω = true ∧ 1 / 2 < β := ⟨h.1, lt_of_lt_of_le h.2 hαβ⟩
      rw [rtT, rtT, ite_eq_left h, ite_eq_left h']
    · have hT : rtT α ω = ⊤ := ite_eq_right h
      rw [hT]
      exact le_top
  · intro ω α β _ hαβ _ h
    simp only [rtδ, decide_eq_true_eq] at h ⊢
    exact ⟨h.1, lt_of_lt_of_le h.2 hαβ⟩
  · intro α hα0 _
    by_cases hα : 1 / 2 < α
    · have : {ω | rtδ α ω = true} = {true} := by
        ext ω
        simp only [rtδ, decide_eq_true_eq, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        exact ⟨fun h => h.1, fun h => ⟨h, hα⟩⟩
      rw [this]
      simp only [fairCoin, smul_apply, FunLike.coe_add, Pi.add_apply, Measure.dirac_apply,
        Set.indicator, Set.mem_singleton_iff, Pi.one_apply, smul_eq_mul]
      norm_num
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    · have : {ω | rtδ α ω = true} = ∅ := by
        ext ω
        simp only [rtδ, decide_eq_true_eq, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro _
        exact hα
      simp [this]
  · intro α ω h
    simp only [rtδ, decide_eq_false_iff_not] at h
    simp only [rtT, ite_eq_right h]

/-- **Theorem 1(2), last claim, fails.** On heads the recovered rule stops at a finite time at
`α = 1/2`, while the original never stops there: `T̃(1/2) ≠ T(1/2)`. -/
theorem seqPValue_roundtrip_ne :
    pTest (seqPValue rtT rtδ) (1 / 2) true ≠ rtT (1 / 2) true ∧
      pDecision (seqPValue rtT rtδ) (1 / 2) true ≠ rtδ (1 / 2) true := by
  have hT : rtT (1 / 2) true = ⊤ := by simp [rtT]
  have hp1 : seqPValue rtT rtδ 1 true ≤ 1 / 2 := by
    unfold seqPValue
    rw [Real.sInf_le_iff (seqPValue_bddBelow _ _ _ _) (Set.insert_nonempty _ _)]
    intro ε hε
    refine ⟨1 / 2 + min ε (1 / 2) / 2, Set.mem_insert_of_mem _ ?_, ?_⟩
    · have h1 : 0 < min ε (1 / 2) := lt_min hε (by norm_num)
      have h2 : min ε (1 / 2) ≤ 1 / 2 := min_le_right _ _
      have hgt : (1 : ℝ) / 2 < 1 / 2 + min ε (1 / 2) / 2 := by linarith
      refine ⟨by linarith, by linarith, ?_, ?_⟩
      · simp [rtT, hε]
      · simp [rtδ, hε]
    · have h3 : min ε (1 / 2) ≤ ε := min_le_left _ _
      have h1 : 0 < min ε (1 / 2) := lt_min hε (by norm_num)
      linarith
  have hne : pTest (seqPValue rtT rtδ) (1 / 2) true ≠ ⊤ := by
    unfold pTest
    rw [Ne, hittingAfter_eq_top_iff]
    push Not
    exact ⟨1, Nat.zero_le 1, hp1⟩
  refine ⟨by rw [hT]; exact hne, ?_⟩
  have h1 : pDecision (seqPValue rtT rtδ) (1 / 2) true = true := decide_eq_true hne
  have h2 : rtδ (1 / 2) true = false := by simp [rtδ]
  rw [h1, h2]
  decide

/-- **The correspondence in the remark after Theorem 1 is not onto.** The coin test is a
sequential test that never gives up (`rt_isSequentialTest`), and no `[0,1]`-valued process that is
nonincreasing in `n` gives it through eqs. (4) and (5): such a rule stops at `α = 1/2` if it stops
at every `α > 1/2` by time `1`. -/
theorem rt_not_represented (p : ℕ → Bool → ℝ) (hanti : ∀ ω, Antitone fun n => p n ω) :
    ¬ ∀ α, 0 < α → α < 1 → pTest p α true = rtT α true := by
  intro h
  have h1 : (1 : WithTop ℕ) < pTest p (1 / 2) true := by
    rw [h (1 / 2) (by norm_num) (by norm_num)]
    simp [rtT]
  obtain ⟨α', h2, h3, h4⟩ := pTest_rightContinuous (n := 1) (hanti true) (by norm_num) h1
  rw [h α' (by linarith) h3] at h4
  rw [rtT, ite_eq_left ⟨rfl, h2⟩] at h4
  exact lt_irrefl _ h4

end Counterexamples
end JohariKoomenPekelisWalsh
end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.JohariKoomenPekelisWalsh.Counterexamples

@[deprecated (since := "2026-12-13")] alias thm1_ae_nesting_fails
:= not_isAnytimeValid_of_ae_nesting
@[deprecated (since := "2026-12-13")] alias thm1_roundtrip_fails := seqPValue_roundtrip_ne

end ExperimentLib.JohariKoomenPekelisWalsh.Counterexamples
