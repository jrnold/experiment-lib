module

public import ExperimentLib.Probability.Martingale.Ville

/-!
# Always valid p-values

The p-value counterpart of Ville's inequality [johari2022]: a process of p-values is always
valid when it is super-uniform at every stopping time, and the reciprocal running maximum of a
nonnegative supermartingale is one.

## Main definitions

* `IsAnytimeValid μ p`: `μ{∃ n, p n ≤ s} ≤ s` for every `s ∈ [0,1]` (a uniform-in-time bound).
* `IsAlwaysValidPValue 𝒢 μ p`: `p n ∈ [0,1]`, `p` is adapted, and `μ{T < ∞, p_T ≤ s} ≤ s` for
  every stopping time `T` and `s ∈ [0,1]`.
* `mPValue f n = 1 / max 1 (max_{k ≤ n} f k)`.

## Main results

* `IsAnytimeValid.at_randomTime`: an anytime-valid process is super-uniform at every random
  time, stopping time or not. `IsAnytimeValid.iInf_le`: also in the limit,
  `μ{inf_n p_n ≤ s} ≤ s`.
* `isAlwaysValidPValue_iff`: for adapted `[0,1]`-valued processes, the stopping-time definition
  is equivalent to anytime validity (the hitting time of `[0, s]` is a stopping time).
* `mPValue_isAlwaysValid`, `mPValue_anytime`: a nonnegative supermartingale with `E f 0 ≤ 1`
  gives an always valid p-value (by Ville's inequality).

## Implementation notes

Collected from `Papers/JohariKoomenPekelisWalsh/AlwaysValid.lean` (arXiv:1512.04922v3, §4),
whose definitions `LindonMalek` and `LindonSandenShirikian` reused.

## References

* [johari2022]
* [ville1939]
-/

@[expose] public section

open MeasureTheory Finset Filter Topology
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory

open ExperimentLib.Probability.Martingale

namespace ExperimentLib
namespace Statistics
namespace Sequential

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {𝒢 : Filtration ℕ m0}

/-! ### Definitions -/

/-- Anytime validity: `μ{∃ n, p n ≤ s} ≤ s` for every `s ∈ [0,1]`. -/
def IsAnytimeValid (μ : Measure Ω) (p : ℕ → Ω → ℝ) : Prop :=
  ∀ s : ℝ, 0 ≤ s → s ≤ 1 → μ {ω | ∃ n, p n ω ≤ s} ≤ ENNReal.ofReal s

/-- **Always valid p-value process** (Johari et al., Definition 1): a `[0,1]`-valued adapted
process that is super-uniform at every (possibly infinite) stopping time `T`, i.e.
`μ{T < ∞, p_T ≤ s} ≤ s`. -/
structure IsAlwaysValidPValue (𝒢 : Filtration ℕ m0) (μ : Measure Ω) (p : ℕ → Ω → ℝ) :
    Prop where
  mem_Icc : ∀ n ω, p n ω ∈ Set.Icc (0 : ℝ) 1
  adapted : Adapted 𝒢 p
  valid : ∀ T : Ω → WithTop ℕ, IsStoppingTime 𝒢 T → ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
    μ {ω | ∃ n : ℕ, T ω = n ∧ p n ω ≤ s} ≤ ENNReal.ofReal s

/-- An anytime-valid process is super-uniform at any random time `T`, a stopping time or not. -/
theorem IsAnytimeValid.at_randomTime {p : ℕ → Ω → ℝ} (h : IsAnytimeValid μ p)
    (T : Ω → WithTop ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    μ {ω | ∃ n : ℕ, T ω = n ∧ p n ω ≤ s} ≤ ENNReal.ofReal s :=
  le_trans (measure_mono (by rintro ω ⟨n, _, hn⟩; exact ⟨n, hn⟩)) (h s hs0 hs1)

/-- Anytime validity also covers the limit: `μ{inf_n p_n ≤ s} ≤ s`. So the stopping-time bound
holds at an infinite stopping time under the reading `p_∞ = inf_n p_n` (the limit of a monotone
p-value process). -/
theorem IsAnytimeValid.iInf_le [IsProbabilityMeasure μ] {p : ℕ → Ω → ℝ}
    (h : IsAnytimeValid μ p) {s : ℝ} (hs0 : 0 ≤ s) :
    μ {ω | ⨅ n, p n ω ≤ s} ≤ ENNReal.ofReal s := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hsub : {ω | ⨅ n, p n ω ≤ s} ⊆ {ω | ∃ n, p n ω ≤ s + ε} := by
    intro ω hω
    have hlt : ⨅ n, p n ω < s + ε := lt_of_le_of_lt hω (by simpa using hε)
    obtain ⟨n, hn⟩ := exists_lt_of_ciInf_lt hlt
    exact ⟨n, hn.le⟩
  by_cases hlt : s + ε ≤ 1
  · calc μ {ω | ⨅ n, p n ω ≤ s} ≤ μ {ω | ∃ n, p n ω ≤ s + ε} := measure_mono hsub
      _ ≤ ENNReal.ofReal (s + ε) := h _ (by positivity) hlt
      _ = ENNReal.ofReal s + ε := by
          rw [ENNReal.ofReal_add hs0 ε.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  · calc μ {ω | ⨅ n, p n ω ≤ s} ≤ 1 := prob_le_one
      _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ ENNReal.ofReal (s + ε) := ENNReal.ofReal_le_ofReal (not_le.1 hlt).le
      _ = ENNReal.ofReal s + ε := by
          rw [ENNReal.ofReal_add hs0 ε.coe_nonneg, ENNReal.ofReal_coe_nnreal]

/-- The hitting time of `{p ≤ s}` is finite exactly when `p` ever reaches `[0, s]`, and then the
p-value at that time is at most `s`. -/
lemma exists_le_iff_hitting {p : ℕ → Ω → ℝ} (s : ℝ) (ω : Ω) :
    (∃ n, p n ω ≤ s) ↔ ∃ n : ℕ, hittingAfter p (Set.Iic s) 0 ω = n ∧ p n ω ≤ s := by
  constructor
  · rintro ⟨n, hn⟩
    have hne : hittingAfter p (Set.Iic s) 0 ω ≠ ⊤ := by
      rw [Ne, hittingAfter_eq_top_iff]
      push Not
      exact ⟨n, Nat.zero_le n, hn⟩
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 hne
    refine ⟨m, hm.symm, ?_⟩
    have := hittingAfter_mem_set_of_ne_top (u := p) (s := Set.Iic s) (n := 0) hne
    simp only [← hm] at this
    exact this
  · rintro ⟨n, _, hn⟩
    exact ⟨n, hn⟩

/-- The stopping-time definition is equivalent to anytime validity, for adapted `[0,1]`-valued
processes. The forward direction applies it at the first time `p ≤ s`. -/
theorem isAlwaysValidPValue_iff {p : ℕ → Ω → ℝ} :
    IsAlwaysValidPValue 𝒢 μ p ↔
      (∀ n ω, p n ω ∈ Set.Icc (0 : ℝ) 1) ∧ Adapted 𝒢 p ∧ IsAnytimeValid μ p := by
  constructor
  · intro h
    refine ⟨h.mem_Icc, h.adapted, fun s hs0 hs1 => ?_⟩
    have hT : IsStoppingTime 𝒢 (hittingAfter p (Set.Iic s) 0) :=
      h.adapted.isStoppingTime_hittingAfter measurableSet_Iic
    have := h.valid _ hT s hs0 hs1
    have hset : {ω | ∃ n, p n ω ≤ s} =
        {ω | ∃ n : ℕ, hittingAfter p (Set.Iic s) 0 ω = n ∧ p n ω ≤ s} := by
      ext ω
      exact exists_le_iff_hitting s ω
    rwa [hset]
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun T _ s hs0 hs1 => h3.at_randomTime T hs0 hs1⟩

/-! ### The p-value of a nonnegative supermartingale -/

/-- `p_n = 1 / max 1 (max_{k ≤ n} f k)`: the p-value process of a nonnegative supermartingale
(the mSPRT p-value `min(1, 1/max_{k≤n} Λ_k)` when `f` is a mixture likelihood ratio). -/
noncomputable def mPValue (f : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  1 / max 1 (runMax f n ω)

lemma mPValue_mem_Icc (f : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : mPValue f n ω ∈ Set.Icc (0 : ℝ) 1 := by
  have h1 : (1 : ℝ) ≤ max 1 (runMax f n ω) := le_max_left _ _
  have hpos : (0 : ℝ) < max 1 (runMax f n ω) := lt_of_lt_of_le one_pos h1
  refine ⟨by unfold mPValue; positivity, ?_⟩
  unfold mPValue
  rw [div_le_one hpos]
  exact h1

/-- The supermartingale p-value is nonincreasing in `n`. -/
lemma mPValue_anti (f : ℕ → Ω → ℝ) (ω : Ω) : Antitone fun n => mPValue f n ω := by
  intro n m hnm
  have h1 : (0 : ℝ) < max 1 (runMax f n ω) := lt_of_lt_of_le one_pos (le_max_left _ _)
  unfold mPValue
  exact one_div_le_one_div_of_le h1 (max_le_max le_rfl (runMax_mono f ω hnm))

/-- `p_n ≤ s` with `0 < s < 1` forces some `f k ≥ 1/s`, `k ≤ n`. -/
lemma exists_le_of_mPValue_le {f : ℕ → Ω → ℝ} {n : ℕ} {ω : Ω} {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) (h : mPValue f n ω ≤ s) : ∃ k, 1 / s ≤ f k ω := by
  have hpos : (0 : ℝ) < max 1 (runMax f n ω) := lt_of_lt_of_le one_pos (le_max_left _ _)
  unfold mPValue at h
  have h2 : 1 / s ≤ max 1 (runMax f n ω) := by
    rw [div_le_iff₀ hpos] at h
    rw [div_le_iff₀ hs0]
    linarith
  have h3 : 1 < 1 / s := by rw [lt_div_iff₀ hs0]; linarith
  rcases le_max_iff.1 h2 with h4 | h4
  · exact absurd h4 (not_le.2 h3)
  · obtain ⟨k, _, hk⟩ := (le_runMax_iff f n ω _).1 h4
    exact ⟨k, hk⟩

/-- For `0 < s < 1`, `p_n ≤ s` iff the running maximum has reached `1/s`. -/
lemma mPValue_le_iff (f : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    mPValue f n ω ≤ s ↔ 1 / s ≤ runMax f n ω := by
  have hpos : (0 : ℝ) < max 1 (runMax f n ω) := lt_of_lt_of_le one_pos (le_max_left _ _)
  have h3 : 1 < 1 / s := by rw [lt_div_iff₀ hs0]; linarith
  unfold mPValue
  rw [div_le_iff₀ hpos, ← div_le_iff₀' hs0]
  constructor
  · intro h
    rcases le_max_iff.1 h with h4 | h4
    · exact absurd h4 (not_le.2 h3)
    · exact h4
  · intro h
    exact le_trans h (le_max_right _ _)

/-- A nonnegative supermartingale with `E f 0 ≤ 1` under a probability measure gives an anytime
valid p-value (Ville's inequality at `1/s`). -/
theorem mPValue_anytime [IsProbabilityMeasure μ] {f : ℕ → Ω → ℝ}
    (hsup : Supermartingale f 𝒢 μ) (hnn : 0 ≤ f) (h0 : μ[f 0] ≤ 1) :
    IsAnytimeValid μ (mPValue f) := by
  intro s hs0 hs1
  rcases eq_or_lt_of_le hs1 with rfl | hs1'
  · simpa using prob_le_one
  rcases eq_or_lt_of_le hs0 with rfl | hs0'
  · have : {ω | ∃ n, mPValue f n ω ≤ 0} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_le]
      intro n
      have hpos : (0 : ℝ) < max 1 (runMax f n ω) := lt_of_lt_of_le one_pos (le_max_left _ _)
      unfold mPValue
      positivity
    simp [this]
  calc μ {ω | ∃ n, mPValue f n ω ≤ s} ≤ μ {ω | ∃ k, 1 / s ≤ f k ω} :=
        measure_mono fun ω ⟨n, hn⟩ => exists_le_of_mPValue_le hs0' hs1' hn
    _ ≤ ENNReal.ofReal (1 / (1 / s)) := ville_prob hsup hnn h0 (by positivity)
    _ = ENNReal.ofReal s := by rw [one_div_one_div]

/-- **Always valid p-values from a nonnegative supermartingale**:
`p_n = 1 / max 1 (max_{k ≤ n} f k)` is an always valid p-value when `E f 0 ≤ 1`. -/
theorem mPValue_isAlwaysValid [IsProbabilityMeasure μ] {f : ℕ → Ω → ℝ}
    (hsup : Supermartingale f 𝒢 μ) (hnn : 0 ≤ f) (h0 : μ[f 0] ≤ 1) :
    IsAlwaysValidPValue 𝒢 μ (mPValue f) := by
  refine isAlwaysValidPValue_iff.2 ⟨mPValue_mem_Icc f, fun n => ?_, mPValue_anytime hsup hnn h0⟩
  have hf : ∀ k, k ≤ n → Measurable[𝒢 n] (f k) := fun k hk =>
    (hsup.stronglyAdapted.adapted k).mono (𝒢.mono hk) le_rfl
  have hR : Measurable[𝒢 n] (runMax f n) := @measurable_runMax Ω (𝒢 n) f n hf
  unfold mPValue
  exact (measurable_const.max hR).const_div 1

end Sequential
end Statistics
end ExperimentLib


/-! ### Deprecated names from the former `Foundations/` folder -/

namespace ExperimentLib.Foundations.Sequential

@[deprecated (since := "2026-12-13")]
alias IsAnytimeValid := ExperimentLib.Statistics.Sequential.IsAnytimeValid
@[deprecated (since := "2026-12-13")]
alias IsAlwaysValidPValue := ExperimentLib.Statistics.Sequential.IsAlwaysValidPValue
@[deprecated (since := "2026-12-13")]
alias IsAnytimeValid.at_randomTime :=
  ExperimentLib.Statistics.Sequential.IsAnytimeValid.at_randomTime
@[deprecated (since := "2026-12-13")]
alias IsAnytimeValid.iInf_le := ExperimentLib.Statistics.Sequential.IsAnytimeValid.iInf_le
@[deprecated (since := "2026-12-13")]
alias exists_le_iff_hitting := ExperimentLib.Statistics.Sequential.exists_le_iff_hitting
@[deprecated (since := "2026-12-13")]
alias isAlwaysValidPValue_iff := ExperimentLib.Statistics.Sequential.isAlwaysValidPValue_iff
@[deprecated (since := "2026-12-13")]
alias mPValue := ExperimentLib.Statistics.Sequential.mPValue
@[deprecated (since := "2026-12-13")]
alias mPValue_mem_Icc := ExperimentLib.Statistics.Sequential.mPValue_mem_Icc
@[deprecated (since := "2026-12-13")]
alias mPValue_anti := ExperimentLib.Statistics.Sequential.mPValue_anti
@[deprecated (since := "2026-12-13")]
alias exists_le_of_mPValue_le := ExperimentLib.Statistics.Sequential.exists_le_of_mPValue_le
@[deprecated (since := "2026-12-13")]
alias mPValue_le_iff := ExperimentLib.Statistics.Sequential.mPValue_le_iff
@[deprecated (since := "2026-12-13")]
alias mPValue_anytime := ExperimentLib.Statistics.Sequential.mPValue_anytime
@[deprecated (since := "2026-12-13")]
alias mPValue_isAlwaysValid := ExperimentLib.Statistics.Sequential.mPValue_isAlwaysValid

end ExperimentLib.Foundations.Sequential
