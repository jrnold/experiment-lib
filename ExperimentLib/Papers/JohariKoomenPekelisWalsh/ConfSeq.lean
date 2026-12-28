module

public import ExperimentLib.Papers.JohariKoomenPekelisWalsh.AlwaysValid
public import PaperLib.Statistics.Sequential.ConfidenceSequence

/-!
# Always valid confidence intervals are confidence sequences

Definition 2 of [johari2022] asks for coverage at every stopping time, finite or not, and leaves
adaptedness implicit. PaperLib's `IsConfidenceSequence` asks for adapted sets that cover at all
times at once. For adapted sets the two agree.

## Main results

* `isConfidenceSequence_iff_isAlwaysValidCI`: the equivalence.
* `confSeq_isConfidenceSequence`: Proposition 1 as a statement about `IsConfidenceSequence`.

## References

* [johari2022]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ExperimentLib
namespace JohariKoomenPekelisWalsh

open Statistics.Sequential

variable {Ω Θ : Type*} {m0 : MeasurableSpace Ω} {𝒢 : Filtration ℕ m0}

/-- A set that is missed at some time is missed at the first such time, which is a stopping time.
So [coverage at every stopping time](hyp:h) by [adapted sets](hyp:hmeas) gives
[coverage at all times at once](goal). -/
theorem IsAlwaysValidCI.measure_exists_notMem_le {P : Θ → Measure Ω} {CI : ℕ → Ω → Set Θ} {α : ℝ}
    (hmeas : ∀ θ n, MeasurableSet[𝒢 n] {ω | θ ∈ CI n ω}) (h : IsAlwaysValidCI 𝒢 P CI α) (θ : Θ) :
    P θ {ω | ∃ n : ℕ, θ ∉ CI n ω} ≤ ENNReal.ofReal α := by
  classical
  let T : Ω → WithTop ℕ := fun ω =>
    if hω : ∃ n : ℕ, θ ∉ CI n ω then ((Nat.find hω : ℕ) : WithTop ℕ) else ⊤
  have hT : IsStoppingTime 𝒢 T := by
    intro n
    have hset : {ω | T ω ≤ (n : WithTop ℕ)} = ⋃ k ∈ Finset.range (n + 1), {ω | θ ∈ CI k ω}ᶜ := by
      ext ω
      simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_compl_iff, exists_prop]
      change T ω ≤ (n : WithTop ℕ) ↔ ∃ k, k < n + 1 ∧ θ ∉ CI k ω
      constructor
      · intro hle
        by_cases hω : ∃ n : ℕ, θ ∉ CI n ω
        · simp only [T, dif_pos hω] at hle
          exact ⟨Nat.find hω, Nat.lt_succ_of_le (WithTop.coe_le_coe.1 hle), Nat.find_spec hω⟩
        · simp [T, dif_neg hω] at hle
      · rintro ⟨k, hk, hkω⟩
        have hω : ∃ n : ℕ, θ ∉ CI n ω := ⟨k, hkω⟩
        simp only [T, dif_pos hω]
        exact WithTop.coe_le_coe.2 ((Nat.find_min' hω hkω).trans (Nat.lt_succ_iff.1 hk))
    refine (congrArg (MeasurableSet[𝒢 n]) hset).mpr ?_
    exact Finset.measurableSet_biUnion _ fun k hk =>
      𝒢.mono (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) _ (hmeas θ k).compl
  refine (measure_mono fun ω hω => ?_).trans (h θ T hT)
  have hω' : ∃ n : ℕ, θ ∉ CI n ω := hω
  exact ⟨Nat.find hω', by simp only [T, dif_pos hω'], Nat.find_spec hω'⟩

/-- **Definition 2 and confidence sequences.** Under finite measures and a level `0 ≤ α`, sets
`CI n` are [a confidence sequence in PaperLib's sense exactly when they are adapted and an always
valid `(1 − α)`-level confidence interval process](goal). -/
theorem isConfidenceSequence_iff_isAlwaysValidCI {P : Θ → Measure Ω} [∀ θ, IsFiniteMeasure (P θ)]
    {CI : ℕ → Ω → Set Θ} {α : ℝ} (hα : 0 ≤ α) :
    IsConfidenceSequence 𝒢 P CI α ↔
      (∀ θ n, MeasurableSet[𝒢 n] {ω | θ ∈ CI n ω}) ∧ IsAlwaysValidCI 𝒢 P CI α := by
  refine ⟨fun h => ⟨h.1, fun θ T _ => ?_⟩, fun h => ⟨h.1, fun θ => ?_⟩⟩
  · refine (measure_mono fun ω hω => ?_).trans
      ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top (P θ) _) hα).2 (h.2 θ))
    obtain ⟨n, _, hn⟩ := hω
    exact ⟨n, hn⟩
  · exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top (P θ) _) hα).1
      (h.2.measure_exists_notMem_le h.1 θ)

/-- **Proposition 1** for PaperLib's confidence sequences: if [`p θ` is an always valid p-value
under `P θ` for every `θ`](hyp:hp), then [the sets `{θ | α < p θ n}` are a confidence sequence at
level `α`](goal). -/
theorem confSeq_isConfidenceSequence (P : Θ → Measure Ω) [∀ θ, IsFiniteMeasure (P θ)]
    (p : Θ → ℕ → Ω → ℝ) (hp : ∀ θ, IsAlwaysValidPValue 𝒢 (P θ) (p θ)) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) : IsConfidenceSequence 𝒢 P (confSeq p α) α :=
  (isConfidenceSequence_iff_isAlwaysValidCI hα0).2
    ⟨fun θ n => (hp θ).adapted n measurableSet_Ioi, confSeq_isAlwaysValidCI P p hp hα0 hα1⟩

end JohariKoomenPekelisWalsh
end ExperimentLib
