/-
Lemma 3.1 of Lindon, Ham, Tingley & Bojinov (arXiv:2210.08589v5) and the validity half of
Theorem 4.1 and Corollary 4.3, in measure-theoretic form.

* `IsLRProcess 𝒢 P Q E`: for every `n`, `E n` is a version of the likelihood ratio `dQ/dP`
  restricted to `𝒢 n`: nonnegative, integrable, `𝒢 n`-strongly measurable, and
  `∫_s E n dP = Q(s)` for every `s ∈ 𝒢 n`. With `𝒢 n = σ(m_1(Y_1), …, m_n(Y_n))` this is the
  ratio `q(m_1, …, m_n)/p(m_1, …, m_n)` of eq. (1). `InvariantStatistic.lean` builds it from a
  group action and proves eq. (2).
* `IsLRProcess.martingale`, `IsLRProcess.integral_eq_one`, `IsLRProcess.ville`: such a process
  is a nonnegative `P`-martingale with mean one (a test martingale), so it crosses `1/α` with
  probability at most `α`.
* `IsLRProcess.of_agree`: if a null distribution `P'` agrees with `P` on every `𝒢 n` (the law of
  the invariant statistics does not depend on the nuisance parameter, which is what invariance
  buys), `E` is a likelihood-ratio process under `P'` too.
* `martingale_lr_of_invariant`: the invariant likelihood ratio is a test martingale under every null
  distribution, with Ville's bound.
* `pValue_typeI`, `confSet_coverage`: the p-value `1/E_n` and the confidence sequence
  `{δ : E^δ_n ≤ 1/α}` of Corollary 4.3 are anytime valid.
-/
module

public import ExperimentLib.Probability.Martingale.Ville

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ExperimentLib
namespace LindonHamTingley

open Probability.Martingale


variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- `E` is a likelihood-ratio process of `Q` against `P` on the filtration `𝒢`: each `E n` is a
nonnegative, integrable, `𝒢 n`-strongly measurable version of `dQ|𝒢ₙ / dP|𝒢ₙ`. -/
structure IsLRProcess (𝒢 : Filtration ℕ m0) (P Q : Measure Ω) (E : ℕ → Ω → ℝ) : Prop where
  adapted : StronglyAdapted 𝒢 E
  nonneg : ∀ n ω, 0 ≤ E n ω
  integrable : ∀ n, Integrable (E n) P
  setIntegral_eq : ∀ n s, MeasurableSet[𝒢 n] s → ∫ ω in s, E n ω ∂P = Q.real s

namespace IsLRProcess

variable {𝒢 : Filtration ℕ m0} {P Q : Measure Ω} {E : ℕ → Ω → ℝ}

/-- A likelihood-ratio process is a martingale. -/
theorem martingale [IsFiniteMeasure P] (h : IsLRProcess 𝒢 P Q E) : Martingale E 𝒢 P :=
  martingale_of_setIntegral_eq_succ h.adapted h.integrable fun i s hs => by
    rw [h.setIntegral_eq i s hs, h.setIntegral_eq (i + 1) s (𝒢.mono (Nat.le_succ i) s hs)]

/-- A likelihood-ratio process has mean one at every time. -/
theorem integral_eq_one [IsProbabilityMeasure Q] (h : IsLRProcess 𝒢 P Q E) (n : ℕ) :
    P[E n] = 1 := by
  have := h.setIntegral_eq n Set.univ MeasurableSet.univ
  rwa [Measure.restrict_univ, probReal_univ] at this

/-- **Ville's inequality** for a likelihood-ratio process. -/
theorem ville [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (h : IsLRProcess 𝒢 P Q E)
    {α : ℝ} (hα : 0 < α) : P {ω | ∃ n, 1 / α ≤ E n ω} ≤ ENNReal.ofReal α := by
  have hnn : 0 ≤ E := fun n ω => h.nonneg n ω
  have := ville_prob h.martingale.supermartingale hnn (h.integral_eq_one 0).le
    (c := 1 / α) (by positivity)
  rwa [one_div_one_div] at this

/-- A likelihood-ratio process under `P` is one under every `P'` that agrees with `P` on the
filtration. -/
theorem of_agree (h : IsLRProcess 𝒢 P Q E) {P' : Measure Ω}
    (hagree : ∀ n s, MeasurableSet[𝒢 n] s → P' s = P s) : IsLRProcess 𝒢 P' Q E := by
  have htrim : ∀ n, P'.trim (𝒢.le n) = P.trim (𝒢.le n) := fun n =>
    @Measure.ext _ (𝒢 n) _ _ fun s hs => by
      rw [trim_measurableSet_eq _ hs, trim_measurableSet_eq _ hs, hagree n s hs]
  refine ⟨h.adapted, h.nonneg, fun n => ?_, fun n s hs => ?_⟩
  · refine integrable_of_integrable_trim (𝒢.le n) ?_
    rw [htrim n]
    exact (h.integrable n).trim (𝒢.le n) (h.adapted n)
  · rw [setIntegral_trim (𝒢.le n) (h.adapted n) hs, htrim n,
      ← setIntegral_trim (𝒢.le n) (h.adapted n) hs, h.setIntegral_eq n s hs]

/-- The p-value `1/E_n` (Corollary 4.3): if `E > 0`, it ever falls to `α` with probability at
most `α`. -/
theorem pValue_typeI [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (h : IsLRProcess 𝒢 P Q E)
    (hpos : ∀ n ω, 0 < E n ω) {α : ℝ} (hα : 0 < α) :
    P {ω | ∃ n, 1 / E n ω ≤ α} ≤ ENNReal.ofReal α := by
  refine le_trans (measure_mono ?_) (h.ville hα)
  rintro ω ⟨n, hn⟩
  refine ⟨n, ?_⟩
  rw [div_le_iff₀ (hpos n ω)] at hn
  rw [div_le_iff₀ hα]
  linarith [mul_comm (E n ω) α]

end IsLRProcess

/-- **Lemma 3.1, abstract form.** Let `P₀` be the common law, on the filtration `𝒢` of the invariant
statistics, of every null distribution `P ρ` (`hinv`), and let `E` be the likelihood ratio of an
alternative `Q` against `P₀` on `𝒢`. Then under every null distribution `E` is a martingale with
mean one, a test martingale, and it crosses `1/α` with probability at most `α`. -/
theorem martingale_lr_of_invariant {ι : Type*} (P : ι → Measure Ω) [∀ ρ, IsProbabilityMeasure (P ρ)]
    (P₀ Q : Measure Ω) [IsProbabilityMeasure Q] {𝒢 : Filtration ℕ m0} {E : ℕ → Ω → ℝ}
    (hE : IsLRProcess 𝒢 P₀ Q E) (hinv : ∀ ρ n s, MeasurableSet[𝒢 n] s → P ρ s = P₀ s)
    (ρ : ι) :
    Martingale E 𝒢 (P ρ) ∧ (∀ n, (P ρ)[E n] = 1) ∧ (∀ n ω, 0 ≤ E n ω) ∧
      ∀ α, 0 < α → P ρ {ω | ∃ n, 1 / α ≤ E n ω} ≤ ENNReal.ofReal α := by
  have h := hE.of_agree (hinv ρ)
  exact ⟨h.martingale, h.integral_eq_one, h.nonneg, fun α hα => h.ville hα⟩

/-- The hypotheses of `martingale_lr_of_invariant` are satisfiable: the constant process `1` is the
likelihood ratio of any probability measure against itself. -/
theorem isLRProcess_one (𝒢 : Filtration ℕ m0) (P : Measure Ω) [IsProbabilityMeasure P] :
    IsLRProcess 𝒢 P P (fun _ _ => 1) where
  adapted := fun _ => stronglyMeasurable_const
  nonneg := fun _ _ => zero_le_one
  integrable := fun _ => integrable_const 1
  setIntegral_eq := fun _ s _ => by simp

/-- The confidence sequence of Corollary 4.3: the parameter values whose e-process has not
exceeded `1/α` at time `n`. -/
def confSet {Θ : Type*} (E : Θ → ℕ → Ω → ℝ) (α : ℝ) (n : ℕ) (ω : Ω) : Set Θ :=
  {δ | E δ n ω ≤ 1 / α}

/-- **Coverage of the confidence sequence** (Corollary 4.3): if `E θ` is a likelihood-ratio
process under the null distribution `P` with true value `θ`, the sequence misses `θ` at some
time with probability at most `α`. -/
theorem confSet_coverage {Θ : Type*} (E : Θ → ℕ → Ω → ℝ) {θ : Θ} {𝒢 : Filtration ℕ m0}
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : IsLRProcess 𝒢 P Q (E θ)) {α : ℝ} (hα : 0 < α) :
    P {ω | ∃ n, θ ∉ confSet E α n ω} ≤ ENNReal.ofReal α := by
  refine le_trans (measure_mono ?_) (h.ville hα)
  rintro ω ⟨n, hn⟩
  exact ⟨n, le_of_lt (not_le.1 hn)⟩

end LindonHamTingley
end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.LindonHamTingley

@[deprecated (since := "2026-12-13")] alias lemma_3_1 := martingale_lr_of_invariant

end ExperimentLib.LindonHamTingley
