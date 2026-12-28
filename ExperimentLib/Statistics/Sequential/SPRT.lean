module

public import ExperimentLib.Statistics.Sequential.LikelihoodRatio
public import ExperimentLib.Probability.StoppingRule.Wald

/-!
# Wald's sequential probability ratio test

The sequential probability ratio test (SPRT) of [wald1945] continues while the log-likelihood
ratio `L n` stays in `(a, b)`, with `a = log B < 0 < b = log A`, accepts `H₁` when it first
reaches `[b, ∞)`, and accepts `H₀` when it first reaches `(-∞, a]`.

## Main definitions

* `sprt X L hL a b`: the stopping rule of the SPRT.
* `acceptOne L b`, `acceptZero L a`: the decision events "accept `H₁`" and "accept `H₀`" at
  time `n`.

## Main results

* `sprt_accept_one_le`, `sprt_accept_zero_le`: Wald's (3.12) and (3.13),
  `A · P₀(accept H₁) ≤ P₁(accept H₁)` and `P₁(accept H₀) ≤ B · P₀(accept H₀)`.
* `stoppedEvent_acceptOne_eq_sprtRejectSet`, `stoppedEvent_acceptZero_eq_sprtAcceptSet`,
  `IsLogLRProcess.setIntegral_exp_eq`: the bridge to PaperLib's SPRT. The decision events are
  PaperLib's `sprtRejectSet` and `sprtAcceptSet` for the likelihood ratio `e^L` and thresholds
  `e^a < e^b` (PaperLib names them `A < B`, the reverse of Wald's), and a log-likelihood-ratio
  process gives PaperLib's hypothesis `∫_F e^{L n} dP = Q(F)`.
* `sprt_error_bounds'`, `sprt_error_bounds`: `A α' ≤ 1 - β'` and `β' ≤ B (1 - α')` for the actual
  error probabilities `α'`, `β'` (Wald's (3.16)–(3.21)), from PaperLib's
  `wald_sprt_reject_bounds` and `wald_sprt_accept_bounds`; termination is not needed.
* `errors_le_of_wald_thresholds`: with `A = (1-β)/α` and `B = β/(1-α)`,
  `α' ≤ α/(1-β)`, `β' ≤ β/(1-α)` and `α' + β' ≤ α + β` (the algebra of Wald's (3.26)–(3.30));
  `sprt_errors_le_of_wald_thresholds` proves (3.26)–(3.30) for the SPRT's error probabilities.
* `integral_stoppedWalk_le`, `le_integral_stoppedWalk`: Wald's lower bound on the expected
  sample size of any sequential test (the Theorem of [wald1945] §4.7, (4.80) and (4.81)).
* `oc_identity`, `oc_bounds_of_identity`: the fundamental identity split over the two
  decisions, and the algebra turning it into Wald's OC bounds (3.33), (3.40)–(3.44).
* `asn_identity`: `E N · E z = E[Z_N; accept H₀] + E[Z_N; accept H₁]` with
  `E[Z_N; accept H₀] ≤ a · P(accept H₀)` and `E[Z_N; accept H₁] ≥ b · P(accept H₁)`
  (the exact part of Wald's (4.6)–(4.14)).

## References

* [wald1945]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

open ExperimentLib.Probability
open ExperimentLib.Probability.StoppingRule

namespace ExperimentLib
namespace Statistics
namespace Sequential

variable {Ω α : Type*} {mΩ : MeasurableSpace Ω} [mα : MeasurableSpace α]
variable {X : ℕ → Ω → α} {P Q : Measure Ω}

/-- Wald's sequential probability ratio test: continue while `L n ∈ (a, b)`. Wald's thresholds
`B < 1 < A` give `a = log B < 0 < b = log A`. The definition allows any `a`, `b`: if `L 0 ∉ (a, b)`
the test stops before the first observation. The error bounds need only `a < b`; the ASN
bracket (`walk_stopIndex_lt_add`, `sub_lt_walk_stopIndex`, `asn_bounds`) needs `a < 0 < b`. -/
abbrev sprt (X : ℕ → Ω → α) (L : ℕ → Ω → ℝ)
    (hL : ∀ k n, k ≤ n → Measurable[pastSigma X n] (L k)) (a b : ℝ) : StoppingRule X :=
  levelExitRule X L hL a b

/-- Accept `H₁` at time `n`: `L n ≥ b`. -/
def acceptOne (L : ℕ → Ω → ℝ) (b : ℝ) : ℕ → Set Ω := fun n => {ω | b ≤ L n ω}

/-- Accept `H₀` at time `n`: `L n ≤ a`. -/
def acceptZero (L : ℕ → Ω → ℝ) (a : ℝ) : ℕ → Set Ω := fun n => {ω | L n ω ≤ a}

variable {L : ℕ → Ω → ℝ} {hL : ∀ k n, k ≤ n → Measurable[pastSigma X n] (L k)} {a b : ℝ}

theorem measurableSet_acceptOne (hL : ∀ k n, k ≤ n → Measurable[pastSigma X n] (L k)) (n : ℕ) :
    MeasurableSet[pastSigma X n] (acceptOne L b n) :=
  hL n n le_rfl measurableSet_Ici

theorem measurableSet_acceptZero (hL : ∀ k n, k ≤ n → Measurable[pastSigma X n] (L k)) (n : ℕ) :
    MeasurableSet[pastSigma X n] (acceptZero L a n) :=
  hL n n le_rfl measurableSet_Iic

/-- When `a < b`, rejecting "accept `H₁`" at the stopping time is accepting `H₀`. -/
theorem stoppedEvent_acceptZero (hab : a < b) :
    stoppedEvent (sprt X L hL a b) (acceptZero L a) =
      stoppedEvent (sprt X L hL a b) (fun n => (acceptOne L b n)ᶜ) := by
  ext ω
  simp only [stoppedEvent, acceptZero, acceptOne, Set.mem_ofPred_eq, Set.mem_compl_iff,
    not_le]
  constructor
  · rintro ⟨h, h'⟩; exact ⟨h, h'.trans_lt hab⟩
  · rintro ⟨h, h'⟩
    refine ⟨h, ?_⟩
    have hn := levelExitRule_stopIndex_not_mem h
    simp only [Set.mem_Ioo, not_and_or, not_lt] at hn
    rcases hn with hn | hn
    · exact hn
    · exact absurd hn (not_le.2 h')

/-- **Wald's (3.12)**: `A · P₀(accept H₁) ≤ P₁(accept H₁)`, with `A = e^b`. -/
theorem sprt_accept_one_le (h : IsLogLRProcess P Q X L) (hX : ∀ n, Measurable (X n)) :
    ENNReal.ofReal (Real.exp b) * P (stoppedEvent (sprt X L hL a b) (acceptOne L b)) ≤
      Q (stoppedEvent (sprt X L hL a b) (acceptOne L b)) :=
  h.ofReal_exp_mul_le_measure _ hX (measurableSet_acceptOne hL) fun _ hω => hω.2

/-- **Wald's (3.13)**: `P₁(accept H₀) ≤ B · P₀(accept H₀)`, with `B = e^a`. -/
theorem sprt_accept_zero_le (h : IsLogLRProcess P Q X L) (hX : ∀ n, Measurable (X n)) :
    Q (stoppedEvent (sprt X L hL a b) (acceptZero L a)) ≤
      ENNReal.ofReal (Real.exp a) * P (stoppedEvent (sprt X L hL a b) (acceptZero L a)) :=
  h.measure_le_ofReal_exp_mul _ hX (measurableSet_acceptZero hL) fun _ hω => hω.2

/-- With termination, the two decisions have probabilities summing to one. -/
theorem measureReal_acceptZero_add_acceptOne {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : ∀ n, Measurable (X n)) (hab : a < b)
    (hN : μ {ω | (sprt X L hL a b).stopTime ω = ⊤} = 0) :
    μ.real (stoppedEvent (sprt X L hL a b) (acceptZero L a)) +
      μ.real (stoppedEvent (sprt X L hL a b) (acceptOne L b)) = 1 := by
  rw [stoppedEvent_acceptZero hab]
  exact measureReal_stoppedEvent_compl_add _ hX (measurableSet_acceptOne hL) hN

/-! ### The bridge to PaperLib's SPRT -/

/-- The SPRT's stopping time is PaperLib's `sprtStoppingTime` of the likelihood ratio `e^L` with
thresholds `e^a`, `e^b`. -/
theorem sprtStoppingTime_exp_eq :
    sprtStoppingTime (fun n ω => Real.exp (L n ω)) (Real.exp a) (Real.exp b) =
      ((sprt X L hL a b).stopTime : Ω → WithTop ℕ) := by
  funext ω
  rw [← logSprtStoppingTime_eq_sprtStoppingTime]
  exact (levelExitRule_stopTime_eq_logSprtStoppingTime ω).symm

/-- **Bridge**: "accept `H₁`" at the SPRT's stopping time is PaperLib's `sprtRejectSet` for the
likelihood ratio `e^L`. PaperLib's thresholds `A < B` are Wald's `B < A`: here `e^a < e^b`. -/
theorem stoppedEvent_acceptOne_eq_sprtRejectSet :
    stoppedEvent (sprt X L hL a b) (acceptOne L b) =
      sprtRejectSet (fun n ω => Real.exp (L n ω)) (Real.exp a) (Real.exp b) := by
  ext ω
  rw [mem_sprtRejectSet_iff, sprtStoppingTime_exp_eq (X := X) (hL := hL)]
  simp only [stoppedEvent, acceptOne, Set.mem_ofPred_eq]
  refine and_congr_right fun h => ?_
  rw [(sprt X L hL a b).stoppedValue_stopTime _ h, Real.exp_le_exp]

/-- **Bridge**: "accept `H₀`" at the SPRT's stopping time is PaperLib's `sprtAcceptSet`. -/
theorem stoppedEvent_acceptZero_eq_sprtAcceptSet :
    stoppedEvent (sprt X L hL a b) (acceptZero L a) =
      sprtAcceptSet (fun n ω => Real.exp (L n ω)) (Real.exp a) (Real.exp b) := by
  ext ω
  rw [mem_sprtAcceptSet_iff, sprtStoppingTime_exp_eq (X := X) (hL := hL)]
  simp only [stoppedEvent, acceptZero, Set.mem_ofPred_eq]
  refine and_congr_right fun h => ?_
  rw [(sprt X L hL a b).stoppedValue_stopTime _ h, Real.exp_le_exp]

/-- An adapted log-likelihood-ratio process gives an adapted likelihood ratio `e^L` for the
prefix filtration. -/
theorem stronglyAdapted_exp (hX : ∀ n, Measurable (X n))
    (hL : ∀ n, Measurable[pastSigma X n] (L n)) :
    StronglyAdapted (prefixFiltration X hX) fun n ω => Real.exp (L n ω) :=
  fun n => (Real.measurable_exp.comp (hL n)).stronglyMeasurable

/-- **Bridge**: a log-likelihood-ratio process satisfies PaperLib's likelihood-ratio hypothesis
`∫_F e^{L n} dP = Q(F)` for `F` decided by the first `n` observations. -/
theorem IsLogLRProcess.setIntegral_exp_eq [IsFiniteMeasure Q] (h : IsLogLRProcess P Q X L)
    (hX : ∀ n, Measurable (X n)) (hL : ∀ n, Measurable[pastSigma X n] (L n)) (n : ℕ)
    (F : Set Ω) (hF : MeasurableSet[prefixFiltration X hX n] F) :
    ∫ ω in F, Real.exp (L n ω) ∂P = Q.real F := by
  have hm : Measurable (L n) := (hL n).mono (pastSigma_le hX n) le_rfl
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun ω => (Real.exp_pos _).le)
    (Real.measurable_exp.comp hm).aestronglyMeasurable, measureReal_def, h n F hF]

/-- **Wald's error bounds** (3.16)–(3.21), without termination: the error probabilities
`α' = P₀(accept H₁)` and `β' = P₁(accept H₀)` of the SPRT satisfy `A α' ≤ 1 - β'` and
`β' ≤ B (1 - α')`. From PaperLib's `wald_sprt_reject_bounds` and `wald_sprt_accept_bounds`. -/
theorem sprt_error_bounds' [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : IsLogLRProcess P Q X L) (hX : ∀ n, Measurable (X n)) (hab : a < b) :
    Real.exp b * P.real (stoppedEvent (sprt X L hL a b) (acceptOne L b)) ≤
        1 - Q.real (stoppedEvent (sprt X L hL a b) (acceptZero L a)) ∧
      Q.real (stoppedEvent (sprt X L hL a b) (acceptZero L a)) ≤
        Real.exp a * (1 - P.real (stoppedEvent (sprt X L hL a b) (acceptOne L b))) := by
  have hLn : ∀ n, Measurable[pastSigma X n] (L n) := fun n => hL n n le_rfl
  have hA := stronglyAdapted_exp hX hLn
  have hnn : ∀ n, 0 ≤ᵐ[P] fun ω => Real.exp (L n ω) :=
    fun n => Filter.Eventually.of_forall fun ω => (Real.exp_pos _).le
  have hLR := h.setIntegral_exp_eq hX hLn
  have hexp := Real.exp_lt_exp.2 hab
  obtain ⟨h1, -⟩ := wald_sprt_reject_bounds hA hnn hLR hexp (Real.exp_pos b)
  obtain ⟨h0, -⟩ := wald_sprt_accept_bounds hA hnn hLR (Real.exp_pos a).le hexp
  rw [← stoppedEvent_acceptOne_eq_sprtRejectSet (hL := hL),
    ← stoppedEvent_acceptZero_eq_sprtAcceptSet (hL := hL)] at h1 h0
  rw [le_div_iff₀ (Real.exp_pos b)] at h1
  exact ⟨by linarith, h0⟩

/-- **Wald's error bounds** (3.16)–(3.21) as Wald states them: if the SPRT terminates under both
hypotheses, its error probabilities `α' = P₀(accept H₁)` and `β' = P₁(accept H₀)` satisfy
`A α' ≤ 1 - β'` and `β' ≤ B (1 - α')`. The termination hypotheses are not needed
(`sprt_error_bounds'`). -/
theorem sprt_error_bounds [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : IsLogLRProcess P Q X L) (hX : ∀ n, Measurable (X n)) (hab : a < b)
    (_hNP : P {ω | (sprt X L hL a b).stopTime ω = ⊤} = 0)
    (_hNQ : Q {ω | (sprt X L hL a b).stopTime ω = ⊤} = 0) :
    Real.exp b * P.real (stoppedEvent (sprt X L hL a b) (acceptOne L b)) ≤
        1 - Q.real (stoppedEvent (sprt X L hL a b) (acceptZero L a)) ∧
      Q.real (stoppedEvent (sprt X L hL a b) (acceptZero L a)) ≤
        Real.exp a * (1 - P.real (stoppedEvent (sprt X L hL a b) (acceptOne L b))) :=
  sprt_error_bounds' h hX hab

/-- **Wald's choice of thresholds** (3.26)–(3.30): if the actual errors satisfy
`α' (1-β)/α ≤ 1 - β'` and `β' ≤ β/(1-α) (1 - α')` (the SPRT bounds with `A = (1-β)/α` and
`B = β/(1-α)`), then `α' ≤ α/(1-β)`, `β' ≤ β/(1-α)` and `α' + β' ≤ α + β`. -/
theorem errors_le_of_wald_thresholds {α₀ β₀ α' β' : ℝ} (hα : 0 < α₀) (hβ : 0 < β₀)
    (hαβ : α₀ + β₀ < 1) (hα' : 0 ≤ α') (hβ' : 0 ≤ β')
    (h1 : (1 - β₀) / α₀ * α' ≤ 1 - β') (h0 : β' ≤ β₀ / (1 - α₀) * (1 - α')) :
    α' ≤ α₀ / (1 - β₀) ∧ β' ≤ β₀ / (1 - α₀) ∧ α' + β' ≤ α₀ + β₀ := by
  have h1α : 0 < 1 - α₀ := by linarith
  have h1β : 0 < 1 - β₀ := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hα] at h1
  rw [div_mul_eq_mul_div, le_div_iff₀ h1α] at h0
  refine ⟨?_, ?_, ?_⟩
  · rw [le_div_iff₀ h1β]; nlinarith
  · rw [le_div_iff₀ h1α]; nlinarith
  · nlinarith

/-- The thresholds `A = (1-β)/α > 1 > B = β/(1-α)` when `α + β < 1`, so
`log B < 0 < log A`. -/
theorem wald_thresholds_log {α₀ β₀ : ℝ} (hα : 0 < α₀) (hβ : 0 < β₀) (hαβ : α₀ + β₀ < 1) :
    Real.log (β₀ / (1 - α₀)) < 0 ∧ 0 < Real.log ((1 - β₀) / α₀) := by
  constructor
  · exact Real.log_neg (div_pos hβ (by linarith)) ((div_lt_one (by linarith)).2 (by linarith))
  · exact Real.log_pos ((one_lt_div hα).2 (by linarith))

/-- **Wald's choice of thresholds, for the SPRT** (3.26)–(3.30): the SPRT with
`A = (1-β)/α`, `B = β/(1-α)` has error probabilities `α' = P₀(accept H₁)` and
`β' = P₁(accept H₀)` with `α'/(1-β') ≤ α/(1-β)`, `β'/(1-α') ≤ β/(1-α)`, `α' ≤ α/(1-β)`,
`β' ≤ β/(1-α)` and `α' + β' ≤ α + β`. -/
theorem sprt_errors_le_of_wald_thresholds [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : IsLogLRProcess P Q X L) (hX : ∀ n, Measurable (X n)) {α₀ β₀ : ℝ} (hα : 0 < α₀)
    (hβ : 0 < β₀) (hαβ : α₀ + β₀ < 1) :
    let τ := sprt X L hL (Real.log (β₀ / (1 - α₀))) (Real.log ((1 - β₀) / α₀))
    let α' := P.real (stoppedEvent τ (acceptOne L (Real.log ((1 - β₀) / α₀))))
    let β' := Q.real (stoppedEvent τ (acceptZero L (Real.log (β₀ / (1 - α₀)))))
    α' / (1 - β') ≤ α₀ / (1 - β₀) ∧ β' / (1 - α') ≤ β₀ / (1 - α₀) ∧
      α' ≤ α₀ / (1 - β₀) ∧ β' ≤ β₀ / (1 - α₀) ∧ α' + β' ≤ α₀ + β₀ := by
  intro τ α' β'
  have h1α : 0 < 1 - α₀ := by linarith
  have h1β : 0 < 1 - β₀ := by linarith
  obtain ⟨ha, hb⟩ := wald_thresholds_log hα hβ hαβ
  obtain ⟨h1, h0⟩ := sprt_error_bounds' (hL := hL) h hX (ha.trans hb)
  rw [Real.exp_log (div_pos h1β hα)] at h1
  rw [Real.exp_log (div_pos hβ h1α)] at h0
  change (1 - β₀) / α₀ * α' ≤ 1 - β' at h1
  change β' ≤ β₀ / (1 - α₀) * (1 - α') at h0
  have hα' : 0 ≤ α' := measureReal_nonneg
  have hβ' : 0 ≤ β' := measureReal_nonneg
  have hα1 : α' ≤ 1 := measureReal_le_one
  have hβ1 : β' ≤ 1 := measureReal_le_one
  refine ⟨?_, ?_, errors_le_of_wald_thresholds hα hβ hαβ hα' hβ' h1 h0⟩
  · refine div_le_of_le_mul₀ (by linarith) (div_pos hα h1β).le ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hα] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ h1β]
    linarith
  · exact div_le_of_le_mul₀ (by linarith) (div_pos hβ h1α).le h0

/-! ### Wald's lower bound on the expected sample size -/

section LowerBound

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- **Wald's lower bound** ((4.80), [wald1945] §4.7): for i.i.d. observations and *any*
sequential test with `E₀ N < ∞`, accepting `H₁` on `R` at the stopping time, with
`α = P₀(accept H₁)` and `β = P₁(accept H₀)`,
`E₀ N · E₀ z ≤ (1-α) log(β/(1-α)) + α log((1-β)/α)`. -/
theorem integral_stoppedWalk_le (hX : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) {z : α → ℝ} (hz : Measurable z)
    (hzi : Integrable (fun ω => z (X 0 ω)) P) (h : IsLogLRProcess P Q X (walk X z))
    (τ : StoppingRule X) {R : ℕ → Set Ω} (hR : ∀ n, MeasurableSet[pastSigma X n] (R n))
    (hN : ∫⁻ ω, (τ.stopTime ω : ℝ≥0∞) ∂P ≠ ⊤) :
    (∫⁻ ω, (τ.stopTime ω : ℝ≥0∞) ∂P).toReal * ∫ ω, z (X 0 ω) ∂P ≤
      (1 - P.real (stoppedEvent τ R)) *
          Real.log (Q.real (stoppedEvent τ fun n => (R n)ᶜ) / (1 - P.real (stoppedEvent τ R))) +
        P.real (stoppedEvent τ R) *
          Real.log ((1 - Q.real (stoppedEvent τ fun n => (R n)ᶜ)) / P.real (stoppedEvent τ R)) := by
  set A0 := stoppedEvent τ fun n => (R n)ᶜ
  set A1 := stoppedEvent τ R
  have hRc : ∀ n, MeasurableSet[pastSigma X n] ((R n)ᶜ) := fun n => (hR n).compl
  have hA0 := measurableSet_stoppedEvent τ hX hRc
  have hA1 := measurableSet_stoppedEvent τ hX hR
  have hNP := τ.measure_stopTime_eq_top_of_lintegral_ne_top hX P hN
  have hWm : ∀ n, Measurable (walk X z n) := measurable_walk hX hz
  -- Wald's identity and the information bound
  rw [← τ.integral_stoppedSum hX hind hid hz hzi hN]
  have hint := τ.integrable_stoppedSum hX hind hid hz hzi hN
  have hb := h.integral_stopped_le τ hX hWm hR hNP hint
  refine hb.trans (add_le_add (le_of_eq ?_) ?_)
  · -- `P(A0) = 1 - α`
    have hsum : P.real A0 + P.real A1 = 1 := measureReal_stoppedEvent_compl_add τ hX hR hNP
    rw [show P.real A0 = 1 - P.real A1 by linarith]
  · -- `Q(A1) ≤ 1 - β`, and `Q(A1) > 0` when `P(A1) > 0`
    refine mul_log_div_le_mul_log_div measureReal_nonneg (fun hpos => ?_) ?_
    · refine ENNReal.toReal_pos (h.measure_stoppedEvent_ne_zero τ hX hWm hR fun h0 => ?_)
        (measure_ne_top _ _)
      rw [measureReal_def, h0] at hpos; simp at hpos
    · have : Q.real A0 + Q.real A1 ≤ 1 := by
        rw [← measureReal_union (disjoint_stoppedEvent_compl τ) hA1]
        exact measureReal_le_one
      linarith

/-- **Wald's lower bound** (4.80), solved for `E₀ N` when `E₀ z < 0`. -/
theorem div_le_expected_stopTime (hX : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) {z : α → ℝ} (hz : Measurable z)
    (hzi : Integrable (fun ω => z (X 0 ω)) P) (hneg : ∫ ω, z (X 0 ω) ∂P < 0)
    (h : IsLogLRProcess P Q X (walk X z))
    (τ : StoppingRule X) {R : ℕ → Set Ω} (hR : ∀ n, MeasurableSet[pastSigma X n] (R n))
    (hN : ∫⁻ ω, (τ.stopTime ω : ℝ≥0∞) ∂P ≠ ⊤) :
    ((1 - P.real (stoppedEvent τ R)) *
          Real.log (Q.real (stoppedEvent τ fun n => (R n)ᶜ) / (1 - P.real (stoppedEvent τ R))) +
        P.real (stoppedEvent τ R) *
          Real.log ((1 - Q.real (stoppedEvent τ fun n => (R n)ᶜ)) / P.real (stoppedEvent τ R))) /
        ∫ ω, z (X 0 ω) ∂P ≤ (∫⁻ ω, (τ.stopTime ω : ℝ≥0∞) ∂P).toReal :=
  (div_le_iff_of_neg hneg).2 (integral_stoppedWalk_le hX hind hid hz hzi h τ hR hN)

/-- **Wald's lower bound under `H₁`** (4.81): with `α = P₀(accept H₁)`, `β = P₁(accept H₀)`
and `E₁ N < ∞`, `β log(β/(1-α)) + (1-β) log((1-β)/α) ≤ E₁ N · E₁ z`. The hypothesis `h'` says
that `P₀` has density `e^{-Z_n}` with respect to `P₁` on the past. -/
theorem le_integral_stoppedWalk (hX : ∀ n, Measurable (X n)) (hind : iIndepFun X Q)
    (hid : ∀ n, IdentDistrib (X n) (X 0) Q Q) {z : α → ℝ} (hz : Measurable z)
    (hzi : Integrable (fun ω => z (X 0 ω)) Q)
    (h' : IsLogLRProcess Q P X (walk X fun x => -z x))
    (τ : StoppingRule X) {R : ℕ → Set Ω} (hR : ∀ n, MeasurableSet[pastSigma X n] (R n))
    (hN : ∫⁻ ω, (τ.stopTime ω : ℝ≥0∞) ∂Q ≠ ⊤) :
    Q.real (stoppedEvent τ fun n => (R n)ᶜ) *
          Real.log (Q.real (stoppedEvent τ fun n => (R n)ᶜ) / (1 - P.real (stoppedEvent τ R))) +
        (1 - Q.real (stoppedEvent τ fun n => (R n)ᶜ)) *
          Real.log ((1 - Q.real (stoppedEvent τ fun n => (R n)ᶜ)) / P.real (stoppedEvent τ R))
      ≤ (∫⁻ ω, (τ.stopTime ω : ℝ≥0∞) ∂Q).toReal * ∫ ω, z (X 0 ω) ∂Q := by
  have hb := integral_stoppedWalk_le (P := Q) (Q := P) hX hind hid hz.neg hzi.neg h' τ
    (R := fun n => (R n)ᶜ) (fun n => (hR n).compl) hN
  simp only [compl_compl, Pi.neg_apply, integral_neg, mul_neg] at hb
  have hinv : ∀ x y : ℝ, Real.log (x / y) = -Real.log (y / x) := fun x y => by
    rw [← Real.log_inv, inv_div]
  rw [hinv (P.real _), hinv (1 - P.real _)] at hb
  linarith

end LowerBound

/-! ### The operating characteristic and the expected sample size -/

section OC

variable [IsProbabilityMeasure P] {z : α → ℝ} {hz : Measurable z}

/-- **The fundamental identity split over the two decisions** ((3.33), (3.40), (3.41)): if
`E e^{h z} = 1` and the SPRT on the walk terminates, then
`E[e^{h Z_N}; accept H₀] + E[e^{h Z_N}; accept H₁] = 1`; for `h > 0` the first term is at
most `B^h P(accept H₀)` and the second at least `A^h P(accept H₁)`. -/
theorem oc_identity (hX : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) {t : ℝ}
    (hφ : ∫⁻ ω, ENNReal.ofReal (Real.exp (t * z (X 0 ω))) ∂P = 1) (hab : a < b)
    (hterm : P {ω | (exitRule X hz a b).stopTime ω = ⊤} = 0) :
    let τ := exitRule X hz a b
    let F : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (t * walk X z (τ.stopIndex ω) ω))
    (∫⁻ ω in stoppedEvent τ (acceptZero (walk X z) a), F ω ∂P) +
        ∫⁻ ω in stoppedEvent τ (acceptOne (walk X z) b), F ω ∂P = 1 ∧
      (0 ≤ t → (∫⁻ ω in stoppedEvent τ (acceptZero (walk X z) a), F ω ∂P) ≤
        ENNReal.ofReal (Real.exp (t * a)) * P (stoppedEvent τ (acceptZero (walk X z) a)) ∧
        ENNReal.ofReal (Real.exp (t * b)) * P (stoppedEvent τ (acceptOne (walk X z) b)) ≤
          ∫⁻ ω in stoppedEvent τ (acceptOne (walk X z) b), F ω ∂P) := by
  intro τ F
  have hτ : τ = sprt X (walk X z) (fun _ _ h => measurable_pastSigma_sum X hz h) a b := rfl
  have hR1 : ∀ n, MeasurableSet[pastSigma X n] (acceptOne (walk X z) b n) :=
    measurableSet_acceptOne fun _ _ h => measurable_pastSigma_sum X hz h
  have hA1 := measurableSet_stoppedEvent τ hX hR1
  have hfund := lintegral_exp_walk_stopped (hz := hz) hX hind hid le_rfl
    (by rw [hφ, ENNReal.ofReal_one]) hterm
  simp only [one_pow, div_one] at hfund
  have hA0eq : stoppedEvent τ (acceptZero (walk X z) a) =
      stoppedEvent τ (fun n => (acceptOne (walk X z) b n)ᶜ) := by
    rw [hτ]; exact stoppedEvent_acceptZero hab
  refine ⟨?_, fun ht => ⟨?_, ?_⟩⟩
  · rw [hA0eq, ← lintegral_union hA1 (disjoint_stoppedEvent_compl τ), stoppedEvent_union_compl,
      ← hfund]
    rw [Measure.restrict_eq_self_of_ae_mem]
    rw [ae_iff]
    simpa using hterm
  · rw [← setLIntegral_const]
    refine setLIntegral_mono' (measurableSet_stoppedEvent τ hX
      (measurableSet_acceptZero (a := a) (fun _ _ h => measurable_pastSigma_sum X hz h)))
      fun ω hω => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    exact mul_le_mul_of_nonneg_left hω.2 ht
  · rw [← setLIntegral_const]
    refine setLIntegral_mono' hA1 fun ω hω => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    exact mul_le_mul_of_nonneg_left hω.2 ht

/-- **Wald's OC bounds, the algebra** ((3.42), (3.44)): if `(1-γ) e₀ + γ e₁ = 1` with
`l₀ ≤ e₀ ≤ u₀ < 1 < l₁ ≤ e₁ ≤ u₁`, then `(1-u₀)/(u₁-u₀) ≤ γ ≤ (1-l₀)/(l₁-l₀)`. With
`γ = P(accept H₁)`, `e₀ = E[e^{hZ_N} | accept H₀] ∈ [ηB^h, B^h]` and
`e₁ = E[e^{hZ_N} | accept H₁] ∈ [A^h, δA^h]` this is Wald's (3.42). -/
theorem oc_bounds_of_identity {γ e₀ e₁ l₀ u₀ l₁ u₁ : ℝ} (hid : (1 - γ) * e₀ + γ * e₁ = 1)
    (hl₀ : l₀ ≤ e₀) (hu₀ : e₀ ≤ u₀) (hu₀1 : u₀ < 1) (hl₁1 : 1 < l₁) (hl₁ : l₁ ≤ e₁)
    (hu₁ : e₁ ≤ u₁) :
    (1 - u₀) / (u₁ - u₀) ≤ γ ∧ γ ≤ (1 - l₀) / (l₁ - l₀) := by
  have hγe : γ * (e₁ - e₀) = 1 - e₀ := by linarith
  have hd : 0 < e₁ - e₀ := by linarith
  have hγ0 : 0 ≤ γ := by
    by_contra h; push Not at h
    nlinarith [mul_neg_of_neg_of_pos h hd]
  have hγ1 : γ ≤ 1 := by
    by_contra h; push Not at h
    nlinarith [mul_lt_mul_of_pos_right h hd]
  constructor
  · rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg hγ0 (sub_nonneg.2 hu₁), mul_nonneg (sub_nonneg.2 hγ1)
      (sub_nonneg.2 hu₀)]
  · rw [le_div_iff₀ (by linarith)]
    nlinarith [mul_nonneg hγ0 (sub_nonneg.2 hl₁), mul_nonneg hγ0 (sub_nonneg.2 hl₀),
      mul_nonneg (sub_nonneg.2 hγ1) (sub_nonneg.2 hl₀)]

end OC

section ASN

variable [IsProbabilityMeasure P] {z : α → ℝ} {hz : Measurable z}

/-- **The exact part of Wald's ASN formula** ((4.6)–(4.14)): for the SPRT on an i.i.d. walk
with `E N < ∞`, `E N · E z = E[Z_N; accept H₀] + E[Z_N; accept H₁]`, with
`E[Z_N; accept H₀] ≤ a · P(accept H₀)` and `b · P(accept H₁) ≤ E[Z_N; accept H₁]`. Wald's
approximation replaces the two inequalities by equalities (neglecting the overshoot). -/
theorem asn_identity (hX : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (hzi : Integrable (fun ω => z (X 0 ω)) P)
    (hab : a < b) (hN : ∫⁻ ω, ((exitRule X hz a b).stopTime ω : ℝ≥0∞) ∂P ≠ ⊤) :
    let τ := exitRule X hz a b
    let A₀ := stoppedEvent τ (acceptZero (walk X z) a)
    let A₁ := stoppedEvent τ (acceptOne (walk X z) b)
    (∫⁻ ω, (τ.stopTime ω : ℝ≥0∞) ∂P).toReal * ∫ ω, z (X 0 ω) ∂P =
        (∫ ω in A₀, walk X z (τ.stopIndex ω) ω ∂P) + ∫ ω in A₁, walk X z (τ.stopIndex ω) ω ∂P ∧
      (∫ ω in A₀, walk X z (τ.stopIndex ω) ω ∂P) ≤ a * P.real A₀ ∧
      b * P.real A₁ ≤ ∫ ω in A₁, walk X z (τ.stopIndex ω) ω ∂P := by
  intro τ A₀ A₁
  have hτ : τ = sprt X (walk X z) (fun _ _ h => measurable_pastSigma_sum X hz h) a b := rfl
  have hR1 : ∀ n, MeasurableSet[pastSigma X n] (acceptOne (walk X z) b n) :=
    measurableSet_acceptOne fun _ _ h => measurable_pastSigma_sum X hz h
  have hR0 : ∀ n, MeasurableSet[pastSigma X n] (acceptZero (walk X z) a n) :=
    measurableSet_acceptZero fun _ _ h => measurable_pastSigma_sum X hz h
  have hA₀ := measurableSet_stoppedEvent τ hX hR0
  have hA₁ := measurableSet_stoppedEvent τ hX hR1
  have hNP := τ.measure_stopTime_eq_top_of_lintegral_ne_top hX P hN
  have hint := τ.integrable_stoppedSum hX hind hid hz hzi hN
  have hA0eq : A₀ = stoppedEvent τ (fun n => (acceptOne (walk X z) b n)ᶜ) := by
    rw [hτ]; exact stoppedEvent_acceptZero hab
  refine ⟨?_, ?_, ?_⟩
  · rw [← τ.integral_stoppedSum hX hind hid hz hzi hN]
    have h_ae : A₀ ∪ A₁ =ᵐ[P] (Set.univ : Set Ω) := by
      rw [hA0eq, stoppedEvent_union_compl, ae_eq_univ]
      simpa [Set.compl_def] using hNP
    rw [← setIntegral_univ, ← setIntegral_congr_set h_ae, setIntegral_union
      (by rw [hA0eq]; exact disjoint_stoppedEvent_compl τ) hA₁ hint.integrableOn
      hint.integrableOn]
    rfl
  · rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on hint.integrableOn (integrable_const _) hA₀ fun ω hω => hω.2
  · rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on (integrable_const _) hint.integrableOn hA₁ fun ω hω => hω.2

/-- With increments at most `M`, the stopped walk overshoots `b` by less than `M`: on
`{N < ∞}`, `Z_N < b + M` (when `a < 0 < b`). -/
theorem walk_stopIndex_lt_add {M : ℝ} (hzM : ∀ x, z x ≤ M) (ha : a < 0) (hb : 0 < b) {ω : Ω}
    (hN : (exitRule X hz a b).stopTime ω ≠ ⊤) :
    walk X z ((exitRule X hz a b).stopIndex ω) ω < b + M := by
  set τ := exitRule X hz a b
  have h0 : ω ∈ τ.cont 0 := by
    intro k hk
    rw [Nat.le_zero.1 hk]
    simp [walk, ha, hb]
  have hpos : 0 < τ.stopIndex ω := (τ.mem_cont_iff_lt_stopIndex hN).1 h0
  obtain ⟨m, hm⟩ : ∃ m, τ.stopIndex ω = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
  rw [hm, walk_succ]
  have := (walk_mem_of_lt_stopIndex hN (k := m)
    (by rw [show (exitRule X hz a b).stopIndex ω = m + 1 from hm]; omega)).2
  linarith [hzM (X m ω)]

/-- With increments at least `-M`, the stopped walk undershoots `a` by less than `M`. -/
theorem sub_lt_walk_stopIndex {M : ℝ} (hzM : ∀ x, -M ≤ z x) (ha : a < 0) (hb : 0 < b) {ω : Ω}
    (hN : (exitRule X hz a b).stopTime ω ≠ ⊤) :
    a - M < walk X z ((exitRule X hz a b).stopIndex ω) ω := by
  set τ := exitRule X hz a b
  have h0 : ω ∈ τ.cont 0 := by
    intro k hk
    rw [Nat.le_zero.1 hk]
    simp [walk, ha, hb]
  have hpos : 0 < τ.stopIndex ω := (τ.mem_cont_iff_lt_stopIndex hN).1 h0
  obtain ⟨m, hm⟩ : ∃ m, τ.stopIndex ω = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
  rw [hm, walk_succ]
  have := (walk_mem_of_lt_stopIndex hN (k := m)
    (by rw [show (exitRule X hz a b).stopIndex ω = m + 1 from hm]; omega)).1
  linarith [hzM (X m ω)]

/-- **Wald's ASN bounds** ((4.11)–(4.14)) for bounded increments `-M₀ ≤ z ≤ M₁`:
`(a - M₀) P(accept H₀) + b P(accept H₁) ≤ E N · E z ≤ a P(accept H₀) + (b + M₁) P(accept H₁)`.
Dividing by `E z` gives (4.13) and (4.14) with `M₁`, `-M₀` in place of `ξ`, `ξ'`. -/
theorem asn_bounds (hX : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (hzi : Integrable (fun ω => z (X 0 ω)) P)
    (ha : a < 0) (hb : 0 < b) {M₀ M₁ : ℝ} (hz0 : ∀ x, -M₀ ≤ z x) (hz1 : ∀ x, z x ≤ M₁)
    (hN : ∫⁻ ω, ((exitRule X hz a b).stopTime ω : ℝ≥0∞) ∂P ≠ ⊤) :
    let τ := exitRule X hz a b
    let A₀ := stoppedEvent τ (acceptZero (walk X z) a)
    let A₁ := stoppedEvent τ (acceptOne (walk X z) b)
    (a - M₀) * P.real A₀ + b * P.real A₁ ≤
        (∫⁻ ω, (τ.stopTime ω : ℝ≥0∞) ∂P).toReal * ∫ ω, z (X 0 ω) ∂P ∧
      (∫⁻ ω, (τ.stopTime ω : ℝ≥0∞) ∂P).toReal * ∫ ω, z (X 0 ω) ∂P ≤
        a * P.real A₀ + (b + M₁) * P.real A₁ := by
  intro τ A₀ A₁
  obtain ⟨hid', h0, h1⟩ := asn_identity (hz := hz) hX hind hid hzi (ha.trans hb) hN
  have hint := τ.integrable_stoppedSum hX hind hid hz hzi hN
  have hR1 : ∀ n, MeasurableSet[pastSigma X n] (acceptOne (walk X z) b n) :=
    measurableSet_acceptOne fun _ _ h => measurable_pastSigma_sum X hz h
  have hR0 : ∀ n, MeasurableSet[pastSigma X n] (acceptZero (walk X z) a n) :=
    measurableSet_acceptZero fun _ _ h => measurable_pastSigma_sum X hz h
  have hA₀ := measurableSet_stoppedEvent τ hX hR0
  have hA₁ := measurableSet_stoppedEvent τ hX hR1
  have h0' : (a - M₀) * P.real A₀ ≤ ∫ ω in A₀, walk X z (τ.stopIndex ω) ω ∂P := by
    rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on (integrable_const _) hint.integrableOn hA₀
      fun ω hω => (sub_lt_walk_stopIndex hz0 ha hb hω.1).le
  have h1' : ∫ ω in A₁, walk X z (τ.stopIndex ω) ω ∂P ≤ (b + M₁) * P.real A₁ := by
    rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on hint.integrableOn (integrable_const _) hA₁
      fun ω hω => (walk_stopIndex_lt_add hz1 ha hb hω.1).le
  rw [hid']
  exact ⟨by linarith, by linarith⟩

end ASN

/-! ### Truncation -/

section Truncation

/-- The SPRT truncated at `n₀` ([wald1945] §4.6) rejects `H₀` if the SPRT accepts `H₁` by time
`n₀`, or if it is still running at `n₀` and `L n₀ > 0`. -/
def truncatedRejectOne (τ : StoppingRule X) (L : ℕ → Ω → ℝ) (b : ℝ) (n₀ : ℕ) : Set Ω :=
  (stoppedEvent τ (acceptOne L b) ∩ (τ.cont n₀)ᶜ) ∪ (τ.cont n₀ ∩ {ω | 0 < L n₀ ω})

/-- The truncated SPRT accepts `H₀` if the SPRT accepts `H₀` by time `n₀`, or if it is still
running at `n₀` and `L n₀ ≤ 0`. -/
def truncatedAcceptZero (τ : StoppingRule X) (L : ℕ → Ω → ℝ) (a : ℝ) (n₀ : ℕ) : Set Ω :=
  (stoppedEvent τ (acceptZero L a) ∩ (τ.cont n₀)ᶜ) ∪ (τ.cont n₀ ∩ {ω | L n₀ ω ≤ 0})

/-- **Wald's (4.64)**, as a set inclusion: the truncated test rejects `H₀` only if the SPRT
accepts `H₁` or `0 < L n₀ < b`. Hence `α(n₀) ≤ α + P₀(0 < Z_{n₀} < log A)`. -/
theorem truncatedRejectOne_subset (n₀ : ℕ) :
    truncatedRejectOne (sprt X L hL a b) L b n₀ ⊆
      stoppedEvent (sprt X L hL a b) (acceptOne L b) ∪ {ω | 0 < L n₀ ω ∧ L n₀ ω < b} := by
  rintro ω (⟨h1, _⟩ | ⟨hc, hpos⟩)
  · exact Or.inl h1
  · exact Or.inr ⟨hpos, (levelExitRule_mem_of_mem_cont hc).2⟩

/-- **Wald's (4.66)**, as a set inclusion: the truncated test accepts `H₀` only if the SPRT
accepts `H₀` or `a < L n₀ ≤ 0`. Hence `β(n₀) ≤ β + P₁(log B < Z_{n₀} ≤ 0)`. -/
theorem truncatedAcceptZero_subset (n₀ : ℕ) :
    truncatedAcceptZero (sprt X L hL a b) L a n₀ ⊆
      stoppedEvent (sprt X L hL a b) (acceptZero L a) ∪ {ω | a < L n₀ ω ∧ L n₀ ω ≤ 0} := by
  rintro ω (⟨h0, _⟩ | ⟨hc, hneg⟩)
  · exact Or.inl h0
  · exact Or.inr ⟨(levelExitRule_mem_of_mem_cont hc).1, hneg⟩

/-- **Wald's (4.63)**, as a set inclusion: outside `{N = ∞}`, the truncated test rejects `H₀`
only if the SPRT accepts `H₁`, or the SPRT is running at `n₀` with `0 < L n₀ < b` and later
accepts `H₀`. -/
theorem truncatedRejectOne_subset_of_terminates (hab : a < b) (n₀ : ℕ) :
    truncatedRejectOne (sprt X L hL a b) L b n₀ ⊆
      stoppedEvent (sprt X L hL a b) (acceptOne L b) ∪
        {ω | (sprt X L hL a b).stopTime ω = ⊤} ∪
        ((sprt X L hL a b).cont n₀ ∩ {ω | 0 < L n₀ ω ∧ L n₀ ω < b} ∩
          stoppedEvent (sprt X L hL a b) (acceptZero L a)) := by
  intro ω hω
  by_cases hN : (sprt X L hL a b).stopTime ω = ⊤
  · exact Or.inl (Or.inr hN)
  by_cases h1 : ω ∈ stoppedEvent (sprt X L hL a b) (acceptOne L b)
  · exact Or.inl (Or.inl h1)
  rcases hω with ⟨h1', _⟩ | ⟨hc, hpos⟩
  · exact absurd h1' h1
  refine Or.inr ⟨⟨hc, hpos, (levelExitRule_mem_of_mem_cont hc).2⟩, ?_⟩
  rw [stoppedEvent_acceptZero hab]
  exact ⟨hN, fun h => h1 ⟨hN, h⟩⟩

/-- **Wald's (4.65)**, the mirror of (4.63) for `β(n₀)`. -/
theorem truncatedAcceptZero_subset_of_terminates (hab : a < b) (n₀ : ℕ) :
    truncatedAcceptZero (sprt X L hL a b) L a n₀ ⊆
      stoppedEvent (sprt X L hL a b) (acceptZero L a) ∪
        {ω | (sprt X L hL a b).stopTime ω = ⊤} ∪
        ((sprt X L hL a b).cont n₀ ∩ {ω | a < L n₀ ω ∧ L n₀ ω ≤ 0} ∩
          stoppedEvent (sprt X L hL a b) (acceptOne L b)) := by
  intro ω hω
  by_cases hN : (sprt X L hL a b).stopTime ω = ⊤
  · exact Or.inl (Or.inr hN)
  by_cases h0 : ω ∈ stoppedEvent (sprt X L hL a b) (acceptZero L a)
  · exact Or.inl (Or.inl h0)
  rcases hω with ⟨h0', _⟩ | ⟨hc, hneg⟩
  · exact absurd h0' h0
  refine Or.inr ⟨⟨hc, (levelExitRule_mem_of_mem_cont hc).1, hneg⟩, hN, ?_⟩
  rw [stoppedEvent_acceptZero hab] at h0
  by_contra h
  exact h0 ⟨hN, h⟩

/-- **Wald's (4.64)**: `α(n₀) ≤ α + P₀(0 < Z_{n₀} < log A)`. -/
theorem measure_truncatedRejectOne_le (μ : Measure Ω) (n₀ : ℕ) :
    μ (truncatedRejectOne (sprt X L hL a b) L b n₀) ≤
      μ (stoppedEvent (sprt X L hL a b) (acceptOne L b)) + μ {ω | 0 < L n₀ ω ∧ L n₀ ω < b} :=
  (measure_mono (truncatedRejectOne_subset n₀)).trans (measure_union_le _ _)

/-- **Wald's (4.66)**: `β(n₀) ≤ β + P₁(log B < Z_{n₀} ≤ 0)`. -/
theorem measure_truncatedAcceptZero_le (μ : Measure Ω) (n₀ : ℕ) :
    μ (truncatedAcceptZero (sprt X L hL a b) L a n₀) ≤
      μ (stoppedEvent (sprt X L hL a b) (acceptZero L a)) + μ {ω | a < L n₀ ω ∧ L n₀ ω ≤ 0} :=
  (measure_mono (truncatedAcceptZero_subset n₀)).trans (measure_union_le _ _)

/-- **Wald's (4.63)**: if the SPRT terminates `μ`-almost surely, `α(n₀) ≤ α + ρ₀(n₀)`, where
`ρ₀(n₀)` is the probability that the SPRT is running at `n₀` with `0 < L n₀ < b` and later accepts
`H₀`. -/
theorem measure_truncatedRejectOne_le_of_terminates (μ : Measure Ω) (hab : a < b)
    (hN : μ {ω | (sprt X L hL a b).stopTime ω = ⊤} = 0) (n₀ : ℕ) :
    μ (truncatedRejectOne (sprt X L hL a b) L b n₀) ≤
      μ (stoppedEvent (sprt X L hL a b) (acceptOne L b)) +
        μ ((sprt X L hL a b).cont n₀ ∩ {ω | 0 < L n₀ ω ∧ L n₀ ω < b} ∩
          stoppedEvent (sprt X L hL a b) (acceptZero L a)) := by
  refine (measure_mono (truncatedRejectOne_subset_of_terminates hab n₀)).trans
    ((measure_union_le _ _).trans (add_le_add_left ?_ _))
  exact (measure_union_le _ _).trans (by rw [hN, add_zero])

/-- **Wald's (4.65)**, the mirror of (4.63): `β(n₀) ≤ β + ρ₁(n₀)`, where `ρ₁(n₀)` is the
probability that the SPRT is running at `n₀` with `a < L n₀ ≤ 0` and later accepts `H₁`. -/
theorem measure_truncatedAcceptZero_le_of_terminates (μ : Measure Ω) (hab : a < b)
    (hN : μ {ω | (sprt X L hL a b).stopTime ω = ⊤} = 0) (n₀ : ℕ) :
    μ (truncatedAcceptZero (sprt X L hL a b) L a n₀) ≤
      μ (stoppedEvent (sprt X L hL a b) (acceptZero L a)) +
        μ ((sprt X L hL a b).cont n₀ ∩ {ω | a < L n₀ ω ∧ L n₀ ω ≤ 0} ∩
          stoppedEvent (sprt X L hL a b) (acceptOne L b)) := by
  refine (measure_mono (truncatedAcceptZero_subset_of_terminates hab n₀)).trans
    ((measure_union_le _ _).trans (add_le_add_left ?_ _))
  exact (measure_union_le _ _).trans (by rw [hN, add_zero])

end Truncation

/-! ### Monotonicity in the thresholds and a lower bound on termination -/

/-- Widening the continuation interval can only delay stopping: if `a' ≤ a` and `b ≤ b'`,
the exit time from `(a, b)` is at most the exit time from `(a', b')`. (This is the remark in
[wald1945] §4.3 that `A = (1-β)/α`, `B = β/(1-α)` only increase `E n` compared with the exact
thresholds.) -/
theorem exitRule_stopTime_mono {z : α → ℝ} (hz : Measurable z) {a b a' b' : ℝ} (ha : a' ≤ a)
    (hb : b ≤ b') (ω : Ω) :
    (exitRule X hz a b).stopTime ω ≤ (exitRule X hz a' b').stopTime ω := by
  set τ' := exitRule X hz a' b'
  by_cases h : τ'.stopTime ω = ⊤
  · rw [h]; exact le_top
  rw [τ'.stopTime_eq_stopIndex h, stopTime_le_iff]
  intro hc
  exact τ'.not_mem_cont_stopIndex h fun k hk =>
    ⟨ha.trans_lt (hc k hk).1, (hc k hk).2.trans_le hb⟩

/-- **Wald's (4.55)**: `P(Z_{n₀} ∉ (a, b)) ≤ P(N ≤ n₀)`. -/
theorem measure_walk_not_mem_le (μ : Measure Ω) {z : α → ℝ} (hz : Measurable z) {a b : ℝ}
    (n₀ : ℕ) :
    μ {ω | walk X z n₀ ω ∉ Set.Ioo a b} ≤ μ {ω | (exitRule X hz a b).stopTime ω ≤ n₀} :=
  measure_mono fun _ h => stopTime_le_of_walk_not_mem h

end Sequential
end Statistics
end ExperimentLib
