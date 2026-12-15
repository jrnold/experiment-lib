module

public import ExperimentLib.Probability.StoppingRule.ExitTime
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Trim
public import Mathlib.MeasureTheory.PiSystem
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Likelihood-ratio processes and change of measure at a stopping time

Two laws `P` (the null) and `Q` (the alternative) of the observations `X 0, X 1, …`. A process
`L` is a log-likelihood-ratio process of `Q` against `P` if, on every event decided by the first
`n` observations, `Q` has density `e^{L n}` with respect to `P`. This is Wald's setting in
[wald1945] §3.2: `L n = log (p₁ₙ / p₀ₙ)`, with or without independent observations.

## Main definitions

* `IsLogLRProcess P Q X L`: `Q s = ∫⁻_s e^{L n} dP` for every `s` decided by `X 0, …, X (n-1)`.
* `stoppedEvent τ R`: the procedure stops and the decision event `R` holds at the stopping time.

## Main results

* `IsLogLRProcess.measure_stoppedEvent`: change of measure at the stopping time,
  `Q(D) = ∫⁻_D e^{L_N} dP` for every decision event `D` (Wald's (4.71)–(4.74)).
* `IsLogLRProcess.ofReal_exp_mul_le_measure`, `IsLogLRProcess.measure_le_ofReal_exp_mul`: if
  `L_N ≥ c` on `D` then `e^c P(D) ≤ Q(D)`; if `L_N ≤ c` then `Q(D) ≤ e^c P(D)` (Wald's (3.12)
  and (3.13)).
* `setIntegral_le_mul_log_div`: `∫_D Y dP ≤ P(D) log(∫_D e^Y dP / P(D))`, the form of Jensen's
  inequality behind Wald's (4.84)–(4.87).
* `isLogLRProcess_walk`: for observations independent under both laws with
  `law_Q(X n) = e^z · law_P(X n)`, the random walk `∑_{k<n} z(X k)` is a log-likelihood-ratio
  process.

## References

* [wald1945]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal

open ExperimentLib.Probability
open ExperimentLib.Probability.StoppingRule

namespace ExperimentLib
namespace Statistics
namespace Sequential

variable {Ω α : Type*} {mΩ : MeasurableSpace Ω} [mα : MeasurableSpace α]
variable {X : ℕ → Ω → α} {P Q : Measure Ω}

/-- `L` is a log-likelihood-ratio process of `Q` against `P` along the observations `X`: on
every event decided by the first `n` observations, `dQ = e^{L n} dP`. -/
def IsLogLRProcess (P Q : Measure Ω) (X : ℕ → Ω → α) (L : ℕ → Ω → ℝ) : Prop :=
  ∀ n s, MeasurableSet[pastSigma X n] s →
    Q s = ∫⁻ ω in s, ENNReal.ofReal (Real.exp (L n ω)) ∂P

/-- The event that the procedure stops and the decision event `R` holds at the stopping time. -/
def stoppedEvent (τ : StoppingRule X) (R : ℕ → Set Ω) : Set Ω :=
  {ω | τ.stopTime ω ≠ ⊤ ∧ ω ∈ R (τ.stopIndex ω)}

variable (τ : StoppingRule X) {R : ℕ → Set Ω}

theorem stoppedEvent_eq_iUnion :
    stoppedEvent τ R = ⋃ n : ℕ, {ω | τ.stopTime ω = n} ∩ R n := by
  ext ω
  simp only [stoppedEvent, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
  constructor
  · rintro ⟨h, hR⟩; exact ⟨_, τ.stopTime_eq_stopIndex h, hR⟩
  · rintro ⟨n, hn, hR⟩
    have hne : τ.stopTime ω ≠ ⊤ := by rw [hn]; exact ENat.natCast_ne_top n
    have : τ.stopIndex ω = n := by
      have := τ.stopTime_eq_stopIndex hne; rw [hn] at this; exact_mod_cast this.symm
    exact ⟨hne, by rw [this]; exact hR⟩

theorem pairwise_disjoint_stopTime_eq :
    Pairwise (Function.onFun Disjoint fun n : ℕ => {ω | τ.stopTime ω = n} ∩ R n) := by
  intro m n hmn
  refine Set.disjoint_left.2 fun ω hm hn => hmn ?_
  have := hm.1.symm.trans hn.1
  exact_mod_cast this

theorem measurableSet_stoppedEvent (hX : ∀ n, Measurable (X n))
    (hR : ∀ n, MeasurableSet[pastSigma X n] (R n)) : MeasurableSet (stoppedEvent τ R) := by
  rw [stoppedEvent_eq_iUnion]
  exact MeasurableSet.iUnion fun n : ℕ =>
    pastSigma_le hX n _ ((τ.measurableSet_stopTime_eq n).inter (hR n))

/-- On `{N = n}` the stopped index is `n`. -/
theorem stopIndex_eq_of_stopTime_eq {n : ℕ} {ω : Ω} (h : τ.stopTime ω = n) :
    τ.stopIndex ω = n := by
  simp [stopIndex, h]

/-- **Change of measure at a stopping time**: `Q(D) = ∫⁻_D e^{L_N} dP` for every decision
event `D`. With `D` the acceptance event of `H₀` or `H₁` this is Wald's (4.71)–(4.74). -/
theorem IsLogLRProcess.measure_stoppedEvent {L : ℕ → Ω → ℝ} (h : IsLogLRProcess P Q X L)
    (hX : ∀ n, Measurable (X n)) (hR : ∀ n, MeasurableSet[pastSigma X n] (R n)) :
    Q (stoppedEvent τ R) =
      ∫⁻ ω in stoppedEvent τ R, ENNReal.ofReal (Real.exp (L (τ.stopIndex ω) ω)) ∂P := by
  have hmeas : ∀ n, MeasurableSet[pastSigma X n] ({ω | τ.stopTime ω = n} ∩ R n) :=
    fun n => (τ.measurableSet_stopTime_eq n).inter (hR n)
  rw [stoppedEvent_eq_iUnion, measure_iUnion (pairwise_disjoint_stopTime_eq τ)
      fun n => pastSigma_le hX n _ (hmeas n),
    lintegral_iUnion (fun n => pastSigma_le hX n _ (hmeas n)) (pairwise_disjoint_stopTime_eq τ)]
  refine tsum_congr fun n => ?_
  rw [h n _ (hmeas n)]
  exact setLIntegral_congr_fun (pastSigma_le hX n _ (hmeas n)) fun ω hω => by
    rw [stopIndex_eq_of_stopTime_eq τ hω.1]

/-- If `L_N ≥ c` on the decision event `D`, then `e^c P(D) ≤ Q(D)` (Wald's (3.12)). -/
theorem IsLogLRProcess.ofReal_exp_mul_le_measure {L : ℕ → Ω → ℝ} (h : IsLogLRProcess P Q X L)
    (hX : ∀ n, Measurable (X n)) (hR : ∀ n, MeasurableSet[pastSigma X n] (R n)) {c : ℝ}
    (hc : ∀ ω ∈ stoppedEvent τ R, c ≤ L (τ.stopIndex ω) ω) :
    ENNReal.ofReal (Real.exp c) * P (stoppedEvent τ R) ≤ Q (stoppedEvent τ R) := by
  rw [h.measure_stoppedEvent τ hX hR, ← setLIntegral_const]
  exact setLIntegral_mono' (measurableSet_stoppedEvent τ hX hR) fun ω hω =>
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hc ω hω))

/-- If `L_N ≤ c` on the decision event `D`, then `Q(D) ≤ e^c P(D)` (Wald's (3.13)). -/
theorem IsLogLRProcess.measure_le_ofReal_exp_mul {L : ℕ → Ω → ℝ} (h : IsLogLRProcess P Q X L)
    (hX : ∀ n, Measurable (X n)) (hR : ∀ n, MeasurableSet[pastSigma X n] (R n)) {c : ℝ}
    (hc : ∀ ω ∈ stoppedEvent τ R, L (τ.stopIndex ω) ω ≤ c) :
    Q (stoppedEvent τ R) ≤ ENNReal.ofReal (Real.exp c) * P (stoppedEvent τ R) := by
  rw [h.measure_stoppedEvent τ hX hR, ← setLIntegral_const]
  exact setLIntegral_mono' (measurableSet_stoppedEvent τ hX hR) fun ω hω =>
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hc ω hω))

/-- **Jensen's inequality for `exp`** (Wald's Lemma 1, (4.75)): `e^{E u} ≤ E e^u`. -/
theorem exp_integral_le_integral_exp [IsProbabilityMeasure P] {u : Ω → ℝ}
    (hu : Integrable u P) (hexp : Integrable (fun ω => Real.exp (u ω)) P) :
    Real.exp (∫ ω, u ω ∂P) ≤ ∫ ω, Real.exp (u ω) ∂P :=
  convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (Filter.Eventually.of_forall fun _ => Set.mem_univ _) hu hexp

/-- A set of positive measure carries positive mass of `e^Y`. -/
theorem setLIntegral_ofReal_exp_ne_zero {D : Set Ω} {Y : Ω → ℝ} (hYm : Measurable Y)
    (hD : P D ≠ 0) : ∫⁻ ω in D, ENNReal.ofReal (Real.exp (Y ω)) ∂P ≠ 0 := by
  intro hq0
  have hm : Measurable fun ω => ENNReal.ofReal (Real.exp (Y ω)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hYm)
  rw [lintegral_eq_zero_iff hm] at hq0
  have hfalse : ∀ᵐ _ ∂P.restrict D, False := by
    filter_upwards [hq0] with ω hω
    simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at hω
    exact absurd hω (not_le.2 (Real.exp_pos _))
  rw [ae_iff] at hfalse
  simp only [not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] at hfalse
  exact hD hfalse

/-- A decision event of positive `P`-probability has positive `Q`-probability. -/
theorem IsLogLRProcess.measure_stoppedEvent_ne_zero {L : ℕ → Ω → ℝ}
    (h : IsLogLRProcess P Q X L) (hX : ∀ n, Measurable (X n)) (hLm : ∀ n, Measurable (L n))
    (hR : ∀ n, MeasurableSet[pastSigma X n] (R n)) (hD : P (stoppedEvent τ R) ≠ 0) :
    Q (stoppedEvent τ R) ≠ 0 := by
  rw [h.measure_stoppedEvent τ hX hR]
  exact setLIntegral_ofReal_exp_ne_zero (τ.measurable_stopped hX hLm) hD

/-- Jensen's inequality for the logarithm in the form Wald uses ((4.84)–(4.87), via his
Lemma 1): `∫_D Y dP ≤ P(D) · log(∫_D e^Y dP / P(D))`. -/
theorem setIntegral_le_mul_log_div [IsFiniteMeasure P] {D : Set Ω} (hD : MeasurableSet D)
    {Y : Ω → ℝ} (hYm : Measurable Y) (hY : IntegrableOn Y D P)
    (hq : ∫⁻ ω in D, ENNReal.ofReal (Real.exp (Y ω)) ∂P ≠ ⊤) :
    ∫ ω in D, Y ω ∂P ≤
      P.real D * Real.log ((∫⁻ ω in D, ENNReal.ofReal (Real.exp (Y ω)) ∂P).toReal / P.real D) := by
  set q := ∫⁻ ω in D, ENNReal.ofReal (Real.exp (Y ω)) ∂P with hqdef
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := P) (s := D)) with h0 | hpos
  · have hD0 : P D = 0 := by
      rw [Measure.real, eq_comm, ENNReal.toReal_eq_zero_iff] at h0
      exact h0.resolve_right (measure_ne_top P D)
    rw [setIntegral_measure_zero _ hD0, ← h0, zero_mul]
  -- `q > 0`, since `e^Y > 0` on a set of positive measure
  have hexpm : Measurable fun ω => ENNReal.ofReal (Real.exp (Y ω)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hYm)
  have hqpos : 0 < q.toReal := by
    refine ENNReal.toReal_pos (setLIntegral_ofReal_exp_ne_zero hYm fun h0 => ?_) hq
    rw [Measure.real, h0] at hpos; simp at hpos
  set c := q.toReal / P.real D with hc
  have hcpos : 0 < c := div_pos hqpos hpos
  -- `e^Y` is integrable on `D` with integral `q`
  have hexpi : IntegrableOn (fun ω => Real.exp (Y ω)) D P :=
    ⟨(Real.measurable_exp.comp hYm).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => (Real.exp_pos _).le)).2
        (lt_top_iff_ne_top.2 hq)⟩
  have hexpint : ∫ ω in D, Real.exp (Y ω) ∂P = q.toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => (Real.exp_pos _).le)
      (Real.measurable_exp.comp hYm).aestronglyMeasurable]
  -- pointwise `Y ≤ log c + e^Y / c - 1`
  have hpt : ∀ ω, Y ω ≤ Real.log c - 1 + Real.exp (Y ω) / c := by
    intro ω
    have h1 := Real.add_one_le_exp (Y ω - Real.log c)
    rw [Real.exp_sub, Real.exp_log hcpos] at h1
    linarith
  calc ∫ ω in D, Y ω ∂P ≤ ∫ ω in D, (Real.log c - 1 + Real.exp (Y ω) / c) ∂P :=
        setIntegral_mono_on hY ((integrable_const _).add (hexpi.div_const c)) hD
          fun ω _ => hpt ω
    _ = (Real.log c - 1) * P.real D + q.toReal / c := by
        rw [integral_add (integrable_const _) (hexpi.div_const c), setIntegral_const,
          integral_div, hexpint, smul_eq_mul, mul_comm]
    _ = P.real D * Real.log c := by
        rw [hc]; field_simp; ring

/-- `p log(q/p) ≤ p log(q'/p)` when `q ≤ q'` (and `q > 0` whenever `p > 0`). -/
theorem mul_log_div_le_mul_log_div {p q q' : ℝ} (hp : 0 ≤ p) (hq : 0 < p → 0 < q)
    (hqq : q ≤ q') : p * Real.log (q / p) ≤ p * Real.log (q' / p) := by
  rcases hp.eq_or_lt with h0 | hpos
  · simp [← h0]
  · exact mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos (hq hpos) hpos)
      (div_le_div_of_nonneg_right hqq hpos.le)) hp

/-- The decision events `R` and `Rᶜ` at the stopping time partition `{N < ∞}`. -/
theorem stoppedEvent_union_compl :
    stoppedEvent τ (fun n => (R n)ᶜ) ∪ stoppedEvent τ R = {ω | τ.stopTime ω ≠ ⊤} := by
  ext ω
  simp only [stoppedEvent, Set.mem_union, Set.mem_ofPred_eq, Set.mem_compl_iff]
  tauto

theorem disjoint_stoppedEvent_compl :
    Disjoint (stoppedEvent τ (fun n => (R n)ᶜ)) (stoppedEvent τ R) :=
  Set.disjoint_left.2 fun _ h0 h1 => h0.2 h1.2

/-- If the procedure stops almost surely, the two decision events have total probability
one. -/
theorem measureReal_stoppedEvent_compl_add {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : ∀ n, Measurable (X n)) (hR : ∀ n, MeasurableSet[pastSigma X n] (R n))
    (hN : μ {ω | τ.stopTime ω = ⊤} = 0) :
    μ.real (stoppedEvent τ (fun n => (R n)ᶜ)) + μ.real (stoppedEvent τ R) = 1 := by
  rw [← measureReal_union (disjoint_stoppedEvent_compl τ) (measurableSet_stoppedEvent τ hX hR),
    stoppedEvent_union_compl]
  have : {ω | τ.stopTime ω ≠ ⊤} = {ω | τ.stopTime ω = ⊤}ᶜ := rfl
  rw [this, measureReal_compl (measurableSet_eq_fun (τ.measurable_stopTime hX)
    measurable_const)]
  simp [measureReal_def, hN]

/-- **The information bound for any sequential test** (the core of Wald's (4.80)): for any
stopping rule and decision `R` (accept `H₁` when `R` holds at the stopping time),
`E_P[L_N] ≤ P(D₀) log(Q(D₀)/P(D₀)) + P(D₁) log(Q(D₁)/P(D₁))`, where `D₀`, `D₁` are the two
decision events. Observations may be dependent. -/
theorem IsLogLRProcess.integral_stopped_le [IsFiniteMeasure P] {L : ℕ → Ω → ℝ}
    (h : IsLogLRProcess P Q X L) [IsFiniteMeasure Q] (hX : ∀ n, Measurable (X n))
    (hLm : ∀ n, Measurable (L n)) (hR : ∀ n, MeasurableSet[pastSigma X n] (R n))
    (hN : P {ω | τ.stopTime ω = ⊤} = 0)
    (hint : Integrable (fun ω => L (τ.stopIndex ω) ω) P) :
    ∫ ω, L (τ.stopIndex ω) ω ∂P ≤
      P.real (stoppedEvent τ (fun n => (R n)ᶜ)) *
          Real.log (Q.real (stoppedEvent τ (fun n => (R n)ᶜ)) /
            P.real (stoppedEvent τ (fun n => (R n)ᶜ))) +
        P.real (stoppedEvent τ R) *
          Real.log (Q.real (stoppedEvent τ R) / P.real (stoppedEvent τ R)) := by
  have hRc : ∀ n, MeasurableSet[pastSigma X n] ((R n)ᶜ) := fun n => (hR n).compl
  have hA0 := measurableSet_stoppedEvent τ hX hRc
  have hA1 := measurableSet_stoppedEvent τ hX hR
  have hYm := τ.measurable_stopped hX hLm
  have h_ae : stoppedEvent τ (fun n => (R n)ᶜ) ∪ stoppedEvent τ R =ᵐ[P] (Set.univ : Set Ω) := by
    rw [stoppedEvent_union_compl, ae_eq_univ]
    simpa [Set.compl_def] using hN
  rw [← setIntegral_univ, ← setIntegral_congr_set h_ae,
    setIntegral_union (disjoint_stoppedEvent_compl τ) hA1 hint.integrableOn hint.integrableOn]
  have piece : ∀ {R' : ℕ → Set Ω}, (∀ n, MeasurableSet[pastSigma X n] (R' n)) →
      ∫ ω in stoppedEvent τ R', L (τ.stopIndex ω) ω ∂P ≤
        P.real (stoppedEvent τ R') *
          Real.log (Q.real (stoppedEvent τ R') / P.real (stoppedEvent τ R')) := by
    intro R' hR'
    have hq := h.measure_stoppedEvent τ hX hR'
    have := setIntegral_le_mul_log_div (measurableSet_stoppedEvent τ hX hR') hYm
      hint.integrableOn (by rw [← hq]; exact measure_ne_top _ _)
    rwa [← hq] at this
  exact add_le_add (piece hRc) (piece hR)

/-! ### Independent observations -/

/-- **The likelihood ratio of independent observations is a product**: if `X` is independent
under both `P` and `Q`, and the law of each `X n` under `Q` has density `e^{z}` with respect to
its law under `P`, then the walk `∑_{k<n} z(X k)` is a log-likelihood-ratio process. -/
theorem isLogLRProcess_walk [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hX : ∀ n, Measurable (X n)) (hindP : iIndepFun X P) (hindQ : iIndepFun X Q)
    {z : α → ℝ} (hz : Measurable z)
    (hlaw : ∀ n, Q.map (X n) =
      (P.map (X n)).withDensity fun x => ENNReal.ofReal (Real.exp (z x))) :
    IsLogLRProcess P Q X (walk X z) := by
  classical
  intro n s hs
  set g : α → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (z x)) with hgdef
  have hg : Measurable g := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hz)
  have hle := pastSigma_le hX n
  -- `e^{walk n} = ∏_{k<n} g(X k)`
  have hprod : ∀ ω, ENNReal.ofReal (Real.exp (walk X z n ω)) = ∏ k ∈ range n, g (X k ω) := by
    intro ω
    rw [walk, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun k _ => (Real.exp_pos _).le]
  -- the law of `X k` under `Q`, as an integral against `P`
  have hQB : ∀ k {B : Set α}, MeasurableSet B →
      Q (X k ⁻¹' B) = ∫⁻ ω, B.indicator g (X k ω) ∂P := by
    intro k B hB
    rw [← Measure.map_apply (hX k) hB, hlaw k, withDensity_apply _ hB,
      ← lintegral_indicator hB, lintegral_map (hg.indicator hB) (hX k)]
  -- the two measures on the past σ-algebra
  let μ₁ : @Measure Ω (pastSigma X n) := Q.trim hle
  let μ₂ : @Measure Ω (pastSigma X n) :=
    (P.withDensity fun ω => ENNReal.ofReal (Real.exp (walk X z n ω))).trim hle
  have key : ∀ t ∈ piiUnionInter (fun j => {u | MeasurableSet[MeasurableSpace.comap (X j) mα] u})
      {j | j < n}, Q t = ∫⁻ ω in t, ENNReal.ofReal (Real.exp (walk X z n ω)) ∂P := by
    rintro t ⟨T, hT, f, hf, rfl⟩
    choose! B hB hBf using fun j (hj : j ∈ T) => (MeasurableSpace.measurableSet_comap).1 (hf j hj)
    have ht : ⋂ x ∈ T, f x = ⋂ x ∈ T, X x ⁻¹' B x :=
      Set.iInter₂_congr fun j hj => (hBf j hj).symm
    have hTn : T ⊆ range n := fun j hj => mem_range.2 (hT hj)
    rw [ht, hindQ.meas_biInter fun j hj => ⟨B j, hB j hj, rfl⟩]
    -- the integrand is a product over `k < n`
    set G : ℕ → α → ℝ≥0∞ := fun k => if k ∈ T then (B k).indicator g else g
    have hGm : ∀ k, Measurable (G k) := fun k => by
      by_cases hk : k ∈ T
      · simp only [G, hk, ite_true]; exact hg.indicator (hB k hk)
      · simp only [G, hk, ite_false]; exact hg
    have hmeasT : MeasurableSet (⋂ x ∈ T, X x ⁻¹' B x) :=
      Finset.measurableSet_biInter _ fun j hj => hX j (hB j hj)
    rw [← lintegral_indicator hmeasT]
    have hpt : (⋂ x ∈ T, X x ⁻¹' B x).indicator
        (fun ω => ENNReal.ofReal (Real.exp (walk X z n ω))) =
        fun ω => ∏ k ∈ range n, G k (X k ω) := by
      funext ω
      simp only [hprod, G]
      by_cases hω : ω ∈ ⋂ x ∈ T, X x ⁻¹' B x
      · rw [Set.indicator_of_mem hω]
        refine Finset.prod_congr rfl fun k _ => ?_
        by_cases hk : k ∈ T
        · simp only [hk, ite_true]
          rw [Set.indicator_of_mem (show X k ω ∈ B k from Set.mem_iInter₂.1 hω k hk)]
        · simp [hk]
      · rw [Set.indicator_of_notMem hω]
        simp only [Set.mem_iInter₂, not_forall] at hω
        obtain ⟨k, hk, hkB⟩ := hω
        refine (Finset.prod_eq_zero (hTn hk) ?_).symm
        simp only [hk, ite_true]
        exact Set.indicator_of_notMem (show X k ω ∉ B k from hkB) _
    rw [hpt, lintegral_prod_comp_eq hX hindP hGm n]
    have hfac : ∀ k, ∫⁻ ω, G k (X k ω) ∂P = if k ∈ T then Q (X k ⁻¹' B k) else 1 := by
      intro k
      by_cases hk : k ∈ T
      · simp only [G, hk, ite_true]; exact (hQB k (hB k hk)).symm
      · simp only [G, hk, ite_false]
        have := hQB k MeasurableSet.univ
        simp only [Set.preimage_univ, measure_univ, Set.indicator_univ] at this
        exact this.symm
    rw [Finset.prod_congr rfl fun k _ => hfac k, prod_ite_mem, Finset.inter_eq_right.2 hTn]
  have huniv : Set.univ ∈ piiUnionInter
      (fun j => {u | MeasurableSet[MeasurableSpace.comap (X j) mα] u}) {j | j < n} :=
    ⟨∅, by simp, fun _ => Set.univ, by simp, by simp⟩
  have hfin : IsFiniteMeasure μ₁ := isFiniteMeasure_trim hle
  have hgen : pastSigma X n = MeasurableSpace.generateFrom (piiUnionInter
      (fun j => {u | MeasurableSet[MeasurableSpace.comap (X j) mα] u}) {j | j < n}) :=
    (generateFrom_piiUnionInter_measurableSet (fun j => MeasurableSpace.comap (X j) mα)
      {j | j < n}).symm
  have heq : μ₁ = μ₂ := by
    refine ext_of_generate_finite (m0 := pastSigma X n) (μ := μ₁) (ν := μ₂) _ hgen
      (isPiSystem_piiUnionInter _ (fun j => @MeasurableSpace.isPiSystem_measurableSet Ω
        (MeasurableSpace.comap (X j) mα)) _) (fun t ht => ?_) ?_
    · have htm : MeasurableSet[pastSigma X n] t := by
        rw [hgen]; exact MeasurableSpace.measurableSet_generateFrom ht
      simp only [μ₁, μ₂, trim_measurableSet_eq hle htm, withDensity_apply _ (hle _ htm)]
      exact key t ht
    · simp only [μ₁, μ₂, trim_measurableSet_eq hle MeasurableSet.univ,
        withDensity_apply _ MeasurableSet.univ]
      exact key _ huniv
  have h1 : μ₁ s = Q s := trim_measurableSet_eq hle hs
  have h2 : μ₂ s = ∫⁻ ω in s, ENNReal.ofReal (Real.exp (walk X z n ω)) ∂P := by
    simp only [μ₂, trim_measurableSet_eq hle hs, withDensity_apply _ (hle _ hs)]
  rw [← h1, heq, h2]

end Sequential
end Statistics
end ExperimentLib
