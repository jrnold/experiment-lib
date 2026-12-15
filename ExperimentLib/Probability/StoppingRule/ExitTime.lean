module

public import ExperimentLib.Probability.StoppingRule.Wald
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Exp
public import PaperLib.Statistics.Sequential.LikelihoodRatioTest

/-!
# Exit of a random walk from an interval

For i.i.d. observations `X k` and a measurable `z`, the random walk `S n = ∑_{k<n} z(X k)` and
the first time `N` it leaves the open interval `(a, b)`. This is the stopping time of Wald's
sequential probability ratio test, with `z` the log-likelihood ratio, `a = log B` and
`b = log A`.

## Main definitions

* `walk X z n`: the partial sum `∑_{k<n} z(X k)`.
* `levelExitRule X L hL a b`: the stopping rule that continues while an adapted process
  `L 0, …, L n` stays in `(a, b)`.
* `exitRule X hz a b`: the special case `L = walk X z`.

## Main results

* `walk_stopIndex_not_mem`: the walk is outside `(a, b)` when it stops.
* `levelExitRule_stopTime_eq_logSprtStoppingTime`, `exitRule_stopTime_eq_logSprtStoppingTime`:
  the exit time is PaperLib's `logSprtStoppingTime` (of `partialSumProcess` for the walk).
* `exists_measure_cont_le_geometric` (Stein's lemma): if `P(z(X 0) ≠ 0) > 0` then
  `P(N > n) ≤ C ρⁿ` for some `ρ < 1`.
* `measure_exit_eq_top`: the walk leaves the interval almost surely (Wald's (3.11), his Lemma 1
  of "On cumulative sums of random variables", 1944).
* `lintegral_exit_pow_ne_top`, `exists_lintegral_exit_exp_ne_top`: `N` has finite moments of
  every order and a finite exponential moment.

Stein's lemma, termination and the moments come from PaperLib's Stein theorem
(`exists_block_tail_logSprtStoppingTime`, `measure_logSprtStoppingTime_lt_top_eq_one`,
`lintegral_logSprtStoppingTime_ne_top`, `integrable_untopA_logSprtStoppingTime_pow`) through the
identification of the stopping times; PaperLib needs `a < b`, and for `b ≤ a` the walk stops at
once. The exponential moment is not stated in PaperLib and is derived here from the geometric
tail.
* `lintegral_exp_walk_stopped` (Wald's fundamental identity): if `φ(t) = E e^{t z(X 0)} ≥ 1` is
  finite, then `E[e^{t S_N} φ(t)^{-N}] = 1`.

## References

* [wald1945]
* [stein1946]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal

namespace ExperimentLib
namespace Probability
namespace StoppingRule

variable {Ω α : Type*} {mΩ : MeasurableSpace Ω} [mα : MeasurableSpace α]
variable {X : ℕ → Ω → α} {z : α → ℝ} {P : Measure Ω}

/-- The random walk `S n = ∑_{k<n} z(X k)`. -/
def walk (X : ℕ → Ω → α) (z : α → ℝ) (n : ℕ) (ω : Ω) : ℝ := ∑ k ∈ range n, z (X k ω)

omit mα in
theorem walk_succ (n : ℕ) (ω : Ω) : walk X z (n + 1) ω = walk X z n ω + z (X n ω) :=
  sum_range_succ _ _

theorem measurable_walk (hX : ∀ n, Measurable (X n)) (hz : Measurable z) (n : ℕ) :
    Measurable (walk X z n) :=
  Finset.measurable_sum _ fun k _ => hz.comp (hX k)

/-- The rule that continues while an adapted process `L` stays in `(a, b)`: Wald's sequential
probability ratio test when `L` is the log-likelihood ratio, independent observations or not. -/
def levelExitRule (X : ℕ → Ω → α) (L : ℕ → Ω → ℝ)
    (hL : ∀ k n, k ≤ n → Measurable[pastSigma X n] (L k)) (a b : ℝ) : StoppingRule X where
  cont n := {ω | ∀ k ≤ n, L k ω ∈ Set.Ioo a b}
  measurableSet_cont n := by
    have : {ω | ∀ k ≤ n, L k ω ∈ Set.Ioo a b} =
        ⋂ k ∈ range (n + 1), L k ⁻¹' Set.Ioo a b := by
      ext ω; simp
    rw [this]
    exact Finset.measurableSet_biInter _ fun k hk =>
      hL k n (Nat.lt_succ_iff.1 (mem_range.1 hk)) measurableSet_Ioo
  antitone_cont _ _ hmn _ hω k hk := hω k (hk.trans hmn)

section Level

variable {L : ℕ → Ω → ℝ} {hL : ∀ k n, k ≤ n → Measurable[pastSigma X n] (L k)} {a b : ℝ}

theorem levelExitRule_mem_of_mem_cont {n : ℕ} {ω : Ω} (h : ω ∈ (levelExitRule X L hL a b).cont n) :
    L n ω ∈ Set.Ioo a b := h n le_rfl

/-- When the procedure stops, the process is outside `(a, b)`. -/
theorem levelExitRule_stopIndex_not_mem {ω : Ω} (h : (levelExitRule X L hL a b).stopTime ω ≠ ⊤) :
    L ((levelExitRule X L hL a b).stopIndex ω) ω ∉ Set.Ioo a b := by
  set τ := levelExitRule X L hL a b
  have hn := τ.not_mem_cont_stopIndex h
  simp only [τ, levelExitRule, Set.mem_ofPred_eq, not_forall] at hn
  obtain ⟨k, hk, hkn⟩ := hn
  rcases hk.lt_or_eq with hlt | heq
  · exact absurd ((τ.mem_cont_iff_lt_stopIndex h).2 hlt k le_rfl) hkn
  · rwa [heq] at hkn

/-- If the process is outside `(a, b)` at time `n`, the procedure has stopped by time `n`. -/
theorem levelExitRule_stopTime_le {n : ℕ} {ω : Ω} (h : L n ω ∉ Set.Ioo a b) :
    (levelExitRule X L hL a b).stopTime ω ≤ n :=
  (levelExitRule X L hL a b).stopTime_le_iff.2 fun hc => h (hc n le_rfl)

/-- **Bridge**: the stopping time of the level-exit rule is PaperLib's `logSprtStoppingTime`. -/
theorem levelExitRule_stopTime_eq_logSprtStoppingTime (ω : Ω) :
    (levelExitRule X L hL a b).stopTime ω = logSprtStoppingTime L a b ω := by
  refine eq_of_forall_le_natCast_iff fun n => ?_
  have h2 : logSprtStoppingTime L a b ω ≤ (n : WithTop ℕ) ↔ ∃ k ≤ n, L k ω ∉ Set.Ioo a b :=
    logSprtStoppingTime_le_iff
  rw [stopTime_le_iff]
  exact (by simp [levelExitRule] : ω ∉ _ ↔ ∃ k ≤ n, L k ω ∉ Set.Ioo a b).trans h2.symm

/-- If `b ≤ a` the level-exit rule stops before the first observation. -/
theorem levelExitRule_cont_eq_empty (hab : b ≤ a) (n : ℕ) :
    (levelExitRule X L hL a b).cont n = ∅ := by
  ext ω
  simp only [levelExitRule, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall]
  exact ⟨0, Nat.zero_le n, fun h => absurd (h.1.trans h.2) (not_lt.2 hab)⟩

/-- If `b ≤ a` the level-exit rule stops at time `0`. -/
theorem levelExitRule_stopTime_eq_zero (hab : b ≤ a) (ω : Ω) :
    (levelExitRule X L hL a b).stopTime ω = 0 := by
  have := (levelExitRule X L hL a b).stopTime_le_iff (n := 0) (ω := ω)
  rw [levelExitRule_cont_eq_empty hab] at this
  exact le_antisymm (by simpa using this) bot_le

end Level

omit mα in
/-- The walk is PaperLib's `partialSumProcess` of the increments `z(X k)`. -/
theorem walk_eq_partialSumProcess (X : ℕ → Ω → α) (z : α → ℝ) :
    walk X z = partialSumProcess fun k ω => z (X k ω) :=
  rfl

/-- The rule that continues while the walk stays in `(a, b)`. -/
def exitRule (X : ℕ → Ω → α) {z : α → ℝ} (hz : Measurable z) (a b : ℝ) : StoppingRule X :=
  levelExitRule X (walk X z) (fun _ _ h => measurable_pastSigma_sum X hz h) a b

variable {hz : Measurable z} {a b : ℝ}

theorem walk_mem_of_mem_cont {n : ℕ} {ω : Ω} (h : ω ∈ (exitRule X hz a b).cont n) :
    walk X z n ω ∈ Set.Ioo a b := h n le_rfl

/-- When the walk stops it is outside `(a, b)`. -/
theorem walk_stopIndex_not_mem {ω : Ω} (h : (exitRule X hz a b).stopTime ω ≠ ⊤) :
    walk X z ((exitRule X hz a b).stopIndex ω) ω ∉ Set.Ioo a b :=
  levelExitRule_stopIndex_not_mem h

/-- Before it stops the walk is inside `(a, b)`. -/
theorem walk_mem_of_lt_stopIndex {ω : Ω} (h : (exitRule X hz a b).stopTime ω ≠ ⊤) {k : ℕ}
    (hk : k < (exitRule X hz a b).stopIndex ω) : walk X z k ω ∈ Set.Ioo a b :=
  ((exitRule X hz a b).mem_cont_iff_lt_stopIndex h).2 hk k le_rfl

/-- If the walk is outside `(a, b)` at time `n`, the procedure has stopped by time `n`
(Wald's (4.55)). -/
theorem stopTime_le_of_walk_not_mem {n : ℕ} {ω : Ω} (h : walk X z n ω ∉ Set.Ioo a b) :
    (exitRule X hz a b).stopTime ω ≤ n :=
  levelExitRule_stopTime_le h

/-- **Bridge**: the exit time of the walk is PaperLib's `logSprtStoppingTime` of the
`partialSumProcess` of the increments. -/
theorem exitRule_stopTime_eq_logSprtStoppingTime (ω : Ω) :
    (exitRule X hz a b).stopTime ω =
      logSprtStoppingTime (partialSumProcess fun k ω => z (X k ω)) a b ω :=
  levelExitRule_stopTime_eq_logSprtStoppingTime ω

/-! ### Stein's lemma -/

section Stein

variable [IsProbabilityMeasure P]

omit mα in
/-- `P(z ≠ 0) > 0` is PaperLib's nondegeneracy hypothesis `P(z = 0) < 1`. -/
theorem measureReal_eq_zero_lt_one {Z : Ω → ℝ} (hZ : Measurable Z)
    (hP : P {ω | Z ω ≠ 0} ≠ 0) : P.real {ω | Z ω = 0} < 1 := by
  have hm : MeasurableSet {ω | Z ω ≠ 0} := hZ (measurableSet_singleton 0).compl
  have hc : {ω | Z ω ≠ 0}ᶜ = {ω | Z ω = 0} := by ext; simp
  have h := measureReal_compl (μ := P) hm
  have hpos : 0 < P.real {ω | Z ω ≠ 0} := ENNReal.toReal_pos hP (measure_ne_top _ _)
  rw [hc, probReal_univ] at h
  linarith

omit [IsProbabilityMeasure P] in
/-- The increments `z(X k)` satisfy the hypotheses of PaperLib's Stein theorem. -/
theorem stein_hyps (hz : Measurable z) (hX : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) :
    (∀ k, Measurable fun ω => z (X k ω)) ∧ iIndepFun (fun k ω => z (X k ω)) P ∧
      ∀ k, IdentDistrib (fun ω => z (X k ω)) (fun ω => z (X 0 ω)) P P :=
  ⟨fun k => hz.comp (hX k), hind.comp (fun _ => z) fun _ => hz, fun k => (hid k).comp hz⟩

/-- **Stein's lemma** (geometric tail of the exit time): if `P(z(X 0) ≠ 0) > 0` then
`P(N > n) ≤ C ρⁿ` for some `C` and `0 ≤ ρ < 1`. From PaperLib's block tail
`exists_block_tail_logSprtStoppingTime`, `P(N ≥ mK) ≤ ρᵐ`. -/
theorem exists_measure_cont_le_geometric (hX : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (hP : P {ω | z (X 0 ω) ≠ 0} ≠ 0) :
    ∃ C ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ n, P.real ((exitRule X hz a b).cont n) ≤ C * ρ ^ n := by
  set τ := exitRule X hz a b
  rcases le_or_gt b a with hab | hab
  · refine ⟨0, 0, le_rfl, zero_lt_one, fun n => ?_⟩
    rw [show τ.cont n = ∅ from levelExitRule_cont_eq_empty hab n]
    simp
  obtain ⟨hZm, hZi, hZd⟩ := stein_hyps hz hX hind hid
  obtain ⟨K, ρ₀, hK, hρ₀0, hρ₀1, htail⟩ := exists_block_tail_logSprtStoppingTime hZm hZi hZd
    (measureReal_eq_zero_lt_one (hz.comp (hX 0)) hP) hab
  -- `q = max ρ₀ (1/2)` keeps `q ∈ [1/2, 1)`
  set q := max ρ₀ (1 / 2) with hq
  have hq0 : 0 < q := lt_max_of_lt_right (by norm_num)
  have hq1 : q < 1 := max_lt hρ₀1 (by norm_num)
  have hgeom : ∀ m, P.real (τ.cont (m * K)) ≤ q ^ m := by
    intro m
    refine le_trans (measureReal_mono fun ω hω => ?_) ((htail m).trans
      (pow_le_pow_left₀ hρ₀0 (le_max_left _ _) m))
    have h := (τ.lt_stopTime_iff).2 hω
    rw [exitRule_stopTime_eq_logSprtStoppingTime] at h
    exact h.le
  set ρ : ℝ := q ^ ((K : ℝ)⁻¹) with hρ
  have hρ0 : 0 ≤ ρ := Real.rpow_nonneg hq0.le _
  have hρK : ρ ^ K = q := Real.rpow_inv_natCast_pow hq0.le (by omega)
  have hρ1 : ρ < 1 := by
    by_contra hcon
    push Not at hcon
    have : (1 : ℝ) ≤ ρ ^ K := one_le_pow₀ hcon
    linarith
  refine ⟨q⁻¹, ρ, hρ0, hρ1, fun n => ?_⟩
  have hdiv : n ≤ n / K * K + K := by
    have := Nat.lt_div_mul_add (a := n) (b := K) (by omega)
    omega
  calc P.real (τ.cont n) ≤ P.real (τ.cont (n / K * K)) :=
        measureReal_mono (τ.antitone_cont (Nat.div_mul_le_self n K))
    _ ≤ q ^ (n / K) := hgeom _
    _ = q⁻¹ * (ρ ^ (n / K * K + K)) := by
        rw [pow_add, mul_comm (n / K) K, pow_mul, hρK]
        field_simp
    _ ≤ q⁻¹ * ρ ^ n :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ0 hρ1.le hdiv) (inv_nonneg.2 hq0.le)

/-- The exit time is finite almost surely (Wald's (3.11)). From PaperLib's
`measure_logSprtStoppingTime_lt_top_eq_one`. -/
theorem measure_exit_eq_top (hX : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (hP : P {ω | z (X 0 ω) ≠ 0} ≠ 0) :
    P {ω | (exitRule X hz a b).stopTime ω = ⊤} = 0 := by
  rcases le_or_gt b a with hab | hab
  · have : {ω | (exitRule X hz a b).stopTime ω = ⊤} = ∅ := by
      ext ω
      simp [show (exitRule X hz a b).stopTime ω = 0 from levelExitRule_stopTime_eq_zero hab ω]
    rw [this, measure_empty]
  obtain ⟨hZm, hZi, hZd⟩ := stein_hyps hz hX hind hid
  have h1 := measure_logSprtStoppingTime_lt_top_eq_one hZm hZi hZd
    (measureReal_eq_zero_lt_one (hz.comp (hX 0)) hP) hab
  have hm : MeasurableSet {ω | (exitRule X hz a b).stopTime ω = ⊤} :=
    (exitRule X hz a b).measurable_stopTime hX (measurableSet_singleton ⊤)
  have hc : {ω | (exitRule X hz a b).stopTime ω = ⊤}ᶜ =
      {ω | logSprtStoppingTime (partialSumProcess fun k ω => z (X k ω)) a b ω < ⊤} := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, ← exitRule_stopTime_eq_logSprtStoppingTime
      (hz := hz)]
    exact lt_top_iff_ne_top.symm
  rw [← prob_compl_eq_one_iff hm, hc, h1]

/-- The exit time has finite moments of every order. From PaperLib's
`integrable_untopA_logSprtStoppingTime_pow`. -/
theorem lintegral_exit_pow_ne_top (hX : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (hP : P {ω | z (X 0 ω) ≠ 0} ≠ 0) (k : ℕ) :
    ∫⁻ ω, ((exitRule X hz a b).stopTime ω : ℝ≥0∞) ^ k ∂P ≠ ⊤ := by
  set τ := exitRule X hz a b
  rcases le_or_gt b a with hab | hab
  · refine ne_top_of_le_ne_top (by simp : ∫⁻ _, (1 : ℝ≥0∞) ∂P ≠ ⊤) (lintegral_mono fun ω => ?_)
    rw [show τ.stopTime ω = 0 from levelExitRule_stopTime_eq_zero hab ω]
    exact pow_le_one₀ (by simp) (by simp)
  obtain ⟨hZm, hZi, hZd⟩ := stein_hyps hz hX hind hid
  have hint := integrable_untopA_logSprtStoppingTime_pow hZm hZi hZd
    (measureReal_eq_zero_lt_one (hz.comp (hX 0)) hP) hab k
  have hfin := measure_exit_eq_top (hz := hz) (a := a) (b := b) hX hind hid hP
  have h_ae : ∀ᵐ ω ∂P, τ.stopTime ω ≠ ⊤ := by
    rw [ae_iff]; simpa using hfin
  have heq : (fun ω => (τ.stopTime ω : ℝ≥0∞) ^ k) =ᵐ[P] fun ω => ‖(((logSprtStoppingTime
      (partialSumProcess fun k ω => z (X k ω)) a b ω).untopA : ℝ)) ^ k‖ₑ := by
    filter_upwards [h_ae] with ω hω
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hω
    rw [← exitRule_stopTime_eq_logSprtStoppingTime (hz := hz), ← hn]
    change (n : ℝ≥0∞) ^ k = ‖((n : ℝ)) ^ k‖ₑ
    rw [Real.eNorm_eq_ofReal (by positivity), ENNReal.ofReal_pow (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]
  rw [lintegral_congr_ae heq]
  exact hint.2.ne

/-- The exit time has a finite expectation. -/
theorem lintegral_exit_ne_top (hX : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (hP : P {ω | z (X 0 ω) ≠ 0} ≠ 0) :
    ∫⁻ ω, ((exitRule X hz a b).stopTime ω : ℝ≥0∞) ∂P ≠ ⊤ := by
  simpa using lintegral_exit_pow_ne_top (hz := hz) (a := a) (b := b) hX hind hid hP 1

omit [IsProbabilityMeasure P] in
/-- Weighted tail sums are finite under a geometric tail: if `P(N > n) ≤ C ρⁿ` and
`∑ wₙ ρⁿ < ∞` then `∑ₙ wₙ P(N > n) < ∞`. -/
theorem tsum_mul_measure_ne_top_of_le (τ : StoppingRule X) {C ρ : ℝ}
    (hle : ∀ n, P.real (τ.cont n) ≤ C * ρ ^ n) [IsFiniteMeasure P]
    (w : ℕ → ℝ) (hw : 0 ≤ w) (hsum : Summable fun n => w n * ρ ^ n) :
    ∑' n, ENNReal.ofReal (w n) * P (τ.cont n) ≠ ⊤ := by
  have hS : Summable fun n => w n * (C * ρ ^ n) := by
    simpa [mul_left_comm] using hsum.mul_left C
  refine ne_top_of_le_ne_top (ENNReal.ofReal_tsum_of_nonneg
    (fun n => mul_nonneg (hw n) (le_trans measureReal_nonneg (hle n))) hS ▸ ENNReal.ofReal_ne_top)
    (tsum_le_tsum fun n => ?_)
  rw [← ENNReal.ofReal_toReal (measure_ne_top P (τ.cont n)), ← ENNReal.ofReal_mul (hw n)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hle n) (hw n))

/-- `e^{θ N} ≤ 1 + ∑ₙ e^{θ(n+1)} 1{N > n}` (with `N` read as `0` when infinite). -/
theorem exp_stopIndex_le (τ : StoppingRule X) (θ : ℝ) (ω : Ω) :
    ENNReal.ofReal (Real.exp (θ * τ.stopIndex ω)) ≤
      1 + ∑' n : ℕ, ENNReal.ofReal (Real.exp (θ * ((n : ℝ) + 1))) * (τ.cont n).indicator 1 ω := by
  by_cases h : τ.stopTime ω = ⊤
  · have : τ.stopIndex ω = 0 := by simp [stopIndex, h]
    simp [this]
  · set N := τ.stopIndex ω
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · rw [h0]; simp
    · refine le_add_left (le_trans ?_ (le_tsum _ (N - 1)))
      have hmem : ω ∈ τ.cont (N - 1) := (τ.mem_cont_iff_lt_stopIndex h).2 (by omega)
      rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
      have : ((N - 1 : ℕ) : ℝ) + 1 = N := by
        rw [Nat.cast_sub hpos]; push_cast; ring
      rw [this]

/-- **Stein's lemma**, exponential form: the exit time has a finite exponential moment. -/
theorem exists_lintegral_exit_exp_ne_top (hX : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (hP : P {ω | z (X 0 ω) ≠ 0} ≠ 0) :
    ∃ θ : ℝ, 0 < θ ∧
      ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * (exitRule X hz a b).stopIndex ω)) ∂P ≠ ⊤ := by
  set τ := exitRule X hz a b
  obtain ⟨C, ρ, hρ0, hρ1, hle⟩ :=
    exists_measure_cont_le_geometric (hz := hz) (a := a) (b := b) hX hind hid hP
  have hcont := τ.measurableSet_cont' hX
  set θ := Real.log (2 / (1 + ρ))
  have h2 : 1 < 2 / (1 + ρ) := by rw [lt_div_iff₀ (by linarith)]; linarith
  have hθ : 0 < θ := Real.log_pos h2
  refine ⟨θ, hθ, ne_top_of_le_ne_top ?_ (lintegral_mono (τ.exp_stopIndex_le θ))⟩
  have hterm : ∀ n : ℕ, ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * ((n : ℝ) + 1))) *
      (τ.cont n).indicator 1 ω ∂P =
      ENNReal.ofReal (Real.exp (θ * ((n : ℝ) + 1))) * P (τ.cont n) := fun n => by
    rw [lintegral_const_mul _ (measurable_one.indicator (hcont n)),
      lintegral_indicator_one (hcont n)]
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_tsum (f := fun (n : ℕ) ω => ENNReal.ofReal (Real.exp (θ * ((n : ℝ) + 1))) *
      (τ.cont n).indicator 1 ω) fun n =>
        (measurable_const.mul (measurable_one.indicator (hcont n))).aemeasurable]
  simp_rw [hterm]
  refine ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ?_⟩
  refine τ.tsum_mul_measure_ne_top_of_le hle _ (fun n => (Real.exp_pos _).le) ?_
  -- `e^{θ(n+1)} ρⁿ = e^θ (e^θ ρ)ⁿ` and `e^θ ρ = 2ρ/(1+ρ) < 1`
  have heθ : Real.exp θ = 2 / (1 + ρ) := Real.exp_log (by positivity)
  have hr : ‖Real.exp θ * ρ‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), heθ, div_mul_eq_mul_div,
      div_lt_one (by linarith)]
    linarith
  refine ((summable_geometric_of_norm_lt_one hr).mul_left (Real.exp θ)).congr fun n => ?_
  rw [mul_pow, ← Real.exp_nat_mul, mul_add, mul_one, Real.exp_add]
  ring_nf

end Stein

/-! ### Wald's fundamental identity -/

section Fundamental

variable [IsProbabilityMeasure P]

omit mα [IsProbabilityMeasure P] in
/-- `∏_{k<n} e^{t z(X k)}/φ = e^{t S_n}/φⁿ`. -/
theorem stoppedProd_exp {t φ : ℝ} (hφ : 0 < φ) (n : ℕ) (ω : Ω) :
    stoppedProd X (fun x => ENNReal.ofReal (Real.exp (t * z x) / φ)) n ω =
      ENNReal.ofReal (Real.exp (t * walk X z n ω) / φ ^ n) := by
  induction n with
  | zero => simp [stoppedProd, walk]
  | succ n ih =>
    simp only [stoppedProd] at ih ⊢
    rw [prod_range_succ, ih, walk_succ, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_add, Real.exp_add, pow_succ]; field_simp

/-- **Wald's fundamental identity** (his (4.35) for real `t`, from "On cumulative sums of random
variables", 1944): if the walk leaves `(a, b)` almost surely and `φ = E e^{t z(X 0)}` is finite
with `φ ≥ 1`, then `E[e^{t S_N} / φ^N] = 1`. -/
theorem lintegral_exp_walk_stopped (hX : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) {t φ : ℝ} (hφ1 : 1 ≤ φ)
    (hφ : ∫⁻ ω, ENNReal.ofReal (Real.exp (t * z (X 0 ω))) ∂P = ENNReal.ofReal φ)
    (hterm : P {ω | (exitRule X hz a b).stopTime ω = ⊤} = 0) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (t * walk X z ((exitRule X hz a b).stopIndex ω) ω) /
      φ ^ (exitRule X hz a b).stopIndex ω) ∂P = 1 := by
  set τ := exitRule X hz a b
  have hφpos : 0 < φ := by linarith
  set g : α → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (t * z x) / φ) with hgdef
  have hg : Measurable g :=
    ENNReal.measurable_ofReal.comp
      ((Real.measurable_exp.comp (measurable_const.mul hz)).div_const φ)
  have hg1 : ∀ n, ∫⁻ ω, g (X n ω) ∂P = 1 := by
    intro n
    have hn := ((hid n).comp hg).lintegral_eq
    simp only [Function.comp_def] at hn
    rw [hn]
    simp only [hgdef, div_eq_mul_inv]
    simp_rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, hφ, ← ENNReal.ofReal_mul hφpos.le,
      mul_inv_cancel₀ hφpos.ne', ENNReal.ofReal_one]
  set c := max (Real.exp (t * a)) (Real.exp (t * b))
  have hbound : ∀ K, ∀ ω ∈ τ.cont K, stoppedProd X g K ω ≤ ENNReal.ofReal c := by
    intro K ω hω
    rw [stoppedProd_exp hφpos]
    apply ENNReal.ofReal_le_ofReal
    have hw := walk_mem_of_mem_cont (hz := hz) (h := hω)
    calc Real.exp (t * walk X z K ω) / φ ^ K ≤ Real.exp (t * walk X z K ω) :=
          div_le_self (Real.exp_pos _).le (one_le_pow₀ hφ1)
      _ ≤ c := by
          rcases le_total 0 t with ht | ht
          · exact le_max_of_le_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hw.2.le ht))
          · exact le_max_of_le_left (Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left hw.1.le ht))
  have hlim : Tendsto (fun K => ∫⁻ ω in τ.cont K, stoppedProd X g K ω ∂P) atTop (𝓝 0) := by
    have h2 : Tendsto (fun K => ENNReal.ofReal c * P (τ.cont K)) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal c) (τ.tendsto_measure_cont hX P)
        (Or.inr ENNReal.ofReal_ne_top)
      rwa [hterm, mul_zero] at this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
      (fun _ => bot_le) fun K => ?_
    calc ∫⁻ ω in τ.cont K, stoppedProd X g K ω ∂P ≤ ∫⁻ _ in τ.cont K, ENNReal.ofReal c ∂P :=
          setLIntegral_mono measurable_const (hbound K)
      _ = ENNReal.ofReal c * P (τ.cont K) := setLIntegral_const _ _
  have h := τ.lintegral_prod_stopped hX hind hg hg1 hlim
  have hs : MeasurableSet {ω | τ.stopTime ω ≠ ⊤} :=
    τ.measurable_stopTime hX (measurableSet_singleton ⊤).compl
  have hnull : P {ω | τ.stopTime ω ≠ ⊤}ᶜ = 0 := by
    rw [show {ω | τ.stopTime ω ≠ ⊤}ᶜ = {ω | τ.stopTime ω = ⊤} by ext; simp]; exact hterm
  rw [← lintegral_add_compl _ hs, setLIntegral_measure_zero _ _ hnull, add_zero, ← h]
  exact setLIntegral_congr_fun hs fun ω _ => (stoppedProd_exp hφpos _ ω).symm

end Fundamental

end StoppingRule
end Probability
end ExperimentLib
