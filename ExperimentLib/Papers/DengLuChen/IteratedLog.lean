module

public import ExperimentLib.Papers.DengLuChen.Sequential
import PaperLib.Probability.Concentration.HartmanWintner.Bounds

/-!
# The law of the iterated logarithm and Bayes boundaries

Deng, Lu & Chen (arXiv:1602.05549v1), Section 6. The paper says that under `H₀` the statistic
`√n |x̄|` breaches `C √(log log n)` infinitely often for any `C`, and that by Theorem 1 the boundary
of a valid Bayes test is therefore larger than `O(√(log log n))`.

## Main results

* `lil_finitely_often`: for `C > √2` the boundary is almost surely breached only finitely often,
  so "for any `C`" is false.
* `lil_infinitely_often`: for `C < √2` it is almost surely breached infinitely often.
* `bayes_boundary_ge`: if a Bayes test rejects whenever `√n |x̄|` exceeds `b n`, and rejection means
  a Bayes factor of at least `K > 1`, then `b n > c √(log log n)` for infinitely many `n`, for every
  `c < √2`. This is the lower bound that Theorem 1 gives. It does not give the paper's "larger
  than"; the note (finding 4) says why that is probably false, by a hand argument.

Both halves of the law come from PaperLib's Hartman–Wintner theorem.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

open ExperimentLib.Statistics.Sequential (IsIIDNormal)

namespace ExperimentLib
namespace DengLuChen

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℕ → Ω → ℝ}

/-- The hypotheses of the Hartman–Wintner theorem for independent `N(0, 1)` observations. -/
theorem hartmanWintner_hyps (h : IsIIDNormal P X 0 1) :
    (∀ i, IdentDistrib (X i) (X 0) P P) ∧ MemLp (X 0) 2 P ∧ ∫ ω, X 0 ω ∂P = 0 ∧
      Var[X 0; P] = 1 := by
  have hl : HasLaw (X 0) (gaussianReal 0 1) P := ⟨(h.meas 0).aemeasurable, h.law 0⟩
  refine ⟨fun i => ⟨(h.meas i).aemeasurable, (h.meas 0).aemeasurable, ?_⟩, ?_, ?_, ?_⟩
  · rw [h.law i, h.law 0]
  · have := memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)
    rw [← h.law 0] at this
    exact (memLp_map_measure_iff aestronglyMeasurable_id (h.meas 0).aemeasurable).1 this
  · have := integral_map (h.meas 0).aemeasurable
      (aestronglyMeasurable_id (α := ℝ) (μ := P.map (X 0)))
    rw [h.law 0] at this
    simpa [integral_id_gaussianReal] using this.symm
  · have := variance_id_map (h.meas 0).aemeasurable (μ := P)
    rw [h.law 0, variance_id_gaussianReal] at this
    simpa using this.symm

theorem sqrt_mul_abs_xbar {n : ℕ} (hn : 0 < n) (ω : Ω) :
    √n * (√n * |xbar X n ω|) = |∑ i ∈ Finset.range n, X i ω| := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← mul_assoc, Real.mul_self_sqrt hn0.le, xbar, abs_div, abs_of_pos hn0,
    mul_div_cancel₀ _ hn0.ne']

theorem sqrt_lil_factor (n : ℕ) :
    √(2 * 1 * (n : ℝ) * Real.log (Real.log n)) = √2 * (√n * √(Real.log (Real.log n))) := by
  rw [Real.sqrt_mul (by positivity), mul_one, Real.sqrt_mul (by norm_num), mul_assoc]

theorem eventually_loglog_pos : ∀ᶠ n : ℕ in atTop, 0 < Real.log (Real.log n) :=
  ((Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp
    tendsto_natCast_atTop_atTop).eventually_gt_atTop 0

/-- **Section 6, "for any `C`" is false.** For independent `N(0, 1)` observations and every
`C > √2`, almost surely `√n |x̄_n|` exceeds `C √(log log n)` for only finitely many `n`. -/
theorem lil_finitely_often (h : IsIIDNormal P X 0 1) {C : ℝ} (hC : √2 < C) :
    ∀ᵐ ω ∂P, ¬ ∃ᶠ n : ℕ in atTop, C * √(Real.log (Real.log n)) < √n * |xbar X n ω| := by
  obtain ⟨hid, hL, hmean, hvar⟩ := hartmanWintner_hyps h
  have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  have hε : 0 < C / √2 - 1 := by rw [sub_pos, one_lt_div h2]; exact hC
  filter_upwards [h.indep.ae_eventually_abs_sum_range_le hid hL hmean hε] with ω hω
  rw [not_frequently]
  filter_upwards [hω, eventually_gt_atTop 0] with n hn hn0
  rw [hvar, sqrt_lil_factor, ← sqrt_mul_abs_xbar hn0 ω] at hn
  have hs : (0 : ℝ) < √n := Real.sqrt_pos.2 (by exact_mod_cast hn0)
  have e : (1 + (C / √2 - 1)) * (√2 * (√n * √(Real.log (Real.log n))))
      = √n * (C * √(Real.log (Real.log n))) := by field_simp; ring
  rw [e] at hn
  exact not_lt.2 (le_of_mul_le_mul_left hn hs)

/-- **Section 6, what the law of the iterated logarithm gives.** For independent `N(0, 1)`
observations and every `C < √2`, almost surely `√n |x̄_n|` exceeds `C √(log log n)` for infinitely
many `n`. -/
theorem lil_infinitely_often (h : IsIIDNormal P X 0 1) {C : ℝ} (hC : C < √2) :
    ∀ᵐ ω ∂P, ∃ᶠ n : ℕ in atTop, C * √(Real.log (Real.log n)) < √n * |xbar X n ω| := by
  obtain ⟨hid, hL, hmean, hvar⟩ := hartmanWintner_hyps h
  have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  obtain ⟨C', hC', hC2⟩ := exists_between hC
  have hε : 0 < 1 - C' / √2 := by rw [sub_pos, div_lt_one h2]; exact hC2
  filter_upwards [h.indep.ae_frequently_sum_range_ge hid hL hmean hε] with ω hω
  refine (hω.and_eventually (eventually_loglog_pos.and (eventually_gt_atTop 0))).mono ?_
  rintro n ⟨hn, hll, hn0⟩
  have hs : (0 : ℝ) < √n := Real.sqrt_pos.2 (by exact_mod_cast hn0)
  have hl : 0 < √(Real.log (Real.log n)) := Real.sqrt_pos.2 hll
  have hn' := hn.trans (le_abs_self _)
  rw [hvar, sqrt_lil_factor, ← sqrt_mul_abs_xbar hn0 ω] at hn'
  have e : (1 - (1 - C' / √2)) * (√2 * (√n * √(Real.log (Real.log n))))
      = √n * (C' * √(Real.log (Real.log n))) := by field_simp; ring
  rw [e] at hn'
  exact (mul_lt_mul_of_pos_right hC' hl).trans_le (le_of_mul_le_mul_left hn' hs)

/-- **Section 6, the lower bound on a Bayes boundary.** Let the observations be independent
`N(0, 1)` under `H₀`, and let `B` be the Bayes factor against any alternative. Suppose the test
rejects whenever `√n |x̄_n| > b n`, and rejection always means a Bayes factor of at least `K > 1`.
Then for every `c < √2` the boundary exceeds `c √(log log n)` for infinitely many `n`. -/
theorem bayes_boundary_ge {ℱ : Filtration ℕ mΩ} {Q : Measure Ω} [IsProbabilityMeasure Q]
    {B : ℕ → Ω → ℝ} (hX : IsIIDNormal P X 0 1) (h : IsBayesFactor ℱ P Q B) {K : ℝ} (hK : 1 < K)
    {b : ℕ → ℝ} (hb : ∀ n ω, b n < √n * |xbar X n ω| → K ≤ B n ω) {c : ℝ} (hc : c < √2) :
    ∃ᶠ n : ℕ in atTop, c * √(Real.log (Real.log n)) < b n := by
  have hP : IsProbabilityMeasure P := hX.indep.isProbabilityMeasure
  by_contra hcon
  rw [not_frequently] at hcon
  -- the test then rejects almost surely under `H₀`
  set τ : Ω → WithTop ℕ := firstTime fun n => {ω | K ≤ B n ω} with hτdef
  have hS : ∀ n, MeasurableSet[ℱ n] {ω | K ≤ B n ω} := fun n => h.measurable n measurableSet_Ici
  have hτ : IsStoppingTime ℱ τ := (isStoppingTime_firstTime hS 0).1
  have hstop : ∀ᵐ ω ∂P, τ ω ≠ ⊤ := by
    filter_upwards [lil_infinitely_often hX hc] with ω hω
    obtain ⟨n, hn, hle⟩ := (hω.and_eventually hcon).exists
    exact firstTime_ne_top_iff.2 ⟨n, hb n ω ((not_lt.1 hle).trans_lt hn)⟩
  -- but by change of measure it rejects with probability at most `1/K`
  have key := h.change_of_measure hτ MeasurableSet.univ
  rw [Set.univ_inter] at key
  have hm : MeasurableSet {ω | τ ω ≠ ⊤} := hτ.measurableSet_eq_top.compl
  have hone : P {ω | τ ω ≠ ⊤} = 1 := (prob_compl_eq_zero_iff hm).1 (mem_ae_iff.1 hstop)
  have hge : ENNReal.ofReal K * P {ω | τ ω ≠ ⊤} ≤ Q {ω | τ ω ≠ ⊤} := by
    rw [key, ← setLIntegral_const]
    refine setLIntegral_mono' hm fun ω hω => ENNReal.ofReal_le_ofReal ?_
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 (show τ ω ≠ ⊤ from hω)
    rw [stoppedValue_of_eq ht.symm]
    exact mem_of_firstTime_eq (S := fun n => {ω | K ≤ B n ω}) ht.symm
  rw [hone, mul_one] at hge
  have := hge.trans prob_le_one
  rw [ENNReal.ofReal_le_one] at this
  linarith

/-- **A Bayes test with such a boundary.** Under `H₁` the mean is `δ` or `−δ`, with probability
`1/2` each. For `K > 0`, crossing `(δ/2)√n + log(2K)/(δ√n)` gives a Bayes factor of at least `K`. -/
theorem two_point_boundary {δ K : ℝ} (hδ : 0 < δ) (hK : 0 < K) (n : ℕ) (ω : Ω)
    (hn : δ / 2 * √n + Real.log (2 * K) / (δ * √n) < √n * |xbar X n ω|) :
    K ≤ 1 / 2 * normalBF δ X n ω + 1 / 2 * normalBF (-δ) X n ω := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp at hn
  have hN : (0 : ℝ) < n := by exact_mod_cast hn0
  have h2K : 0 < 2 * K := by linarith
  have p1 : 0 < normalBF δ X n ω := Real.exp_pos _
  have p2 : 0 < normalBF (-δ) X n ω := Real.exp_pos _
  rcases le_total 0 (xbar X n ω) with hx | hx
  · rw [abs_of_nonneg hx] at hn
    have : 2 * K < normalBF δ X n ω := (bf1_boundary hN hδ h2K).2 hn
    linarith
  · rw [abs_of_nonpos hx] at hn
    have h := (bf1_boundary hN hδ h2K).2 hn
    have e : normalBF (-δ) X n ω = Real.exp (n / 2 * δ * (2 * -xbar X n ω - δ)) := by
      unfold normalBF; congr 1; ring
    rw [← e] at h
    linarith

end DengLuChen
end ExperimentLib
