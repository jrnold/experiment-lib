module

public import ExperimentLib.Papers.Wald1945.Examples
public import ExperimentLib.Papers.Wald1945.Counterexamples
public import ExperimentLib.Papers.Wald1945.Mixture
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Wald (1945): satisfiability witnesses

Each SPRT theorem applied to the Bernoulli model of `bernoulli_sprt_witness`, with every
hypothesis discharged: i.i.d. `Bernoulli(1/4)` observations under `H₀` (`P₀`) and
`Bernoulli(3/4)` under `H₁` (`P₁`), the binomial log-likelihood ratio `z₀`, its walk `Z`, and the
SPRT `τ` with thresholds `a = −1`, `b = 1`. Under `P₀`, `E e^{z₀} = 1`, `E z₀ = −(log 3)/2 < 0`,
the test terminates and `E N < ∞`.

## Main results

One `*_model` theorem per alias: the SPRT error bounds (3.12)–(3.21) and (3.26)–(3.30), the
binomial `δ`, `η`, `ξ`, `ξ'` ((3.49)–(3.52), (4.15)–(4.16)), the binomial SPRT (5.2)–(5.5), the
SPRT against a two-point mixture ((6.1)–(6.5), where the observations are dependent),
termination (3.11), the fundamental identity (3.31)–(3.37) and (4.35), Wald's identity
(4.1)–(4.5) and Lemma 2, the ASN identity and bounds (4.6)–(4.14), the truncation bounds
(4.53)–(4.66), the change of measure (§3.2, (4.71)–(4.74)) and the lower bound on `E N` of the
Theorem of §4.7.

## References

* [wald1945]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

open ExperimentLib.Probability
open ExperimentLib.Probability.StoppingRule
open ExperimentLib.Statistics.Sequential

namespace ExperimentLib
namespace Wald1945
namespace WitnessApplied

instance : IsProbabilityMeasure (bernoulli (1 / 4)) :=
  isProbabilityMeasure_bernoulli (by norm_num) (by norm_num)

instance : IsProbabilityMeasure (bernoulli (3 / 4)) :=
  isProbabilityMeasure_bernoulli (by norm_num) (by norm_num)

/-- `H₀`: i.i.d. `Bernoulli(1/4)`. -/
noncomputable abbrev P₀ : Measure (ℕ → Bool) := iidModel (bernoulli (1 / 4))

/-- `H₁`: i.i.d. `Bernoulli(3/4)`. -/
noncomputable abbrev P₁ : Measure (ℕ → Bool) := iidModel (bernoulli (3 / 4))

/-- The binomial log-likelihood ratio. -/
noncomputable abbrev z₀ : Bool → ℝ := bernoulliLLR (1 / 4) (3 / 4)

lemma hz₀ : Measurable z₀ := measurable_of_finite _

/-- The log-likelihood-ratio walk `Z_n = ∑_{i<n} z₀(xᵢ)`. -/
noncomputable abbrev Z : ℕ → (ℕ → Bool) → ℝ := walk coord z₀

lemma hL : ∀ k n, k ≤ n → Measurable[pastSigma (coord (α := Bool)) n] (Z k) :=
  fun _ _ h => measurable_pastSigma_sum coord hz₀ h

/-- The SPRT with `a = −1`, `b = 1`. -/
noncomputable abbrev τ : StoppingRule (coord (α := Bool)) := exitRule coord hz₀ (-1) 1

/-- The same SPRT, written as `sprt`. -/
noncomputable abbrev S : StoppingRule (coord (α := Bool)) := sprt coord Z hL (-1) 1

lemma hR1 : ∀ n, MeasurableSet[pastSigma (coord (α := Bool)) n] (acceptOne Z 1 n) :=
  measurableSet_acceptOne hL

/-- **Eqs. (3.1)–(3.10) applied**: the walk is a log-likelihood-ratio process of `H₁` against
`H₀`. -/
theorem isLogLRProcess_model : IsLogLRProcess P₀ P₁ coord Z :=
  iid_isLogLRProcess hz₀ (bernoulli_withDensity (by norm_num) (by norm_num) (by norm_num)
    (by norm_num))

lemma hpos (p : ℝ) (hp : 0 < p) [IsProbabilityMeasure (bernoulli p)] :
    iidModel (bernoulli p) {ω | z₀ (coord 0 ω) ≠ 0} ≠ 0 :=
  iidModel_measure_ne_zero_ne_zero (bernoulli_llr_ne_zero (by norm_num) (by norm_num)
    (by norm_num)) (by simp [bernoulli, hp])

/-- **Eq. (3.11) applied** under `H₀`: the SPRT terminates almost surely. -/
theorem measure_exit_eq_top_model : P₀ {ω | τ.stopTime ω = ⊤} = 0 :=
  measure_exit_eq_top measurable_coord (iIndepFun_coord _) (identDistrib_coord _)
    (hpos (1 / 4) (by norm_num))

/-- **Eq. (3.11) applied** under `H₁`. -/
theorem measure_exit_eq_top_model₁ : P₁ {ω | τ.stopTime ω = ⊤} = 0 :=
  measure_exit_eq_top measurable_coord (iIndepFun_coord _) (identDistrib_coord _)
    (hpos (3 / 4) (by norm_num))

/-- `E N < ∞` under `H₀`. -/
lemma hN₀ : ∫⁻ ω, (τ.stopTime ω : ℝ≥0∞) ∂P₀ ≠ ⊤ :=
  lintegral_exit_ne_top measurable_coord (iIndepFun_coord _) (identDistrib_coord _)
    (hpos (1 / 4) (by norm_num))

lemma hzi : Integrable (fun ω => z₀ (coord 0 ω)) P₀ := by
  have h : Integrable z₀ (P₀.map (coord 0)) := by
    rw [Measure.infinitePi_map_eval]
    exact Integrable.of_finite
  exact h.comp_measurable (measurable_coord 0)

lemma hφ : ∫⁻ ω, ENNReal.ofReal (Real.exp (1 * z₀ (coord 0 ω))) ∂P₀ = 1 := by
  rw [← lintegral_map (f := fun x => ENNReal.ofReal (Real.exp (1 * z₀ x)))
    (measurable_of_finite _) (measurable_coord 0), Measure.infinitePi_map_eval]
  exact bernoulli_lintegral_exp_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma integral_z₀ : ∫ ω, z₀ (coord 0 ω) ∂P₀ = ∫ x, z₀ x ∂bernoulli (1 / 4) := by
  rw [← integral_map (measurable_coord 0).aemeasurable
    (measurable_of_finite z₀).aestronglyMeasurable, Measure.infinitePi_map_eval]

/-- Under `H₀`, `E z₀ = (log 3)/4 + (3/4) log(1/3) < 0`. -/
lemma hneg : ∫ ω, z₀ (coord 0 ω) ∂P₀ < 0 := by
  haveI : ∀ (c : ℝ) (b : Bool), IsFiniteMeasure (ENNReal.ofReal c • Measure.dirac b) :=
    fun c b => ⟨by simp [ENNReal.ofReal_lt_top]⟩
  rw [integral_z₀, bernoulli, integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp only [z₀, bernoulliLLR, smul_eq_mul]
  have h3 : (3 / 4 : ℝ) / (1 / 4) = 3 := by norm_num
  have h13 : (1 - 3 / 4 : ℝ) / (1 - 1 / 4) = 3⁻¹ := by norm_num
  rw [h3, h13, Real.log_inv, ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal (by norm_num)]
  have := Real.log_pos (by norm_num : (1 : ℝ) < 3)
  linarith

/-! ### Error bounds (§3.2, §6) -/

/-- **Eq. (3.12) applied.** -/
theorem sprt_accept_one_le_model :
    ENNReal.ofReal (Real.exp 1) * P₀ (stoppedEvent S (acceptOne Z 1)) ≤
      P₁ (stoppedEvent S (acceptOne Z 1)) :=
  sprt_accept_one_le isLogLRProcess_model measurable_coord

/-- **Eq. (3.13) applied.** -/
theorem sprt_accept_zero_le_model :
    P₁ (stoppedEvent S (acceptZero Z (-1))) ≤
      ENNReal.ofReal (Real.exp (-1)) * P₀ (stoppedEvent S (acceptZero Z (-1))) :=
  sprt_accept_zero_le isLogLRProcess_model measurable_coord

/-- **Eqs. (3.14)–(3.21) applied**: `A α ≤ 1 − β` and `β ≤ B(1 − α)`. -/
theorem sprt_error_bounds_model :
    Real.exp 1 * P₀.real (stoppedEvent S (acceptOne Z 1)) ≤
        1 - P₁.real (stoppedEvent S (acceptZero Z (-1))) ∧
      P₁.real (stoppedEvent S (acceptZero Z (-1))) ≤
        Real.exp (-1) * (1 - P₀.real (stoppedEvent S (acceptOne Z 1))) :=
  sprt_error_bounds isLogLRProcess_model measurable_coord (by norm_num) measure_exit_eq_top_model
    measure_exit_eq_top_model₁

/-- **§3.2 (dependent observations) applied**: the same bounds from the theorem for any
log-likelihood-ratio process, which does not ask for termination. -/
theorem sprt_error_bounds'_model :
    Real.exp 1 * P₀.real (stoppedEvent S (acceptOne Z 1)) ≤
        1 - P₁.real (stoppedEvent S (acceptZero Z (-1))) ∧
      P₁.real (stoppedEvent S (acceptZero Z (-1))) ≤
        Real.exp (-1) * (1 - P₀.real (stoppedEvent S (acceptOne Z 1))) :=
  sprt_error_bounds' isLogLRProcess_model measurable_coord (by norm_num)

/-- **Eqs. (3.26)–(3.30) applied** with targets `α = β = 1/20`. -/
theorem sprt_errors_le_of_wald_thresholds_model :
    type_of% (sprt_errors_le_of_wald_thresholds (hL := hL) isLogLRProcess_model measurable_coord
      (by norm_num : (0 : ℝ) < 1 / 20) (by norm_num : (0 : ℝ) < 1 / 20) (by norm_num)) :=
  sprt_errors_le_of_wald_thresholds (hL := hL) isLogLRProcess_model measurable_coord
    (by norm_num : (0 : ℝ) < 1 / 20) (by norm_num : (0 : ℝ) < 1 / 20) (by norm_num)

/-- **Eqs. (3.26)–(3.30), monotonicity, applied**: widening `(−1, 1)` to `(−2, 2)` only lengthens
the test. -/
theorem exitRule_stopTime_mono_model (ω : ℕ → Bool) :
    τ.stopTime ω ≤ (exitRule coord hz₀ (-2) 2).stopTime ω :=
  exitRule_stopTime_mono hz₀ (by norm_num) (by norm_num) ω

/-- **§3.2 (dependent observations) and eqs. (4.71)–(4.74) applied**: the change of measure at
the stopping time, on the event of accepting `H₁`. -/
theorem measure_stoppedEvent_model :
    P₁ (stoppedEvent τ (acceptOne Z 1)) =
      ∫⁻ ω in stoppedEvent τ (acceptOne Z 1), ENNReal.ofReal (Real.exp (Z (τ.stopIndex ω) ω))
        ∂P₀ :=
  isLogLRProcess_model.measure_stoppedEvent τ measurable_coord hR1

/-! ### The fundamental identity (§3.4, §4.4) -/

/-- **Eqs. (3.31)–(3.37) applied** at the root `h = 1`. -/
theorem oc_identity_model :
    type_of% (oc_identity (hz := hz₀) measurable_coord (iIndepFun_coord (bernoulli (1 / 4)))
      (identDistrib_coord _) hφ (by norm_num : (-1 : ℝ) < 1) measure_exit_eq_top_model) :=
  oc_identity (hz := hz₀) measurable_coord (iIndepFun_coord (bernoulli (1 / 4)))
    (identDistrib_coord _) hφ (by norm_num : (-1 : ℝ) < 1) measure_exit_eq_top_model

/-- **Eqs. (3.32) and (4.35) applied** at `t = 1`, `φ(1) = 1`: `E[e^{Z_N}] = 1`. -/
theorem lintegral_exp_walk_stopped_model :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (1 * Z (τ.stopIndex ω) ω) / 1 ^ τ.stopIndex ω) ∂P₀ = 1 :=
  lintegral_exp_walk_stopped measurable_coord (iIndepFun_coord _) (identDistrib_coord _) le_rfl
    (by rw [hφ, ENNReal.ofReal_one]) measure_exit_eq_top_model

/-! ### Wald's identity and the expected sample size (§4) -/

/-- **Eqs. (4.1)–(4.5) and Lemma 2 applied**: `E Z_N = E N · E z`. -/
theorem integral_stoppedSum_model :
    ∫ ω, ∑ k ∈ range (τ.stopIndex ω), z₀ (coord k ω) ∂P₀ =
      (∫⁻ ω, (τ.stopTime ω : ℝ≥0∞) ∂P₀).toReal * ∫ ω, z₀ (coord 0 ω) ∂P₀ :=
  integral_stoppedSum τ measurable_coord (iIndepFun_coord _) (identDistrib_coord _) hz₀ hzi hN₀

/-- **Eqs. (4.6)–(4.7) applied.** -/
theorem asn_identity_model :
    type_of% (asn_identity (hz := hz₀) measurable_coord (iIndepFun_coord (bernoulli (1 / 4)))
      (identDistrib_coord _) hzi (by norm_num : (-1 : ℝ) < 1) hN₀) :=
  asn_identity (hz := hz₀) measurable_coord (iIndepFun_coord (bernoulli (1 / 4)))
    (identDistrib_coord _) hzi (by norm_num : (-1 : ℝ) < 1) hN₀

/-- The bound `M = |z₀(1)| + |z₀(0)|` on the increments. -/
noncomputable abbrev M : ℝ := |z₀ true| + |z₀ false|

lemma hzM0 : ∀ x, -M ≤ z₀ x := by
  intro x
  cases x <;> simp only [M] <;>
    linarith [neg_abs_le (z₀ true), neg_abs_le (z₀ false), abs_nonneg (z₀ true),
      abs_nonneg (z₀ false)]

lemma hzM1 : ∀ x, z₀ x ≤ M := by
  intro x
  cases x <;> simp only [M] <;>
    linarith [le_abs_self (z₀ true), le_abs_self (z₀ false), abs_nonneg (z₀ true),
      abs_nonneg (z₀ false)]

/-- **Eqs. (4.9)–(4.14) applied**, with the increments bounded by `M`. -/
theorem asn_bounds_model :
    type_of% (asn_bounds (hz := hz₀) measurable_coord (iIndepFun_coord (bernoulli (1 / 4)))
      (identDistrib_coord _) hzi (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)
      hzM0 hzM1 hN₀) :=
  asn_bounds (hz := hz₀) measurable_coord (iIndepFun_coord (bernoulli (1 / 4)))
    (identDistrib_coord _) hzi (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)
    hzM0 hzM1 hN₀

/-- Two successes take the walk to `2 log 3 > 1`, out of `(−1, 1)`. -/
lemma walk_two_true : Z 2 (fun _ => true) ∉ Set.Ioo (-1) 1 := by
  have h3 : (3 / 4 : ℝ) / (1 / 4) = 3 := by norm_num
  simp only [Z, walk, sum_range_succ, sum_range_zero, z₀, bernoulliLLR, h3, zero_add,
    Set.mem_Ioo, not_and, not_lt]
  intro _
  have h1 : 1 < Real.log 3 := (Real.lt_log_iff_exp_lt (by norm_num)).2 Real.exp_one_lt_three
  linarith

/-- **Eqs. (4.53)–(4.55), pointwise, applied**: the all-success path stops by time `2`. -/
theorem stopTime_le_of_walk_not_mem_model : τ.stopTime (fun _ => true) ≤ (2 : ℕ) :=
  stopTime_le_of_walk_not_mem walk_two_true

/-- **Eqs. (4.53)–(4.55) applied** at `n₀ = 3`. -/
theorem measure_walk_not_mem_le_model :
    P₀ {ω | Z 3 ω ∉ Set.Ioo (-1) 1} ≤ P₀ {ω | τ.stopTime ω ≤ (3 : ℕ)} :=
  measure_walk_not_mem_le P₀ hz₀ 3

/-- **Eq. (4.11) applied** on the all-success path. -/
theorem walk_stopIndex_lt_add_model :
    Z (τ.stopIndex (fun _ => true)) (fun _ => true) < 1 + M :=
  walk_stopIndex_lt_add hzM1 (by norm_num) (by norm_num)
    (ne_top_of_le_ne_top (WithTop.coe_ne_top) stopTime_le_of_walk_not_mem_model)

/-! ### The binomial examples (§3.5, §4.2, §5.2) -/

/-- **Eqs. (3.49)–(3.50) applied** at `p = p₀ = 1/4`, `p₁ = 3/4`, where `h = 1`. -/
theorem bernoulli_delta_eta_of_pos_model :
    type_of% (bernoulli_delta_eta_of_pos (p := 1 / 4) (p₀ := 1 / 4) (p₁ := 3 / 4) (h := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) :=
  bernoulli_delta_eta_of_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- **Eqs. (3.51)–(3.52) applied** at `p = p₁ = 3/4`, `p₀ = 1/4`, where `h = -1`. -/
theorem bernoulli_delta_eta_of_neg_model :
    type_of% (bernoulli_delta_eta_of_neg (p := 3 / 4) (p₀ := 1 / 4) (p₁ := 3 / 4) (h := -1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) :=
  bernoulli_delta_eta_of_neg (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- **Eqs. (4.15)–(4.16) applied** at `p = p₀ = 1/4`, `p₁ = 3/4`. -/
theorem bernoulli_xi_eq_model :
    type_of% (bernoulli_xi_eq (p := 1 / 4) (p₀ := 1 / 4) (p₁ := 3 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) :=
  bernoulli_xi_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **Eqs. (5.2)–(5.5) applied** at `p₀ = 1/4`, `p₁ = 3/4`, `α = β = 1/20`. -/
theorem binomial_sprt_model :
    type_of% (binomial_sprt (p₀ := 1 / 4) (p₁ := 3 / 4) (α := 1 / 20) (β := 1 / 20)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)) :=
  binomial_sprt (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-! ### The truncated SPRT (§4.6) -/

/-- The SPRT with `a = −3`, `b = 3`. Each step is `±log 3`, so the test can still be running after
three observations. -/
noncomputable abbrev S₃ : StoppingRule (coord (α := Bool)) := sprt coord Z hL (-3) 3

lemma measure_exit_eq_top_model₃ (p : ℝ) (hp : 0 < p)
    [IsProbabilityMeasure (bernoulli p)] :
    iidModel (bernoulli p) {ω | S₃.stopTime ω = ⊤} = 0 :=
  measure_exit_eq_top (hz := hz₀) (a := -3) (b := 3) measurable_coord (iIndepFun_coord _)
    (identDistrib_coord _) (hpos p hp)

/-- **Eq. (4.63) applied**, as an inequality between probabilities, at `n₀ = 3` with thresholds
`±3`. -/
theorem measure_truncatedRejectOne_le_of_terminates_model :
    P₀ (truncatedRejectOne S₃ Z 3 3) ≤
      P₀ (stoppedEvent S₃ (acceptOne Z 3)) +
        P₀ (S₃.cont 3 ∩ {ω | 0 < Z 3 ω ∧ Z 3 ω < 3} ∩ stoppedEvent S₃ (acceptZero Z (-3))) :=
  measure_truncatedRejectOne_le_of_terminates P₀ (by norm_num)
    (measure_exit_eq_top_model₃ (1 / 4) (by norm_num)) 3

/-- **Eq. (4.65) applied**, as an inequality between probabilities, at `n₀ = 3` with thresholds
`±3`. -/
theorem measure_truncatedAcceptZero_le_of_terminates_model :
    P₁ (truncatedAcceptZero S₃ Z (-3) 3) ≤
      P₁ (stoppedEvent S₃ (acceptZero Z (-3))) +
        P₁ (S₃.cont 3 ∩ {ω | -3 < Z 3 ω ∧ Z 3 ω ≤ 0} ∩ stoppedEvent S₃ (acceptOne Z 3)) :=
  measure_truncatedAcceptZero_le_of_terminates P₁ (by norm_num)
    (measure_exit_eq_top_model₃ (3 / 4) (by norm_num)) 3

/-- **Eq. (4.63) applied** at `n₀ = 3` with thresholds `±3`. -/
theorem truncatedRejectOne_subset_model :
    truncatedRejectOne S₃ Z 3 3 ⊆
      stoppedEvent S₃ (acceptOne Z 3) ∪ {ω | S₃.stopTime ω = ⊤} ∪
        (S₃.cont 3 ∩ {ω | 0 < Z 3 ω ∧ Z 3 ω < 3} ∩ stoppedEvent S₃ (acceptZero Z (-3))) :=
  truncatedRejectOne_subset_of_terminates (by norm_num) 3

/-- **Eq. (4.64) applied** at `n₀ = 3` with thresholds `±3`. -/
theorem measure_truncatedRejectOne_le_model :
    P₀ (truncatedRejectOne S₃ Z 3 3) ≤
      P₀ (stoppedEvent S₃ (acceptOne Z 3)) + P₀ {ω | 0 < Z 3 ω ∧ Z 3 ω < 3} :=
  measure_truncatedRejectOne_le P₀ 3

/-- **Eq. (4.65) applied** at `n₀ = 3` with thresholds `±3`. -/
theorem truncatedAcceptZero_subset_model :
    truncatedAcceptZero S₃ Z (-3) 3 ⊆
      stoppedEvent S₃ (acceptZero Z (-3)) ∪ {ω | S₃.stopTime ω = ⊤} ∪
        (S₃.cont 3 ∩ {ω | -3 < Z 3 ω ∧ Z 3 ω ≤ 0} ∩ stoppedEvent S₃ (acceptOne Z 3)) :=
  truncatedAcceptZero_subset_of_terminates (by norm_num) 3

/-- **Eq. (4.66) applied** at `n₀ = 3` with thresholds `±3`. -/
theorem measure_truncatedAcceptZero_le_model :
    P₁ (truncatedAcceptZero S₃ Z (-3) 3) ≤
      P₁ (stoppedEvent S₃ (acceptZero Z (-3))) + P₁ {ω | -3 < Z 3 ω ∧ Z 3 ω ≤ 0} :=
  measure_truncatedAcceptZero_le P₁ 3

/-! ### The Theorem of §4.7 -/

/-- **The Theorem of §4.7, (4.80), applied**: the lower bound on `E₀ N` for the SPRT, with `R`
the event of accepting `H₁`. -/
theorem div_le_expected_stopTime_model :
    type_of% (div_le_expected_stopTime measurable_coord (iIndepFun_coord (bernoulli (1 / 4)))
      (identDistrib_coord _) hz₀ hzi hneg isLogLRProcess_model τ hR1 hN₀) :=
  div_le_expected_stopTime measurable_coord (iIndepFun_coord (bernoulli (1 / 4)))
    (identDistrib_coord _) hz₀ hzi hneg isLogLRProcess_model τ hR1 hN₀

/-- **The Theorem of §4.7, (4.82), applied.** -/
theorem integral_stoppedWalk_le_model :
    type_of% (integral_stoppedWalk_le measurable_coord (iIndepFun_coord (bernoulli (1 / 4)))
      (identDistrib_coord _) hz₀ hzi isLogLRProcess_model τ hR1 hN₀) :=
  integral_stoppedWalk_le measurable_coord (iIndepFun_coord (bernoulli (1 / 4)))
    (identDistrib_coord _) hz₀ hzi isLogLRProcess_model τ hR1 hN₀

/-! ### The weighted alternative (§6.1) -/

instance : IsProbabilityMeasure (bernoulli (1 / 2)) :=
  isProbabilityMeasure_bernoulli (by norm_num) (by norm_num)

/-- The alternatives: success probability `3/4` for `θ = true` and `1/2` for `θ = false`. -/
noncomputable abbrev pAlt : Bool → ℝ
  | true => 3 / 4
  | false => 1 / 2

/-- The law of one observation given `θ`. -/
noncomputable def altKernel : Kernel Bool Bool where
  toFun θ := bernoulli (pAlt θ)
  measurable' := measurable_of_finite _

instance : IsMarkovKernel altKernel where
  isProbabilityMeasure θ := by
    cases θ
    · exact inferInstanceAs (IsProbabilityMeasure (bernoulli (1 / 2)))
    · exact inferInstanceAs (IsProbabilityMeasure (bernoulli (3 / 4)))

lemma measurable_zAlt : Measurable fun p : Bool × Bool => bernoulliLLR (1 / 4) (pAlt p.1) p.2 :=
  measurable_of_finite _

lemma altKernel_eq (θ : Bool) : altKernel θ = (bernoulli (1 / 4)).withDensity
    fun x => ENNReal.ofReal (Real.exp (bernoulliLLR (1 / 4) (pAlt θ) x)) := by
  cases θ <;> exact bernoulli_withDensity (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **Eqs. (6.1)–(6.5) and §3.2 (dependent observations) applied**: `H₀ : p = 1/4` against the
alternatives `p = 3/4` and `p = 1/2` with weight `1/2` each, thresholds `a = -1`, `b = 1`. -/
theorem mixture_sprt_model :
    type_of% (mixture_sprt (w := bernoulli (1 / 2)) measurable_zAlt altKernel_eq
      (by norm_num : (-1 : ℝ) < 1)) :=
  mixture_sprt (w := bernoulli (1 / 2)) measurable_zAlt altKernel_eq (by norm_num : (-1 : ℝ) < 1)

/-- **Eq. (6.1) applied**: the mixture ratio of `mixture_sprt_model` is a log-likelihood-ratio
process. -/
theorem isLogLRProcess_mixtureWalk_model :
    IsLogLRProcess P₀ (mixtureModel (bernoulli (1 / 2)) altKernel) coord
      (mixtureWalk (bernoulli (1 / 2)) fun θ => bernoulliLLR (1 / 4) (pAlt θ)) :=
  isLogLRProcess_mixtureWalk measurable_zAlt altKernel_eq

end WitnessApplied
end Wald1945
end ExperimentLib
