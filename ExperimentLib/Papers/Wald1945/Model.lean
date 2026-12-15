module

public import ExperimentLib.Statistics.Sequential.SPRT
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProductMeasure

/-!
# Wald (1945): the i.i.d. model and a Bernoulli witness

The setting of [wald1945] §3–§4: observations `x₁, x₂, …` i.i.d. with law `μ₀` under `H₀` and
`μ₁` under `H₁`, where `μ₁` has density `e^z` with respect to `μ₀`. We realize it on the
sequence space `ℕ → α` with the product measures, and check every hypothesis of the general
SPRT theorems on a Bernoulli example (so they are not vacuous).

## Main definitions

* `iidModel μ`: the product law of an i.i.d. sequence with marginal `μ`.
* `bernoulli p`: the law on `Bool` with `P(true) = p`.
* `bernoulliLLR p₀ p₁`: the log-likelihood ratio `z` of Wald's binomial example (§3.5, §4.2).

## Main results

* `iid_isLogLRProcess`: in the i.i.d. model the walk `∑ z(xᵢ)` is a log-likelihood-ratio
  process (Wald's `Z_n = log(p₁ₙ/p₀ₙ)`, (3.1)–(3.3)).
* `bernoulli_withDensity`: `bernoulli p₁ = bernoulli p₀ · e^z` for the binomial `z`.
* `bernoulli_sprt_witness`: for `p₀ = 1/4`, `p₁ = 3/4`, every hypothesis of
  `sprt_error_bounds` holds; the SPRT terminates under both hypotheses and has finite expected
  sample size.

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

variable {α : Type*} [MeasurableSpace α]

/-- The law of an i.i.d. sequence with marginal `μ`. -/
noncomputable abbrev iidModel (μ : Measure α) [IsProbabilityMeasure μ] : Measure (ℕ → α) :=
  Measure.infinitePi fun _ : ℕ => μ

/-- The coordinate observations. -/
abbrev coord : ℕ → (ℕ → α) → α := fun n ω => ω n

theorem measurable_coord (n : ℕ) : Measurable (coord (α := α) n) := measurable_pi_apply n

theorem iIndepFun_coord (μ : Measure α) [IsProbabilityMeasure μ] :
    iIndepFun (coord (α := α)) (iidModel μ) :=
  iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id

theorem identDistrib_coord (μ : Measure α) [IsProbabilityMeasure μ] (n : ℕ) :
    IdentDistrib (coord n) (coord 0) (iidModel μ) (iidModel μ) where
  aemeasurable_fst := (measurable_coord n).aemeasurable
  aemeasurable_snd := (measurable_coord 0).aemeasurable
  map_eq := by
    rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]

/-- **The i.i.d. likelihood ratio** ((3.1)–(3.3)): if `μ₁ = e^z · μ₀`, the walk
`Z_n = ∑_{i<n} z(xᵢ)` is a log-likelihood-ratio process of `H₁` against `H₀`. -/
theorem iid_isLogLRProcess {μ₀ μ₁ : Measure α} [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure μ₁] {z : α → ℝ} (hz : Measurable z)
    (h : μ₁ = μ₀.withDensity fun x => ENNReal.ofReal (Real.exp (z x))) :
    IsLogLRProcess (iidModel μ₀) (iidModel μ₁) coord (walk coord z) :=
  isLogLRProcess_walk measurable_coord (iIndepFun_coord μ₀) (iIndepFun_coord μ₁) hz
    fun n => by
      rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]
      exact h

/-! ### Bernoulli observations -/

/-- The law on `Bool` with `P(true) = p`. -/
noncomputable def bernoulli (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

theorem isProbabilityMeasure_bernoulli {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    IsProbabilityMeasure (bernoulli p) := by
  constructor
  simp only [bernoulli, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add h0 (by linarith)]
  simp

/-- Wald's binomial log-likelihood ratio: `z = log(p₁/p₀)` on a success and
`log((1-p₁)/(1-p₀))` on a failure ((3.49)–(3.50), (4.15)–(4.16)). -/
noncomputable def bernoulliLLR (p₀ p₁ : ℝ) : Bool → ℝ
  | true => Real.log (p₁ / p₀)
  | false => Real.log ((1 - p₁) / (1 - p₀))

/-- `bernoulli p₁` has density `e^z` with respect to `bernoulli p₀`. -/
theorem bernoulli_withDensity {p₀ p₁ : ℝ} (h0 : 0 < p₀) (h0' : p₀ < 1) (h1 : 0 < p₁)
    (h1' : p₁ < 1) :
    bernoulli p₁ = (bernoulli p₀).withDensity
      fun x => ENNReal.ofReal (Real.exp (bernoulliLLR p₀ p₁ x)) := by
  rw [bernoulli, bernoulli, withDensity_add_measure, withDensity_smul_measure,
    withDensity_smul_measure, dirac_withDensity, dirac_withDensity, smul_smul, smul_smul]
  simp only [bernoulliLLR]
  rw [Real.exp_log (div_pos h1 h0), Real.exp_log (div_pos (by linarith) (by linarith)),
    ← ENNReal.ofReal_mul h0.le, ← ENNReal.ofReal_mul (by linarith),
    mul_div_cancel₀ _ h0.ne', mul_div_cancel₀ _ (by linarith : (1 - p₀) ≠ 0)]

/-- The binomial `z` is not almost surely zero when `p₀ ≠ p₁`. -/
theorem bernoulli_llr_ne_zero {p₀ p₁ : ℝ} (h0 : 0 < p₀) (h1 : 0 < p₁) (hne : p₀ ≠ p₁) :
    bernoulliLLR p₀ p₁ true ≠ 0 := by
  simp only [bernoulliLLR]
  intro h
  rcases Real.log_eq_zero.1 h with h | h | h
  · exact (div_pos h1 h0).ne' h
  · exact hne ((div_eq_one_iff_eq h0.ne').1 h).symm
  · linarith [div_pos h1 h0]

/-- If `z(true) ≠ 0` and `true` has positive mass, `z(x₀) ≠ 0` with positive probability. -/
theorem iidModel_measure_ne_zero_ne_zero {μ : Measure Bool} [IsProbabilityMeasure μ]
    {z : Bool → ℝ} (hz : z true ≠ 0) (hμ : μ {true} ≠ 0) :
    iidModel μ {ω | z (coord 0 ω) ≠ 0} ≠ 0 := by
  have hsub : coord 0 ⁻¹' {true} ⊆ {ω | z (coord 0 ω) ≠ 0} := by
    intro ω hω
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω
    simp only [Set.mem_ofPred_eq, hω]
    exact hz
  refine fun h0 => hμ ?_
  have h := measure_mono_null hsub h0
  rwa [← Measure.map_apply (measurable_coord 0) (measurableSet_singleton true),
    Measure.infinitePi_map_eval] at h

/-- **A witness for the SPRT hypotheses.** With `p₀ = 1/4` and `p₁ = 3/4`, the coordinate
process is i.i.d. under both laws, the walk is a log-likelihood-ratio process, the SPRT
terminates under both hypotheses, and its expected sample size under `H₀` is finite. Every
hypothesis of `sprt_error_bounds` and `integral_stoppedWalk_le` is satisfiable. -/
theorem bernoulli_sprt_witness (a b : ℝ) :
    have := isProbabilityMeasure_bernoulli (p := 1 / 4) (by norm_num) (by norm_num)
    have := isProbabilityMeasure_bernoulli (p := 3 / 4) (by norm_num) (by norm_num)
    IsLogLRProcess (iidModel (bernoulli (1 / 4))) (iidModel (bernoulli (3 / 4))) coord
        (walk coord (bernoulliLLR (1 / 4) (3 / 4))) ∧
      iidModel (bernoulli (1 / 4))
          {ω | (exitRule coord (measurable_of_finite (bernoulliLLR (1 / 4) (3 / 4))) a b).stopTime
            ω = ⊤} = 0 ∧
      iidModel (bernoulli (3 / 4))
          {ω | (exitRule coord (measurable_of_finite (bernoulliLLR (1 / 4) (3 / 4))) a b).stopTime
            ω = ⊤} = 0 ∧
      ∫⁻ ω, ((exitRule coord (measurable_of_finite (bernoulliLLR (1 / 4) (3 / 4))) a b).stopTime
          ω : ℝ≥0∞) ∂iidModel (bernoulli (1 / 4)) ≠ ⊤ := by
  have := isProbabilityMeasure_bernoulli (p := 1 / 4) (by norm_num) (by norm_num)
  have := isProbabilityMeasure_bernoulli (p := 3 / 4) (by norm_num) (by norm_num)
  have hz := measurable_of_finite (bernoulliLLR (1 / 4) (3 / 4))
  have hne := bernoulli_llr_ne_zero (p₀ := 1 / 4) (p₁ := 3 / 4) (by norm_num) (by norm_num)
    (by norm_num)
  have hpos : ∀ p : ℝ, 0 < p → ∀ [IsProbabilityMeasure (bernoulli p)],
      iidModel (bernoulli p) {ω | bernoulliLLR (1 / 4) (3 / 4) (coord 0 ω) ≠ 0} ≠ 0 :=
    fun p hp _ => iidModel_measure_ne_zero_ne_zero hne (by simp [bernoulli, hp])
  refine ⟨iid_isLogLRProcess hz (bernoulli_withDensity (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)), ?_, ?_, ?_⟩
  · exact measure_exit_eq_top measurable_coord (iIndepFun_coord _) (identDistrib_coord _)
      (hpos (1 / 4) (by norm_num))
  · exact measure_exit_eq_top measurable_coord (iIndepFun_coord _) (identDistrib_coord _)
      (hpos (3 / 4) (by norm_num))
  · exact lintegral_exit_ne_top measurable_coord (iIndepFun_coord _) (identDistrib_coord _)
      (hpos (1 / 4) (by norm_num))

end Wald1945
end ExperimentLib
