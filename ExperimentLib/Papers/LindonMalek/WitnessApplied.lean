/-
Satisfiability witnesses for Lindon & Malek (arXiv:2011.03567v2): each theorem applied to a
concrete model, with every hypothesis discharged.

The models come from `Witness.lean`, with two categories (`ι = Fin 2`) and the uniform prior
`α = (1, 1)`.
* `μC`: independent `Multinomial(1, θ)` observations `X n ω = ω n` with `θ = (1/2, 1/2)` (from
  `exists_isIIDCat`). It feeds Theorems 2.1–2.4, Corollary 2.5, Eq. (7) and the remark after
  Theorem 2.3 (against the null `θ₀ = (1/4, 3/4)`).
* `μS`: the same observations with law `σ_ρ(δ)`, `ρ = (1, 1)` and `δ = 0` (from
  `exists_isIIDCat_softmax`). It feeds Theorem 3.1, Corollary 3.2, the composite test and
  Eq. (15), with `H = {0}`.
The deterministic results are applied to small explicit inputs.
-/
module

public import ExperimentLib.Papers.LindonMalek.Asymptotic
public import ExperimentLib.Papers.LindonMalek.Programs
public import ExperimentLib.Papers.LindonMalek.Witness

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped ENNReal Topology

namespace ExperimentLib
namespace LindonMalek
namespace WitnessApplied

open Statistics.Sequential

/-! ### The model -/

/-- The observations: the coordinates. -/
abbrev X : ℕ → (ℕ → Fin 2) → Fin 2 := fun n ω => ω n

/-- The uniform Dirichlet prior `α = (1, 1)`. -/
abbrev α₁ : Fin 2 → ℝ := ![1, 1]

/-- The uniform categorical law `θ = (1/2, 1/2)`. -/
noncomputable abbrev θh : Fin 2 → ℝ := ![1 / 2, 1 / 2]

/-- A null `θ₀ = (1/4, 3/4)` different from `θh`. -/
noncomputable abbrev θq : Fin 2 → ℝ := ![1 / 4, 3 / 4]

/-- The weights `ρ = (1, 1)`. -/
abbrev ρ₁ : Fin 2 → ℝ := ![1, 1]

lemma hα : ∀ i, 0 < α₁ i := fun i => by fin_cases i <;> simp

lemma hρ : ∀ i, 0 < ρ₁ i := fun i => by fin_cases i <;> simp

lemma hθ_pos : ∀ j, 0 < θh j := fun j => by fin_cases j <;> norm_num

lemma hθ_one : ∑ j, θh j = 1 := by norm_num [Fin.sum_univ_two]

lemma hθq_pos : ∀ j, 0 < θq j := fun j => by fin_cases j <;> norm_num

lemma hθq_one : ∑ j, θq j = 1 := by norm_num [Fin.sum_univ_two]

lemma hne : θh ≠ θq := fun h => by have := congrFun h 0; norm_num at this

/-- Independent `Multinomial(1, (1/2, 1/2))` observations. -/
noncomputable def μC : Measure (ℕ → Fin 2) :=
  (exists_isIIDCat (fun j => (hθ_pos j).le) hθ_one).choose

instance : IsProbabilityMeasure μC :=
  (exists_isIIDCat (fun j => (hθ_pos j).le) hθ_one).choose_spec.1

lemma hC : IsIIDCat μC X θh :=
  (exists_isIIDCat (fun j => (hθ_pos j).le) hθ_one).choose_spec.2

/-- Independent observations with law `σ_ρ(0)`, `ρ = (1, 1)`. -/
noncomputable def μS : Measure (ℕ → Fin 2) := (exists_isIIDCat_softmax hρ 0).choose

instance : IsProbabilityMeasure μS := (exists_isIIDCat_softmax hρ 0).choose_spec.1

lemma hS : IsIIDCat μS X (softmaxρ ρ₁ 0) := (exists_isIIDCat_softmax hρ 0).choose_spec.2

/-! ### §2 -/

/-- Eq. (4) unrolled, for the coordinate process. -/
theorem bfProc_eq_predLR_model :
    bfProc α₁ θh X = predLR (fun n ω => pred α₁ (counts X n ω)) θh X :=
  bfProc_eq_predLR hα θh X

/-- Theorem 2.1 under the uniform null. -/
theorem martingale_bfProc_model : Martingale (bfProc α₁ θh X) (catFiltration X hC.meas) μC :=
  martingale_bfProc hC hθ_pos hα

/-- Lemma A.1 for the Bayes factor process, a nonnegative martingale. -/
theorem ville_maximal_model :
    μC.real {ω | ∃ n, 2 ≤ bfProc α₁ θh X n ω} ≤ μC[bfProc α₁ θh X 0] / 2 :=
  ville_maximal martingale_bfProc_model.supermartingale
    (fun n ω => bfProc_nonneg hα (fun j => (hθ_pos j).le) X n ω) two_pos

/-- Lemma A.1 as printed, with `Z_0 = 1`. -/
theorem ville_maximal_of_const_model :
    μC.real {ω | ∃ n, 2 ≤ bfProc α₁ θh X n ω} ≤ 1 / 2 :=
  ville_maximal_of_const martingale_bfProc_model.supermartingale
    (fun n ω => bfProc_nonneg hα (fun j => (hθ_pos j).le) X n ω) (bfProc_zero hα θh X)
    two_pos

/-- Theorem 2.2 at `u = 1/2`. -/
theorem measure_exists_le_bfProc_le_model :
    μC {ω | ∃ n, 1 / (1 / 2 : ℝ) ≤ bfProc α₁ θh X n ω} ≤ ENNReal.ofReal (1 / 2) :=
  measure_exists_le_bfProc_le hC hα (by norm_num)

/-- Eq. (7): the sequential p-value is anytime valid. -/
theorem isAnytimeValid_seqP_model : IsAnytimeValid μC (seqP (bfProc α₁ θh X)) :=
  isAnytimeValid_seqP hC hα

/-- Theorem 2.3 with `θ = θ₀`. -/
theorem tendsto_log_bfProc_div_model :
    ∀ᵐ ω ∂μC, Tendsto (fun n : ℕ => log (bfProc α₁ θh X n ω) / n) atTop
      (𝓝 (catKL θh θh)) :=
  tendsto_log_bfProc_div hC hα fun j _ => hθ_pos j

/-- Remark after Theorem 2.3: power one against the null `θ₀ = (1/4, 3/4)`. -/
theorem ae_exists_le_bfProc_model :
    ∀ᵐ ω ∂μC, ∃ n, 1 / (1 / 2 : ℝ) ≤ bfProc α₁ θq X n ω :=
  ae_exists_le_bfProc hC hα (fun j => (hθq_pos j).le) hθq_one (fun j _ => hθq_pos j) hne
    (by norm_num)

/-- Theorem 2.4 at `u = 1/2`. -/
theorem confSet_coverage_of_nonneg_model :
    1 - 1 / 2 ≤ μC.real {ω | ∀ n, θh ∈ confSet α₁ (1 / 2) (counts X n ω)} :=
  confSet_coverage_of_nonneg hC hα (by norm_num)

/-- Corollary 2.5 at `u = 1/2`. -/
theorem jInterval_coverage_model :
    1 - 1 / 2 ≤ μC.real {ω | ∀ i, ∀ n, θh i ∈
      Set.Icc (jLower α₁ (1 / 2) (counts X n ω) i) (jUpper α₁ (1 / 2) (counts X n ω) i)} :=
  jInterval_coverage hC hα (by norm_num)

/-- Eq. (11) before any data, where `C_0(1/2)` contains `θh`. -/
theorem sSup_closedConfSet_eq_jUpper_model :
    sSup ((fun θ : Fin 2 → ℝ => θ 0) '' closedConfSet α₁ (1 / 2) 0) = jUpper α₁ (1 / 2) 0 0 :=
  sSup_closedConfSet_eq_jUpper hα (by norm_num)
    (mem_confSet_zero hα (by norm_num) (fun j => (hθ_pos j).le) hθ_one) 0

/-! ### §3 -/

/-- Eq. (12) for one unit at a constant time effect. -/
theorem first_success_arm_prob_eq_model :
    ∑ k ∈ range 1, noSucc (fun l => ∑ j, ρ₁ j * (exp ((fun _ : ℕ => (0 : ℝ)) l) *
        exp ((0 : Fin 2 → ℝ) j))) k *
        (ρ₁ 0 * (exp ((fun _ : ℕ => (0 : ℝ)) k) * exp ((0 : Fin 2 → ℝ) 0))) =
      softmaxρ ρ₁ 0 0 * (1 - noSucc (fun l => ∑ j, ρ₁ j * (exp ((fun _ : ℕ => (0 : ℝ)) l) *
        exp ((0 : Fin 2 → ℝ) j))) 1) :=
  first_success_arm_prob_eq ρ₁ 0 (by norm_num [Fin.sum_univ_two]) (fun _ => 0) 1 0

/-- Theorem 3.1 at `u = 1/2`. -/
theorem contrastSet_coverage_model :
    1 - 1 / 2 ≤ μS.real {ω | ∀ n, (0 : Fin 2 → ℝ) ∈ contrastSet ρ₁ α₁ (1 / 2) (counts X n ω)} :=
  contrastSet_coverage hS hα (by norm_num)

/-- Corollary 3.2 at `u = 1/2`. -/
theorem contrast_interval_coverage_model :
    1 - 1 / 2 ≤ μS.real {ω | ∀ a : Fin 2 → ℝ, ∑ i, a i = 0 → ∀ n,
      lLower ρ₁ α₁ (1 / 2) (counts X n ω) a ≤ ((∑ i, a i * (0 : Fin 2 → ℝ) i : ℝ) : EReal) ∧
        ((∑ i, a i * (0 : Fin 2 → ℝ) i : ℝ) : EReal) ≤ lUpper ρ₁ α₁ (1 / 2) (counts X n ω) a} :=
  contrast_interval_coverage hS hα (by norm_num)

/-- §3, composite hypotheses: the test of `H = {0}` at `u = 1/2`. -/
theorem composite_test_model :
    μS {ω | ∃ n, {(0 : Fin 2 → ℝ)} ∩ contrastSet ρ₁ α₁ (1 / 2) (counts X n ω) = ∅} ≤
      ENNReal.ofReal (1 / 2) :=
  composite_test hS hα (by norm_num) rfl

/-- Eq. (15) repaired: the composite p-value for `H = {0}` at `u = 1/2`. -/
theorem pComp_valid_model :
    μS {ω | ∃ n, pComp ρ₁ α₁ {(0 : Fin 2 → ℝ)} (counts X n ω) ≤ 1 / 2} ≤
      ENNReal.ofReal (1 / 2) :=
  pComp_valid hρ hS hα rfl (by norm_num) (by norm_num)

end WitnessApplied
end LindonMalek
end ExperimentLib
