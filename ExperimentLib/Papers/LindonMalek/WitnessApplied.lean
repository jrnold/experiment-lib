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
* `μB`: units with arm and outcome uniform on `Fin 2 × Bool`, the model of §3 with `ρ = (1/2, 1/2)`,
  `δ = 0` and success probability `1/2`. It feeds Eq. (12).
* Two independent unit-rate Poisson processes (from `exists_independent_poisson`) feed Theorem 4.1
  and Lemmas A.2 and A.3.
The deterministic results are applied to small explicit inputs.
-/
module

public import ExperimentLib.Papers.LindonMalek.Asymptotic
public import ExperimentLib.Papers.LindonMalek.Programs
public import ExperimentLib.Papers.LindonMalek.Witness
public import ExperimentLib.Papers.LindonMalek.SuccessArms
public import ExperimentLib.Papers.LindonMalek.PoissonProcess
public import ExperimentLib.Papers.LindonMalek.DirichletIntegral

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

/-- Remark after Theorem 2.3: divergence of the Bayes factor against the null `(1/4, 3/4)`. -/
theorem ae_tendsto_bfProc_atTop_model :
    ∀ᵐ ω ∂μC, Tendsto (fun n => bfProc α₁ θq X n ω) atTop atTop :=
  ae_tendsto_bfProc_atTop hC hα (fun j => (hθq_pos j).le) hθq_one (fun j _ => hθq_pos j) hne

/-- Eq. (3) for the observations of `μC` and the null `(1/4, 3/4)`. -/
theorem bfProc_eq_marginal_div_model (n : ℕ) (ω : ℕ → Fin 2) :
    (∫ θ, ∏ k ∈ range n, θ (ω (k + 1)) ∂TauCeti.Probability.dirichletMeasure α₁) /
        ∏ k ∈ range n, θq (ω (k + 1)) =
      mvBeta (fun i => α₁ i + counts X n ω i) / mvBeta α₁ * (1 / ∏ i, θq i ^ counts X n ω i) :=
  bfProc_eq_marginal_div hα θq X n ω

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

/-- The uniform law on arm and outcome. -/
lemma hpair : ∑ _p : Fin 2 × Bool, (1 / 4 : ℝ) = 1 := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul]
  norm_num

/-- Independent units with arm and outcome uniform on `Fin 2 × Bool`. -/
noncomputable def μB : Measure (ℕ → Fin 2 × Bool) :=
  (exists_isIIDCat (θ := fun _ : Fin 2 × Bool => 1 / 4) (fun _ => by norm_num) hpair).choose

instance : IsProbabilityMeasure μB :=
  (exists_isIIDCat (θ := fun _ : Fin 2 × Bool => 1 / 4) (fun _ => by norm_num)
    hpair).choose_spec.1

lemma hBiid : IsIIDCat μB (fun n ω => ω n) (fun _ : Fin 2 × Bool => (1 / 4 : ℝ)) :=
  (exists_isIIDCat (θ := fun _ : Fin 2 × Bool => 1 / 4) (fun _ => by norm_num)
    hpair).choose_spec.2

/-- The model of §3 holds with `ρ = (1/2, 1/2)`, `δ = 0`, and success probability `1/2`. -/
lemma hB : IsBernoulliArms μB (fun k ω => (ω k).1) (fun k ω => (ω k).2)
    (fun _ : Fin 2 => 1 / 2) 0 (fun _ => log (1 / 2)) where
  meas_arm k := measurable_fst.comp (measurable_pi_apply k)
  meas_outcome k := measurable_snd.comp (measurable_pi_apply k)
  indep := hBiid.indep
  arm k i := by
    have hset : {ω : ℕ → Fin 2 × Bool | (ω k).1 = i} =
        {ω | ω k = (i, true)} ∪ {ω | ω k = (i, false)} := by
      ext ω
      rcases h : ω k with ⟨a, b⟩
      cases b <;> simp [h]
    have hm : MeasurableSet {ω : ℕ → Fin 2 × Bool | ω k = (i, false)} :=
      hBiid.meas k (measurableSet_singleton _)
    have hd : Disjoint {ω : ℕ → Fin 2 × Bool | ω k = (i, true)} {ω | ω k = (i, false)} :=
      Set.disjoint_left.2 fun ω h1 h2 => by
        have h3 : ((i, true) : Fin 2 × Bool) = (i, false) := h1.symm.trans h2
        simp at h3
    rw [hset, measureReal_union hd hm, hBiid.law, hBiid.law]
    norm_num
  success k i := by
    have hset : {ω : ℕ → Fin 2 × Bool | (ω k).1 = i ∧ (ω k).2 = true} = {ω | ω k = (i, true)} := by
      ext ω; simp [Prod.ext_iff]
    rw [hset, hBiid.law, exp_log (by norm_num)]
    norm_num

/-- Eq. (12): the arm of the next success, for the uniform model. -/
theorem cond_firstSuccess_arm_model :
    (μB[|someSuccess fun k ω => (ω k).2]).real
      (firstSuccessArm (fun k ω => (ω k).1) (fun k ω => (ω k).2) 1) =
        softmaxρ (fun _ : Fin 2 => 1 / 2) 0 1 :=
  hB.cond_firstSuccess_arm 1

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

/-- Eq. (14) before any data, where `K_0(1/2)` contains `0`. -/
theorem sSup_closedContrastSet_eq_lUpper_model (a : Fin 2 → ℝ) :
    sSup ((fun δ : Fin 2 → ℝ => ((∑ i, a i * δ i : ℝ) : EReal)) ''
      closedContrastSet ρ₁ α₁ (1 / 2) 0) = lUpper ρ₁ α₁ (1 / 2) 0 a :=
  sSup_closedContrastSet_eq_lUpper hρ hα (by norm_num) (δ₁ := 0)
    (mem_confSet_zero hα (by norm_num) (fun j => (softmaxρ_pos hρ 0 j).le) (sum_softmaxρ hρ 0)) a

/-- Eq. (15) repaired: the composite p-value for `H = {0}` at `u = 1/2`. -/
theorem pComp_valid_model :
    μS {ω | ∃ n, pComp ρ₁ α₁ {(0 : Fin 2 → ℝ)} (counts X n ω) ≤ 1 / 2} ≤
      ENNReal.ofReal (1 / 2) :=
  pComp_valid hρ hS hα rfl (by norm_num) (by norm_num)

/-! ### §4 -/

/-- `∫_T^t 1 → ∞`. -/
lemma tendsto_cumInt_one (T : ℝ) : Tendsto (cumInt (fun _ => 1) T) atTop atTop := by
  have h : cumInt (fun _ => 1) T = fun t => t - T := by
    funext t; simp [cumInt]
  rw [h]
  exact tendsto_atTop_add_const_right _ _ tendsto_id

/-- Theorem 4.1 repaired, for two independent Poisson processes with intensity `1/2`. -/
theorem poisson_nextMark_eq_model : ∃ P : Measure (Fin 2 → Measure ℝ),
    P.real (nextMark (fun k (ω : Fin 2 → Measure ℝ) => nextTime 0 (ω k)) 1) =
      softmaxρ (fun _ : Fin 2 => 1 / 2) 0 1 := by
  obtain ⟨P, hP, hN, hind⟩ := exists_independent_poisson
    (fun k : Fin 2 => (1 / 2) * exp ((0 : Fin 2 → ℝ) k)) fun _ => 1
  exact ⟨P, poisson_nextMark_eq (ρ := fun _ => 1 / 2) hN hind (fun _ => by norm_num)
    (by norm_num) continuous_const.locallyIntegrable (fun _ => zero_le_one)
    (tendsto_cumInt_one 0) 1⟩

/-- Lemma A.3 repaired, for two independent unit-rate Poisson processes. -/
theorem poisson_two_nextMark_eq_model : ∃ P : Measure (Fin 2 → Measure ℝ),
    P.real {ω | nextTime 0 (ω 1) < nextTime 0 (ω 0)} =
      exp ((0 : Fin 2 → ℝ) 1) / (exp ((0 : Fin 2 → ℝ) 0) + exp ((0 : Fin 2 → ℝ) 1)) := by
  obtain ⟨P, hP, hN, hind⟩ := exists_independent_poisson
    (fun k : Fin 2 => exp ((0 : Fin 2 → ℝ) k)) fun _ => 1
  exact ⟨P, poisson_two_nextMark_eq hN hind continuous_const.locallyIntegrable
    (fun _ => zero_le_one) (tendsto_cumInt_one 0)⟩

/-- Lemma A.2 for a unit-rate Poisson process, `t₀ = 0`, `T = 1`, `t = 2`. -/
theorem poisson_cond_nextTime_eq_integral_model : ∃ P : Measure (Fin 1 → Measure ℝ),
    (P[|{ω | ((1 : ℝ) : EReal) < nextTime 0 (ω 0)}]).real
        {ω | ((1 : ℝ) : EReal) < nextTime 0 (ω 0) ∧ nextTime 0 (ω 0) ≤ (2 : ℝ)} =
      ∫ s in (1 : ℝ)..2, 1 * exp (-cumInt (fun _ => 1) 1 s) := by
  obtain ⟨P, hP, hN, -⟩ := exists_independent_poisson (fun _ : Fin 1 => 1) fun _ => 1
  exact ⟨P, poisson_cond_nextTime_eq_integral (hN 0) continuous_const.locallyIntegrable
    (fun _ => zero_le_one) zero_le_one one_le_two⟩

end WitnessApplied
end LindonMalek
end ExperimentLib
