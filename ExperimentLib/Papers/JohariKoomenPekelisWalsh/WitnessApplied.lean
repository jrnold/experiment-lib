/-
Satisfiability witnesses for Johari, Koomen, Pekelis & Walsh (arXiv:1512.04922v3): each theorem
applied to a concrete model, with every hypothesis discharged.

The models are those of `Witness.lean`.
* `μN θ`: independent `N(θ, 1)` observations `X i ω = ω i` (from `exists_isIIDNormal`), with the
  normal-mixture likelihood ratio `Λ θ₀` (`σ² = τ² = 1`) and its p-value `pN θ₀ = mPValue (Λ θ₀)`.
  Under `μN 0` this p-value is always valid, which feeds Definition 1, Theorem 1, Definition 2,
  Definitions 4 and 5 and the multiple-testing results (with `m = 1` hypothesis).
* `μE`: the same data as the exponential family `φ(x) exp(θx − θ²/2)` (from
  `exists_isIIDExpFam`), mixed over `Θ = ℝ` with `H = δ₀`.
* `μT`: two independent `N(0, 1)` streams (from `exists_isTwoStreamNormal`).
The deterministic results are applied to small explicit inputs.
-/
module

public import ExperimentLib.Papers.JohariKoomenPekelisWalsh.Witness
public import ExperimentLib.Papers.JohariKoomenPekelisWalsh.FCR
public import ExperimentLib.Papers.JohariKoomenPekelisWalsh.Efficiency
public import ExperimentLib.Papers.JohariKoomenPekelisWalsh.PowerOne
public import ExperimentLib.Papers.JohariKoomenPekelisWalsh.HittingTimes
public import ExperimentLib.Papers.JohariKoomenPekelisWalsh.Conservative

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped NNReal ENNReal Topology

namespace ExperimentLib
namespace JohariKoomenPekelisWalsh
namespace WitnessApplied

open Statistics.Sequential

/-! ### The normal model -/

/-- The observations: the coordinates. -/
abbrev X : ℕ → (ℕ → ℝ) → ℝ := fun i ω => ω i

/-- Independent `N(θ, 1)` observations (the model of `exists_isIIDNormal`). -/
noncomputable def μN (θ : ℝ) : Measure (ℕ → ℝ) := (exists_isIIDNormal θ 1).choose

instance (θ : ℝ) : IsProbabilityMeasure (μN θ) := (exists_isIIDNormal θ 1).choose_spec.1

lemma hN (θ : ℝ) : IsIIDNormal (μN θ) X θ 1 := (exists_isIIDNormal θ 1).choose_spec.2

/-- The filtration of the data. -/
noncomputable abbrev 𝒢N : Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (ℕ → ℝ)) :=
  dataFiltration X (hN 0).meas

/-- The normal-mixture likelihood ratio against `θ₀`, with `σ² = τ² = 1`. -/
noncomputable abbrev Λ (θ₀ : ℝ) : ℕ → (ℕ → ℝ) → ℝ :=
  fun n ω => normalMixLR ((1 : ℝ≥0) : ℝ) ((1 : ℝ≥0) : ℝ) θ₀ n (sampleMean X n ω)

/-- Its p-value `1/max(1, max_{k ≤ n} Λ_k)`. -/
noncomputable abbrev pN (θ₀ : ℝ) : ℕ → (ℕ → ℝ) → ℝ := mPValue (Λ θ₀)

lemma hmart : Martingale (Λ 0) 𝒢N (μN 0) ∧ (μN 0)[fun ω => Λ 0 0 ω] = 1 :=
  normalMixLR_martingale (hN 0) one_ne_zero one_ne_zero

lemma hΛnn : 0 ≤ Λ 0 := fun _ _ => normalMixLR_nonneg _ _ _ _ _

/-- **Section 5.4 and Definition 1 applied**: under `N(0, 1)` data the normal-mixture p-value is
an always valid p-value process. -/
theorem normalPValue_model : IsAlwaysValidPValue 𝒢N (μN 0) (pN 0) :=
  normalPValue_isAlwaysValid (hN 0) one_ne_zero one_ne_zero

/-- **Definition 1, the characterization, applied.** -/
theorem isAlwaysValidPValue_iff_model :
    (∀ n ω, pN 0 n ω ∈ Set.Icc (0 : ℝ) 1) ∧ Adapted 𝒢N (pN 0) ∧ IsAnytimeValid (μN 0) (pN 0) :=
  isAlwaysValidPValue_iff.1 normalPValue_model

/-- **Definition 1 at a random time applied**, `T = 0`, `s = 1/2`. -/
theorem at_randomTime_model :
    μN 0 {ω | ∃ n : ℕ, (fun _ => ((0 : ℕ) : WithTop ℕ)) ω = n ∧ pN 0 n ω ≤ 1 / 2} ≤
      ENNReal.ofReal (1 / 2) :=
  isAlwaysValidPValue_iff_model.2.2.at_randomTime _ (by norm_num) (by norm_num)

/-- **Definition 1, the limit form, applied**, `s = 1/2`. -/
theorem iInf_le_model : μN 0 {ω | ⨅ n, pN 0 n ω ≤ 1 / 2} ≤ ENNReal.ofReal (1 / 2) :=
  isAlwaysValidPValue_iff_model.2.2.iInf_le (by norm_num)

/-- **Section 5.4, the size of the normal mSPRT, applied**, `α = 1/2`. -/
theorem normalMixLR_typeI_model :
    μN 0 {ω | ∃ n, 1 / (1 / 2) ≤ Λ 0 n ω} ≤ ENNReal.ofReal (1 / 2) :=
  normalMixLR_typeI (hN 0) one_ne_zero one_ne_zero (by norm_num)

/-- **Section 5.2, power one, applied**: under `N(1, 1)` data the mSPRT of `θ₀ = 0` at level
`1/2` stops almost surely. -/
theorem normalMixLR_power_one_model : ∀ᵐ ω ∂μN 1, ∃ n, 1 / (1 / 2) ≤ Λ 0 n ω :=
  normalMixLR_power_one (hN 1) one_ne_zero one_ne_zero one_ne_zero (by norm_num)

/-- **Section 5.2, Ville's inequality, applied** to the mixture martingale at `ε = 2`. -/
theorem ville_model :
    ((2 : ℝ≥0) : ℝ≥0∞) * μN 0 {ω | ∃ n, ((2 : ℝ≥0) : ℝ) ≤ Λ 0 n ω} ≤
      ENNReal.ofReal ((μN 0)[Λ 0 0]) :=
  Probability.Martingale.ville hmart.1.supermartingale hΛnn 2

/-- **Section 5.2, Ville's inequality up to time `n`, applied** at `ε = 2`, `n = 3`. -/
theorem ville_finite_model :
    ((2 : ℝ≥0) : ℝ≥0∞) * μN 0 {ω | ((2 : ℝ≥0) : ℝ) ≤ Probability.Martingale.runMax (Λ 0) 3 ω} ≤
      ENNReal.ofReal ((μN 0)[Λ 0 0]) :=
  Probability.Martingale.ville_finite hmart.1.supermartingale hΛnn 2 3

/-- **Section 5.2, Ville's inequality as a probability, applied** at `c = 2`. -/
theorem ville_prob_model : μN 0 {ω | ∃ n, 2 ≤ Λ 0 n ω} ≤ ENNReal.ofReal (1 / 2) :=
  Probability.Martingale.ville_prob hmart.1.supermartingale hΛnn hmart.2.le (by norm_num)

/-- **Equations (8) and (9) applied**: the threshold rule on the mixture martingale is a
sequential test. -/
theorem threshold_isSequentialTest_model :
    IsSequentialTest 𝒢N (μN 0) (thresholdT (Λ 0)) (thresholdδ (Λ 0)) :=
  threshold_isSequentialTest hmart.1.supermartingale hΛnn hmart.2.le

/-! ### Theorem 1 and Definition 2 -/

/-- **Theorem 1(2) applied** to the normal-mixture p-value. -/
theorem pTest_isSequentialTest_model :
    (∀ α, IsStoppingTime 𝒢N (pTest (pN 0) α)) ∧
      IsSequentialTest 𝒢N (μN 0) (pTest (pN 0)) (pDecision (pN 0)) ∧
      (∀ α ω, pDecision (pN 0) α ω = false ↔ pTest (pN 0) α ω = ⊤) :=
  pTest_isSequentialTest normalPValue_model

/-- **Theorem 1(1) applied** to the sequential test of Theorem 1(2) built from the normal-mixture
p-value. -/
theorem seqPValue_isAlwaysValid_model :
    IsAlwaysValidPValue 𝒢N (μN 0) (seqPValue (pTest (pN 0)) (pDecision (pN 0))) :=
  seqPValue_isAlwaysValid pTest_isSequentialTest_model.2.1

/-- **The remark after Theorem 1, minimality, applied.** -/
theorem seqPValue_pTest_le_model (n : ℕ) (ω : ℕ → ℝ) :
    seqPValue (pTest (pN 0)) (pDecision (pN 0)) n ω ≤ pN 0 n ω :=
  seqPValue_pTest_le normalPValue_model.mem_Icc n ω

/-- **The remark after Theorem 1, the correspondence, applied**: the normal-mixture p-value is
nonincreasing, so the round trip returns it. -/
theorem seqPValue_pTest_model (n : ℕ) (ω : ℕ → ℝ) :
    seqPValue (pTest (pN 0)) (pDecision (pN 0)) n ω = pN 0 n ω :=
  seqPValue_pTest normalPValue_model.mem_Icc (fun ω => mPValue_anti _ ω) n ω

/-- **Definition 2 applied** (through Proposition 1): the normal-mixture confidence sequence is an
always valid `1/2`-level confidence interval process for the family `N(θ, 1)`. -/
theorem confSeq_isAlwaysValidCI_model : IsAlwaysValidCI 𝒢N μN (confSeq pN (1 / 2)) (1 / 2) :=
  confSeq_isAlwaysValidCI μN pN (fun θ => normalPValue_isAlwaysValid (hN θ) one_ne_zero
    one_ne_zero) (by norm_num) (by norm_num)

/-! ### The exponential-family model (eqs. (7) and (8)) -/

/-- The normal data as the exponential family `φ(x) exp(θx − θ²/2)` with `θ₀ = 0`. -/
noncomputable def μE : Measure (ℕ → ℝ) := (exists_isIIDExpFam 0).choose

instance : IsProbabilityMeasure μE := (exists_isIIDExpFam 0).choose_spec.1

lemma hE : IsIIDExpFam μE X volume (gaussianPDFReal 0 1) (fun θ => θ ^ 2 / 2) 0 :=
  (exists_isIIDExpFam 0).choose_spec.2

/-- The mixing distribution `H = δ₀` on `Θ = ℝ`. -/
noncomputable abbrev HE : Measure (Set.univ : Set ℝ) := Measure.dirac ⟨0, trivial⟩

lemma hψ : Measurable fun θ : ℝ => θ ^ 2 / 2 := by fun_prop

/-- **Equation (7) applied**: the exponential-family mixture is a mean-one martingale. -/
theorem expFam_mixture_martingale_model :
    Martingale (fun n ω => ∫ θ : (Set.univ : Set ℝ),
        expLR (fun θ => θ ^ 2 / 2) 0 n (sampleMean X n ω) θ ∂HE) (dataFiltration X hE.meas) μE ∧
      μE[fun ω => ∫ θ : (Set.univ : Set ℝ),
        expLR (fun θ => θ ^ 2 / 2) 0 0 (sampleMean X 0 ω) θ ∂HE] = 1 :=
  expFam_mixture_martingale hE (measurable_gaussianPDFReal 0 1) (gaussianPDFReal_nonneg 0 1) hψ
    Set.univ (fun θ _ => expFam_normal_norm θ) HE

/-- **Equation (8) applied**: the exponential-family mSPRT has size at most `1/2`. -/
theorem expFam_msprt_typeI_model :
    μE {ω | ∃ n, 1 / (1 / 2) ≤ ∫ θ : (Set.univ : Set ℝ),
      expLR (fun θ => θ ^ 2 / 2) 0 n (sampleMean X n ω) θ ∂HE} ≤ ENNReal.ofReal (1 / 2) :=
  expFam_msprt_typeI hE (measurable_gaussianPDFReal 0 1) (gaussianPDFReal_nonneg 0 1) hψ
    Set.univ (fun θ _ => expFam_normal_norm θ) HE (by norm_num)

/-- **Equation (8), the p-value, applied.** -/
theorem expFam_pValue_isAlwaysValid_model :
    IsAlwaysValidPValue (dataFiltration X hE.meas) μE
      (mPValue fun n ω => ∫ θ : (Set.univ : Set ℝ),
        expLR (fun θ => θ ^ 2 / 2) 0 n (sampleMean X n ω) θ ∂HE) :=
  expFam_pValue_isAlwaysValid hE (measurable_gaussianPDFReal 0 1) (gaussianPDFReal_nonneg 0 1)
    hψ Set.univ (fun θ _ => expFam_normal_norm θ) HE

/-! ### The two-stream model (§6.1) -/

/-- Two independent `N(0, 1)` streams (the model of `exists_isTwoStreamNormal`). -/
noncomputable def μT : Measure (ℕ → ℝ × ℝ) := (exists_isTwoStreamNormal 0 0 1).choose

instance : IsProbabilityMeasure μT := (exists_isTwoStreamNormal 0 0 1).choose_spec.1

lemma hT : IsTwoStreamNormal μT (fun i ω => (ω i).1) (fun i ω => (ω i).2) 0 0 1 :=
  (exists_isTwoStreamNormal 0 0 1).choose_spec.2

/-- **Section 6.1 applied**: the two-stream normal mSPRT has size at most `1/2` under `A = B`. -/
theorem twoStream_typeI_model :
    μT {ω | ∃ n, 1 / (1 / 2) ≤ normalMixLR (((1 : ℝ≥0) + 1 : ℝ≥0) : ℝ) ((1 : ℝ≥0) : ℝ) 0 n
      (sampleMean (fun i ω => (ω i).2 - (ω i).1) n ω)} ≤ ENNReal.ofReal (1 / 2) :=
  twoStream_typeI hT one_ne_zero one_ne_zero (by norm_num)

/-- **Equation (22) applied** at `σ² = 1`, `μ = 0`, `θ = 1`, `θ₀ = 0`, `n = 1`, for any data. -/
theorem twoSample_lr_prod_model (x y : ℕ → ℝ) :
    type_of% (twoSample_lr_prod (σ2 := 1) one_ne_zero 0 1 0 x y (n := 1) one_ne_zero) :=
  twoSample_lr_prod (σ2 := 1) one_ne_zero 0 1 0 x y (n := 1) one_ne_zero

/-! ### Proposition 2 -/

lemma hML_run : Tendsto (fun k : ℕ => ((k : ℝ) + 1) ^ 2 / ((k : ℝ) + 1)) atTop atTop := by
  have e : (fun k : ℕ => ((k : ℝ) + 1) ^ 2 / ((k : ℝ) + 1)) = fun k : ℕ => (k : ℝ) + 1 := by
    funext k
    have : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  rw [e]
  exact tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop

lemma hmean_run : Tendsto (fun k : ℕ => (∫ _ω : Unit, ((k : ℝ) + 1) ∂(Measure.dirac ())) /
    ((k : ℝ) + 1)) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr fun k => ?_
  have : (k : ℝ) + 1 ≠ 0 := by positivity
  simp [this]

lemma hprob_run : ∀ ε > 0, Tendsto (fun k : ℕ => (Measure.dirac ()).real
    {_ω : Unit | ε < |((k : ℝ) + 1) / ((k : ℝ) + 1) - 1|}) atTop (𝓝 0) := by
  intro ε hε
  refine tendsto_const_nhds.congr fun k => ?_
  have : (k : ℝ) + 1 ≠ 0 := by positivity
  simp [div_self this, not_lt.2 hε.le]

/-- **Proposition 2 applied** to the deterministic run lengths `T_k = L_k = k + 1` (so `c = 1`),
with truncation `M_k = (k + 1)²`. -/
theorem tendsto_runLength_power_model :
    type_of% (tendsto_runLength_power (μ := Measure.dirac ())
      (T := fun k (_ : Unit) => (k : ℝ) + 1) (L := fun k => (k : ℝ) + 1)
      (M := fun k => ((k : ℝ) + 1) ^ 2) (c := 1) (fun _ _ => by positivity)
      (fun _ => integrable_const _) (fun _ => by positivity) (fun _ => by positivity)
      hML_run hmean_run hprob_run) :=
  tendsto_runLength_power (μ := Measure.dirac ())
    (T := fun k (_ : Unit) => (k : ℝ) + 1) (L := fun k => (k : ℝ) + 1)
    (M := fun k => ((k : ℝ) + 1) ^ 2) (c := 1) (fun _ _ => by positivity)
    (fun _ => integrable_const _) (fun _ => by positivity) (fun _ => by positivity)
    hML_run hmean_run hprob_run

/-! ### Proposition 3 -/

/-- `N(1, 1)` data as the exponential family `φ(x) exp(θx − θ²/2)` at `θ = 1`. -/
lemma hE1 : IsIIDExpFam (μN 1) X volume (gaussianPDFReal 0 1) (fun θ => θ ^ 2 / 2) 1 :=
  ⟨(hN 1).meas, (hN 1).indep, fun i => by
    rw [(hN 1).law, gaussianReal_of_var_ne_zero 1 one_ne_zero, gaussianPDF_def]
    simp_rw [expFam_normal]⟩

/-- The levels `α_k = exp(−(k + 1)²)`. -/
noncomputable abbrev αP (k : ℕ) : ℝ := Real.exp (-((k : ℝ) + 1) ^ 2)

/-- The likelihood ratio of `θ = 1` against `θ₀ = 0`. -/
noncomputable abbrev LR (n : ℕ) (ω : ℕ → ℝ) : ℝ :=
  expLR (fun θ => θ ^ 2 / 2) 0 n (sampleMean X n ω) 1

lemma hLR : Martingale LR (dataFiltration X hE.meas) μE :=
  expLR_martingale hE (measurable_gaussianPDFReal 0 1) (gaussianPDFReal_nonneg 0 1)
    (expFam_normal_norm 1)

/-- **Proposition 3 applied**: unit-variance normal data, `θ₀ = 0`, `θ = 1`, horizon `M_k = k`,
levels `α_k = exp(−(k + 1)²)`, and the likelihood-ratio tests that reject when the ratio after `k`
observations is at least `1/α_k`. Their power tends to zero. -/
theorem tendsto_power_zero_model :
    Tendsto (fun k => μN 1 {ω | 1 / αP k ≤ LR k ω}) atTop (𝓝 0) := by
  have hint : Integrable (X 0) (μN 1) := by
    have h : Integrable id ((μN 1).map (X 0)) := by
      rw [(hN 1).law]
      exact (memLp_id_gaussianReal 1).integrable le_rfl
    exact (integrable_map_measure aestronglyMeasurable_id ((hN 1).meas 0).aemeasurable).1 h
  have hlog : ∀ k : ℕ, Real.log (1 / αP k) = ((k : ℝ) + 1) ^ 2 := fun k => by
    rw [one_div, Real.log_inv, Real.log_exp, neg_neg]
  refine tendsto_power_zero hE hE1 (measurable_gaussianPDFReal 0 1) (gaussianPDFReal_nonneg 0 1)
    hint (α := αP) (M := id) (fun _ => Real.exp_pos _) ?_ tendsto_id ?_ _ (fun k => ?_) fun k => ?_
  · refine Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_
    exact (tendsto_pow_atTop two_ne_zero).comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  · simp only [hlog, id]
    refine squeeze_zero (fun k => by positivity) (fun k => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  · exact (hLR.stronglyAdapted k).measurable measurableSet_Ici
  · refine (measure_mono fun ω hω => ⟨k, hω⟩ : _ ≤ μE {ω | ∃ n, 1 / αP k ≤ LR n ω}).trans ?_
    have h := Probability.Martingale.ville_prob hLR.supermartingale
      (fun n ω => (expLR_pos _ _ _ _ _).le) (by simp [LR, expLR]) (c := 1 / αP k)
      (one_div_pos.2 (Real.exp_pos _))
    rwa [one_div_one_div] at h

/-! ### Multiple testing (§7), one hypothesis -/

/-- The step-up levels `c_k = k`. -/
abbrev cId : ℕ → ℝ := fun k => k

lemma cId_mono : Monotone cId := fun _ _ h => by exact_mod_cast h

lemma cId_nonneg : ∀ k, 0 ≤ cId k := fun _ => by positivity

/-- **Section 7.2 applied**: the step-up rejection set has `R` elements. -/
theorem stepUp_card_model :
    (stepUpRej cId (fun _ : Fin 1 => (0 : ℝ))).card = stepUpR cId (fun _ : Fin 1 => (0 : ℝ)) :=
  stepUp_card cId_mono _

/-- **Proposition 8 and Section 7.1 applied**: one hypothesis, null, tested by the normal-mixture
p-value and stopped at `T = 0`; BH-G at `α = 1/2` has FDR at most `1/2`. -/
theorem bhg_fdr_model :
    stepUpFDR (μN 0) (fun k => 1 / 2 / (((1 : ℕ) : ℝ) * harm 1) * k) univ
      (fun _ : Fin 1 => pN 0) (fun _ => ((0 : ℕ) : WithTop ℕ)) ≤ ENNReal.ofReal (1 / 2) :=
  bhg_fdr one_pos _ univ (fun _ _ => normalPValue_model) _ (isStoppingTime_const 𝒢N 0)
    (by norm_num) (by norm_num)

/-- **Proposition 8, per hypothesis, applied** at `β = 1/2`, `m = 1`. -/
theorem hitBucket_sum_le_model :
    ∑ j ∈ range 1, ENNReal.ofReal (1 / ((j : ℝ) + 1)) *
        μN 0 (hitBucket (fun k => 1 / 2 * k) (pN 0) (fun _ => ((0 : ℕ) : WithTop ℕ)) j) ≤
      ENNReal.ofReal (1 / 2 * ∑ j ∈ range 1, 1 / ((j : ℝ) + 1)) :=
  hitBucket_sum_le normalPValue_model _ (isStoppingTime_const 𝒢N 0) (by norm_num) (by norm_num)

/-- **Theorem 4, the deterministic bound, applied** with one hypothesis, `J = ∅`, `q = 0` and no
non-coverage. -/
theorem fcp_le_model :
    type_of% (fcp_le cId_mono cId_nonneg (∅ : Finset (Fin 1)) (fun _ => 0) (fun _ => zero_le_one)
      (∅ : Set (Fin 1 × ℕ)) (fun _ _ _ _ h => h.elim)) :=
  fcp_le cId_mono cId_nonneg (∅ : Finset (Fin 1)) (fun _ => 0) (fun _ => zero_le_one) ∅
    (fun _ _ _ _ h => h.elim)

lemma mem_stepUpRej_zero : (0 : Fin 1) ∈ stepUpRej cId (fun _ => (0 : ℝ)) := by
  simp only [stepUpRej, mem_filter, mem_univ, true_and]
  positivity

/-- **Theorem 4, leaving out a rejected hypothesis, applied.** -/
theorem stepUpRej_update_zero_model :
    type_of% (stepUpRej_update_zero cId_mono cId_nonneg _ mem_stepUpRej_zero) :=
  stepUpRej_update_zero cId_mono cId_nonneg _ mem_stepUpRej_zero

lemma not_mem_stepUpRej_neg :
    (0 : Fin 1) ∉ stepUpRej (fun _ => (-1 : ℝ)) (fun _ => (0 : ℝ)) := by
  simp only [stepUpRej, mem_filter, mem_univ, true_and]
  norm_num

/-- **Theorem 4, leaving out an accepted hypothesis, applied** with levels `c_k = −1`. -/
theorem stepUpRej_update_one_model :
    type_of% (stepUpRej_update_one (c := fun _ => (-1 : ℝ)) (fun _ : Fin 1 => (0 : ℝ))
      zero_le_one not_mem_stepUpRej_neg) :=
  stepUpRej_update_one _ zero_le_one not_mem_stepUpRej_neg

/-- **Theorem 5, the leave-one-out count, applied** at `r = 0`. -/
theorem stepUpR_update_zero_iff_model :
    stepUpR cId (Function.update (fun _ : Fin 1 => (0 : ℝ)) 0 0) = 0 ↔
      stepUpR cId (fun _ : Fin 1 => (0 : ℝ)) = 0 :=
  stepUpR_update_zero_iff cId_mono cId_nonneg _ 0 (by simp)

/-- **Theorem 5 applied**, with the events at `T` and with the hitting-time events: one null
hypothesis, the normal-mixture p-value, `T = 0`, `α = 1/2`. With one hypothesis the condition is a
single conditional probability. -/
theorem bhi_fdr_model :
    stepUpFDR (μN 0) (fun k => 1 / 2 / ((1 : ℕ) : ℝ) * k) univ (fun _ : Fin 1 => pN 0)
        (fun _ => ((0 : ℕ) : WithTop ℕ)) ≤ ENNReal.ofReal (1 / 2) ∧
      stepUpFDR (μN 0) (fun k => 1 / 2 / ((1 : ℕ) : ℝ) * k) univ (fun _ : Fin 1 => pN 0)
        (fun _ => ((0 : ℕ) : WithTop ℕ)) ≤
      ENNReal.ofReal (1 / 2 * (((univ : Finset (Fin 1)).card : ℝ) / ((1 : ℕ) : ℝ) +
        ((∅ : Finset (Fin 1)).card : ℝ) * (harm 1 - 1) / ((1 : ℕ) : ℝ))) := by
  constructor
  · refine bhi_fdr_of_cond one_pos (fun _ => pN 0) univ (fun _ => normalPValue_model.adapted)
      (fun _ _ => normalPValue_model) _ (isStoppingTime_const 𝒢N 0) (by norm_num) (by norm_num)
      fun i _ => ?_
    rw [Icc_self, sum_singleton]
    exact prob_le_one
  · refine bhi_fdr_hitting one_pos (fun _ => pN 0) univ ∅ (empty_subset _)
      (fun _ => normalPValue_model.adapted) (fun _ _ => normalPValue_model)
      (fun _ ω => mPValue_anti _ ω) _ (isStoppingTime_const 𝒢N 0) (by norm_num) (by norm_num)
      fun i _ => ?_
    rw [Icc_self, sum_singleton]
    exact prob_le_one

/-- **Theorem 6 applied** with the hitting-time events: one experiment, `J = {0}`, the
normal-mixture p-value both as reported and for the true parameter, `T = 0`, `α = 1/2`. -/
theorem fcr_hitting_model :
    fcrOn (μN 0) (fun k => 1 / 2 / ((1 : ℕ) : ℝ) * k) univ
        {ω : ℕ → ℝ | (fun _ => ((0 : ℕ) : WithTop ℕ)) ω ≠ ⊤}
        (fun ω (_ : Fin 1) => stoppedValue (pN 0) (fun _ => ((0 : ℕ) : WithTop ℕ)) ω)
        (fun _ r => hitLe (pN 0) (fun _ => ((0 : ℕ) : WithTop ℕ)) (1 / 2 / ((1 : ℕ) : ℝ) * r)) ≤
      ENNReal.ofReal (1 / 2 * (1 + ((univ : Finset (Fin 1)).card : ℝ) / ((1 : ℕ) : ℝ))) := by
  refine fcr_hitting one_pos (fun _ => pN 0) (fun _ => pN 0) univ
    (fun _ => normalPValue_model.adapted) (fun _ n ω => (normalPValue_model.mem_Icc n ω).2)
    (fun _ => normalPValue_model) (fun _ ω => mPValue_anti _ ω) (fun _ ω => mPValue_anti _ ω) _
    (isStoppingTime_const 𝒢N 0) (by norm_num) (by norm_num) (fun i => ?_) fun i _ => ?_
  · rw [Icc_self, sum_singleton]
    exact prob_le_one
  · rw [Icc_self, sum_singleton]
    exact prob_le_one

/-- **Definition 4 applied**, the hitting-time event: for the normal-mixture p-value stopped at
`T = 0`, the event that no other experiment is rejected is the event at `T` that one is rejected
in all. -/
theorem looWindow_model :
    looWindow cId (fun _ : Fin 1 => pN 0) (fun _ => ((0 : ℕ) : WithTop ℕ)) 0 (1 - 1) =
      hitCountZero cId (fun _ : Fin 1 => pN 0) (fun _ => ((0 : ℕ) : WithTop ℕ)) 0 1 :=
  looWindow_eq_hitCountZero cId_mono cId_nonneg (fun _ ω => mPValue_anti _ ω) _ 0 le_rfl

/-- **Definition 5 applied**, the hitting-time event, in the same model. -/
theorem othersWindow_model :
    othersWindow cId ∅ (fun _ : Fin 1 => pN 0) (fun _ => ((0 : ℕ) : WithTop ℕ)) 0 0 (1 - 1) =
      selCountEvent cId ∅ {ω | (fun _ => ((0 : ℕ) : WithTop ℕ)) ω ≠ ⊤}
        (fun ω (_ : Fin 1) => stoppedValue (pN 0) (fun _ => ((0 : ℕ) : WithTop ℕ)) ω) 0 0 1 :=
  othersWindow_eq_selCountEvent cId_mono cId_nonneg ∅ (fun _ ω => mPValue_anti _ ω) _ 0
    (Or.inl rfl) le_rfl

/-- **Definition 4 applied**: its event is measurable for the normal-mixture p-value stopped at
`T = 0`. -/
theorem measurableSet_hitCountZero_model :
    MeasurableSet (hitCountZero cId (fun _ : Fin 1 => pN 0) (fun _ => ((0 : ℕ) : WithTop ℕ)) 0 1) :=
  measurableSet_hitCountZero cId (fun _ => normalPValue_model.adapted) (isStoppingTime_const 𝒢N 0)
    0 1

/-- **Definition 5 applied**: its event is measurable for the normal-mixture p-value stopped at
`T = 0`. -/
theorem measurableSet_selCountEvent_model :
    MeasurableSet (selCountEvent cId ∅ {ω | (fun _ => ((0 : ℕ) : WithTop ℕ)) ω ≠ ⊤}
      (fun ω (_ : Fin 1) => stoppedValue (pN 0) (fun _ => ((0 : ℕ) : WithTop ℕ)) ω) 0 0 1) :=
  measurableSet_selCountEvent_stopped cId ∅ (fun _ => normalPValue_model.adapted)
    (isStoppingTime_const 𝒢N 0) 0 0 1

/-- **Lemma 4 applied** to `F(j) = j`, `β = 1`, `m = 3`. -/
theorem sum_sub_div_le_harmonic_model :
    type_of% (sum_sub_div_le_harmonic (fun j : ℕ => (j : ℝ)) (by simp) (β := 1) 3
      (fun j _ => by simp)) :=
  sum_sub_div_le_harmonic (fun j : ℕ => (j : ℝ)) (by simp) (β := 1) 3 (fun j _ => by simp)

/-- **Lemma 4, the Abel summation, applied** to `F(j) = j`, `m = 3`. -/
theorem sum_sub_div_eq_abel_model :
    type_of% (sum_sub_div_eq_abel (fun j : ℕ => (j : ℝ)) (by simp) 3) :=
  sum_sub_div_eq_abel (fun j : ℕ => (j : ℝ)) (by simp) 3

end WitnessApplied
end JohariKoomenPekelisWalsh
end ExperimentLib
