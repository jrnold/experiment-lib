/-
The normal-mixture mSPRT end to end (Johari, Pekelis & Walsh, arXiv:1512.04922v3, §5.2 and §6).

For independent `N(θ₀, σ²)` observations the mixture likelihood ratio with mixing distribution
`H = N(θ₀, τ²)` is the closed form `normalMixLR` at the sample mean. It is a nonnegative martingale
with mean one, so Ville's inequality bounds the type I error of the mSPRT, makes its p-value always
valid, and gives a confidence sequence in closed form.

* `IsIIDNormal`, `sampleMean`, `dataFiltration`, and the martingale property of the likelihood
  ratio (`normalLR_martingale`) and of its normal mixture (`normalMixLR_martingale`) are in
  `Statistics/Sequential/NormalMartingale.lean`.
* `normalMixLR_typeI`: the mSPRT has size at most `α` (eqs. (8)–(9) and the sentence after them).
* `normalPValue_isAlwaysValid`: the mSPRT p-value `1/max(1, max_{k ≤ n} Λ_k)` is always valid.
* `one_div_le_normalMixLR_iff`: `Λ_n ≥ 1/α` iff `(s_n − θ₀)² ≥ normalCSRadiusSq σ² τ² α n`, with
  `normalCSRadiusSq = (2σ²(σ² + nτ²)/(n²τ²)) log(√((σ² + nτ²)/σ²)/α)`.
* `normal_confSeq_closedForm`, `normal_confSeq_interval`: with probability at least `1 − α`,
  `|S_n − θ| < √(normalCSRadiusSq σ² τ² α n)` for every `n ≥ 1` at once.
* `normal_confSeq_alwaysValid`, `mem_normal_confSeq_iff`: the Proposition 1 confidence set
  `{θ : p_n^θ > α}` of the normal mSPRT is the running intersection of these intervals, and it
  covers the true mean at every stopping time.
* `IsTwoStreamNormal.diff`, `twoStream_typeI`, `twoStream_confSeq` (§6): for two independent
  streams `X_i ~ N(μ₀, σ²)`, `Y_i ~ N(μ₁, σ²)`, the differences `Y_i − X_i` are iid
  `N(μ₁ − μ₀, 2σ²)`, so the one-sample results apply with variance `2σ²` whatever the common mean.
-/
module

public import ExperimentLib.Statistics.Sequential.NormalMartingale
public import ExperimentLib.Papers.JohariKoomenPekelisWalsh.AlwaysValid
public import ExperimentLib.Papers.JohariKoomenPekelisWalsh.Normal
public import Mathlib.Probability.BorelCantelli

@[expose] public section

open MeasureTheory Finset Filter ProbabilityTheory Real
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory

namespace ExperimentLib
namespace JohariKoomenPekelisWalsh

open Statistics.Sequential Probability.Martingale

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Type I error of the normal mSPRT** (eqs. (8)–(9)): under the null the statistic ever
reaches `1/α` with probability at most `α`. -/
theorem normalMixLR_typeI [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {θ₀ : ℝ} {σ2 τ2 : ℝ≥0}
    (h : IsIIDNormal μ X θ₀ σ2) (hσ : σ2 ≠ 0) (hτ : τ2 ≠ 0) {α : ℝ} (hα : 0 < α) :
    μ {ω | ∃ n, 1 / α ≤ normalMixLR σ2 τ2 θ₀ n (sampleMean X n ω)} ≤ ENNReal.ofReal α := by
  obtain ⟨hmart, h0⟩ := normalMixLR_martingale (τ2 := τ2) h hσ hτ
  have hnn : 0 ≤ fun n ω => normalMixLR σ2 τ2 θ₀ n (sampleMean X n ω) := fun n ω =>
    normalMixLR_nonneg _ _ _ _ _
  have := ville_prob hmart.supermartingale hnn h0.le (c := 1 / α) (by positivity)
  rwa [one_div_one_div] at this

/-- **The normal mSPRT p-value is always valid**: `p_n = 1/max(1, max_{k ≤ n} Λ_k)` satisfies
Definition 1 for the data filtration. -/
theorem normalPValue_isAlwaysValid [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {θ₀ : ℝ}
    {σ2 τ2 : ℝ≥0} (h : IsIIDNormal μ X θ₀ σ2) (hσ : σ2 ≠ 0) (hτ : τ2 ≠ 0) :
    IsAlwaysValidPValue (dataFiltration X h.meas) μ
      (mPValue fun n ω => normalMixLR σ2 τ2 θ₀ n (sampleMean X n ω)) := by
  obtain ⟨hmart, h0⟩ := normalMixLR_martingale (τ2 := τ2) h hσ hτ
  exact mPValue_isAlwaysValid hmart.supermartingale
    (fun n ω => normalMixLR_nonneg _ _ _ _ _) h0.le

/-! ### The confidence sequence in closed form -/

/-- Squared half-width of the normal-mixture confidence sequence at time `n`:
`(2σ²(σ² + nτ²)/(n²τ²)) log(√((σ² + nτ²)/σ²)/α)`. -/
noncomputable def normalCSRadiusSq (σ2 τ2 α : ℝ) (n : ℕ) : ℝ :=
  2 * σ2 * (σ2 + n * τ2) / (n ^ 2 * τ2) * Real.log (√((σ2 + n * τ2) / σ2) / α)

/-- **The rejection boundary in closed form.** For `n ≥ 1`, the mSPRT statistic is at least
`1/α` iff `(s − θ₀)² ≥ (2σ²(σ² + nτ²)/(n²τ²)) log(√((σ² + nτ²)/σ²)/α)`. -/
theorem one_div_le_normalMixLR_iff {σ2 τ2 α : ℝ} (hσ : 0 < σ2) (hτ : 0 < τ2) (hα : 0 < α)
    (θ₀ : ℝ) {n : ℕ} (hn : n ≠ 0) (s : ℝ) :
    1 / α ≤ normalMixLR σ2 τ2 θ₀ n s ↔ normalCSRadiusSq σ2 τ2 α n ≤ (s - θ₀) ^ 2 := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have hD : 0 < σ2 + n * τ2 := by positivity
  have hsr : 0 < √(σ2 / (σ2 + n * τ2)) := Real.sqrt_pos.2 (by positivity)
  have hinv : √((σ2 + n * τ2) / σ2) = (√(σ2 / (σ2 + n * τ2)))⁻¹ := by
    rw [← Real.sqrt_inv, inv_div]
  have hK : 0 < 2 * σ2 * (σ2 + n * τ2) / (n ^ 2 * τ2) := by positivity
  have e1 : (√(σ2 / (σ2 + n * τ2)))⁻¹ / α = 1 / α / √(σ2 / (σ2 + n * τ2)) := by field_simp
  have e2 : (n : ℝ) ^ 2 * τ2 * (s - θ₀) ^ 2 / (2 * σ2 * (σ2 + n * τ2)) =
      (s - θ₀) ^ 2 / (2 * σ2 * (σ2 + n * τ2) / (n ^ 2 * τ2)) := by field_simp
  unfold normalMixLR normalCSRadiusSq
  rw [hinv, ← le_div_iff₀' hK, ← e2, Real.log_le_iff_le_exp (by positivity), e1,
    div_le_iff₀ hsr, mul_comm]

/-- **The normal-mixture confidence sequence.** For independent `N(θ, σ²)` observations, with
probability at least `1 − α` the squared error of the sample mean stays below
`normalCSRadiusSq σ² τ² α n` at every `n ≥ 1` simultaneously. -/
theorem normal_confSeq_closedForm [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {θ : ℝ}
    {σ2 τ2 : ℝ≥0} (h : IsIIDNormal μ X θ σ2) (hσ : σ2 ≠ 0) (hτ : τ2 ≠ 0) {α : ℝ} (hα : 0 < α) :
    μ {ω | ∃ n, n ≠ 0 ∧ normalCSRadiusSq σ2 τ2 α n ≤ (sampleMean X n ω - θ) ^ 2} ≤
      ENNReal.ofReal α := by
  refine le_trans (measure_mono ?_) (normalMixLR_typeI (τ2 := τ2) h hσ hτ hα)
  rintro ω ⟨n, hn, hle⟩
  exact ⟨n, (one_div_le_normalMixLR_iff (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hσ))
    (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hτ)) hα θ hn _).2 hle⟩

/-- The confidence sequence as intervals: with probability at least `1 − α`,
`|S_n − θ| < √(normalCSRadiusSq σ² τ² α n)` for every `n ≥ 1`. -/
theorem normal_confSeq_interval [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {θ : ℝ}
    {σ2 τ2 : ℝ≥0} (h : IsIIDNormal μ X θ σ2) (hσ : σ2 ≠ 0) (hτ : τ2 ≠ 0) {α : ℝ} (hα : 0 < α) :
    μ {ω | ∃ n, n ≠ 0 ∧ √(normalCSRadiusSq σ2 τ2 α n) ≤ |sampleMean X n ω - θ|} ≤
      ENNReal.ofReal α := by
  refine le_trans (measure_mono ?_) (normal_confSeq_closedForm (τ2 := τ2) h hσ hτ hα)
  rintro ω ⟨n, hn, hle⟩
  refine ⟨n, hn, ?_⟩
  have := (Real.sqrt_le_iff.1 hle).2
  rwa [sq_abs] at this

/-- The half-width is real: `normalCSRadiusSq ≥ 0` for `α ≤ 1`. -/
lemma normalCSRadiusSq_nonneg {σ2 τ2 α : ℝ} (hσ : 0 < σ2) (hτ : 0 < τ2) (hα0 : 0 < α)
    (hα1 : α ≤ 1) (n : ℕ) : 0 ≤ normalCSRadiusSq σ2 τ2 α n := by
  unfold normalCSRadiusSq
  refine mul_nonneg (by positivity) (Real.log_nonneg ?_)
  have h1 : (1 : ℝ) ≤ √((σ2 + n * τ2) / σ2) := by
    rw [Real.one_le_sqrt, le_div_iff₀ hσ]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hτ.le]
  rw [le_div_iff₀ hα0]
  linarith

/-- **The Proposition 1 confidence set of the normal mSPRT.** For `0 < α < 1`,
`{θ : p_n^θ > α}` is the running intersection of the closed-form intervals:
`θ` is in it iff `(S_k − θ)² < normalCSRadiusSq σ² τ² α k` for every `1 ≤ k ≤ n`. -/
theorem mem_normal_confSeq_iff {σ2 τ2 α : ℝ} (hσ : 0 < σ2) (hτ : 0 < τ2) (hα0 : 0 < α)
    (hα1 : α < 1) (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) (θ : ℝ) :
    θ ∈ confSeq (fun θ' => mPValue fun k ω => normalMixLR σ2 τ2 θ' k (sampleMean X k ω)) α n ω ↔
      ∀ k, k ≠ 0 → k ≤ n → (sampleMean X k ω - θ) ^ 2 < normalCSRadiusSq σ2 τ2 α k := by
  set f : ℕ → Ω → ℝ := fun k ω => normalMixLR σ2 τ2 θ k (sampleMean X k ω) with hf
  have hone : 1 < 1 / α := by rw [lt_div_iff₀ hα0]; linarith
  have hpos : (0 : ℝ) < max 1 (runMax f n ω) := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hmem : θ ∈ confSeq (fun θ' => mPValue fun k ω => normalMixLR σ2 τ2 θ' k (sampleMean X k ω))
      α n ω ↔ runMax f n ω < 1 / α := by
    change α < 1 / max 1 (runMax f n ω) ↔ _
    rw [lt_div_iff₀ hpos, ← lt_div_iff₀' hα0]
    exact ⟨fun h => lt_of_le_of_lt (le_max_right _ _) h, fun h => max_lt hone h⟩
  rw [hmem]
  constructor
  · intro h k hk hkn
    have hfk : f k ω < 1 / α := lt_of_le_of_lt (le_runMax f hkn ω) h
    by_contra hcon
    exact absurd ((one_div_le_normalMixLR_iff hσ hτ hα0 θ hk _).2 (not_lt.1 hcon)) (not_le.2 hfk)
  · intro h
    by_contra hcon
    obtain ⟨k, hkn, hk⟩ := (le_runMax_iff f n ω _).1 (not_lt.1 hcon)
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · have h0 : f 0 ω = 1 := by simp [hf, normalMixLR, div_self hσ.ne']
      rw [h0] at hk
      exact absurd hk (not_le.2 hone)
    · exact absurd ((one_div_le_normalMixLR_iff hσ hτ hα0 θ hkpos.ne' _).1 hk)
        (not_le.2 (h k hkpos.ne' hkn))

/-- **The normal mSPRT confidence sequence is always valid** (Proposition 1 for the normal
mSPRT): if the observations are independent `N(θ, σ²)` under `P θ` for every `θ`, the set
`{θ' : p_n^{θ'} > α}` covers the true `θ` at every stopping time with probability at least
`1 − α`. -/
theorem normal_confSeq_alwaysValid (P : ℝ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) {σ2 τ2 : ℝ≥0}
    (h : ∀ θ, IsIIDNormal (P θ) X θ σ2) (hσ : σ2 ≠ 0) (hτ : τ2 ≠ 0) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (θ : ℝ) (T : Ω → WithTop ℕ) (hT : IsStoppingTime (dataFiltration X hX) T) :
    P θ {ω | ∃ n : ℕ, T ω = n ∧ θ ∉ confSeq
      (fun θ' => mPValue fun k ω => normalMixLR σ2 τ2 θ' k (sampleMean X k ω)) α n ω} ≤
      ENNReal.ofReal α :=
  confSeq_coverage_stopping (𝒢 := dataFiltration X hX) P _
    (fun θ' => normalPValue_isAlwaysValid (h θ') hσ hτ) hα0 hα1 θ T hT

/-! ### Two streams (§6) -/

/-- Two streams of normal observations with a common known variance: the pairs `(X_i, Y_i)` are
independent across `i`, `X_i` is independent of `Y_i`, `X_i ~ N(μ₀, σ²)` and `Y_i ~ N(μ₁, σ²)`. -/
structure IsTwoStreamNormal (μ : Measure Ω) (X Y : ℕ → Ω → ℝ) (μ₀ μ₁ : ℝ) (σ2 : ℝ≥0) :
    Prop where
  measX : ∀ i, Measurable (X i)
  measY : ∀ i, Measurable (Y i)
  indep : iIndepFun (fun i ω => (X i ω, Y i ω)) μ
  indepXY : ∀ i, IndepFun (X i) (Y i) μ
  lawX : ∀ i, μ.map (X i) = gaussianReal μ₀ σ2
  lawY : ∀ i, μ.map (Y i) = gaussianReal μ₁ σ2

/-- **Two-stream reduction.** The differences `Y_i − X_i` are independent `N(μ₁ − μ₀, 2σ²)`,
whatever the nuisance mean `(μ₀ + μ₁)/2`. -/
theorem IsTwoStreamNormal.diff {X Y : ℕ → Ω → ℝ} {μ₀ μ₁ : ℝ} {σ2 : ℝ≥0}
    (h : IsTwoStreamNormal μ X Y μ₀ μ₁ σ2) :
    IsIIDNormal μ (fun i ω => Y i ω - X i ω) (μ₁ - μ₀) (σ2 + σ2) where
  meas i := (h.measY i).sub (h.measX i)
  indep := h.indep.comp (fun _ p => p.2 - p.1) fun _ => measurable_snd.sub measurable_fst
  law i := by
    have hX : HasLaw (X i) (gaussianReal μ₀ σ2) μ := ⟨(h.measX i).aemeasurable, h.lawX i⟩
    have hY : HasLaw (Y i) (gaussianReal μ₁ σ2) μ := ⟨(h.measY i).aemeasurable, h.lawY i⟩
    have hneg : HasLaw (-X i) (gaussianReal (-μ₀) σ2) μ := gaussianReal_neg hX
    have hind : IndepFun (Y i) (-X i) μ :=
      (h.indepXY i).symm.comp measurable_id measurable_neg
    have hsum := gaussianReal_add_gaussianReal_of_indepFun hind hY hneg
    have hfun : (fun ω => Y i ω - X i ω) = Y i + -X i := by
      funext ω
      simp [sub_eq_add_neg]
    rw [hfun, hsum, sub_eq_add_neg]

/-- **Type I error of the two-stream normal mSPRT.** Under the composite null `μ₀ = μ₁ = m`, for
every `m`, the mSPRT on the differences (variance `2σ²`, null value `0`) has size at most `α`. -/
theorem twoStream_typeI [IsProbabilityMeasure μ] {X Y : ℕ → Ω → ℝ} {m : ℝ} {σ2 τ2 : ℝ≥0}
    (h : IsTwoStreamNormal μ X Y m m σ2) (hσ : σ2 ≠ 0) (hτ : τ2 ≠ 0) {α : ℝ} (hα : 0 < α) :
    μ {ω | ∃ n, 1 / α ≤ normalMixLR (σ2 + σ2 : ℝ≥0) τ2 0 n
      (sampleMean (fun i ω => Y i ω - X i ω) n ω)} ≤ ENNReal.ofReal α := by
  have h2 : σ2 + σ2 ≠ 0 := by simpa using hσ
  have := normalMixLR_typeI (τ2 := τ2) h.diff h2 hτ hα
  rwa [sub_self] at this

/-- **Two-stream confidence sequence.** With probability at least `1 − α`, the difference of
sample means stays within `√(normalCSRadiusSq (2σ²) τ² α n)` of `μ₁ − μ₀` at every `n ≥ 1`. -/
theorem twoStream_confSeq [IsProbabilityMeasure μ] {X Y : ℕ → Ω → ℝ} {μ₀ μ₁ : ℝ}
    {σ2 τ2 : ℝ≥0} (h : IsTwoStreamNormal μ X Y μ₀ μ₁ σ2) (hσ : σ2 ≠ 0) (hτ : τ2 ≠ 0) {α : ℝ}
    (hα : 0 < α) :
    μ {ω | ∃ n, n ≠ 0 ∧ √(normalCSRadiusSq (σ2 + σ2 : ℝ≥0) τ2 α n) ≤
      |sampleMean (fun i ω => Y i ω - X i ω) n ω - (μ₁ - μ₀)|} ≤ ENNReal.ofReal α :=
  normal_confSeq_interval h.diff (by simpa using hσ) hτ hα

end JohariKoomenPekelisWalsh
end ExperimentLib
