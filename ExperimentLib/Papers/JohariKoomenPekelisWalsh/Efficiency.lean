/-
Exact pieces behind the efficiency results of Johari, Pekelis & Walsh (arXiv:1512.04922v3, §5 and
Appendices A–B). Theorems 2–3 and Propositions 2 and 4–6 are asymptotic and rest on cited results
(Pollak & Siegmund 1975, Lai & Siegmund 1977 and 1979, Hoeffding 1960) that the library does not
have. What is exact is formalized here. Proposition 3 is proved in `Conservative.lean`.

* `expFamInfo`, `expFamInfo_normal`, `expFamInfo_normal_mean` (eq. (10)): the information number
  `I(θ, θ₀) = (θ − θ₀)ψ'(θ) − (ψ(θ) − ψ(θ₀))`; for `N(·, v)` data it is `v(η − η₀)²/2` in the
  natural parameter `η = m/v`, i.e. `(m − m₀)²/(2v)` in the mean.
* `normal_kl`: for normal data `I(θ, θ₀)` is the expected log likelihood ratio under `θ`,
  `(θ − θ₀)²/(2σ²)`. With two streams the differences have variance `2σ²`, so
  `I(θ, 0) = θ²/(4σ²)` (`twoStream_info`); Proposition 6 prints the `b` of variance `σ²`.
* `tendsto_runLength_power` (**Proposition 2**, given eq. (10)): if `E T/L → c` and `T/L → c` in
  probability while `M/L → ∞`, then the relative run-length `E min(T, M)/M → 0` and the power
  `P(T ≤ M) → 1`.
* `relRunLength_ge_typeII`: a truncated test that stops before `M` only to reject has relative
  run-length at least its type II error, `E τ/M ≥ 1 − P(reject)`. So the ratio of
  Proposition 4 cannot tend to zero unless the average power tends to one.
* `withDensity_le_mul_add` (the change of measure behind **Proposition 3**): for an event `A`
  and likelihood ratio `ℓ`, `P₁(A) ≤ c P₀(A) + P₁(ℓ > c)`; used in `Conservative.lean`.
* `neg_inv_info_mul_log_pdf`, `mixObjective_min`, `mixture_ratio_eq` (**eq. (12)**): for normal data
  and a `N(0, γ²)` mixture the integrand of eq. (11) is `θ⁻² log γ² + 1/γ²` plus a term free of
  `γ`, so the objective is `a log γ² + p/γ²` with `a = E_G[1_A θ⁻²]` and `p = P_G(A)`. It is
  minimized at `γ² = p/a`, which is eq. (12) once `p = 2Φ(−b)` and
  `a = (2/τ²)(φ(b)/b − Φ(−b))`.
* `conjugate_firstOrder`, `conjugate_printed_sign` (**Theorem 3**, conjugate display): the
  first-order conditions give `∂q/∂γ₁ · E[wψ] = −∂q/∂γ₂ · E[wθ]`. The printed display has the
  opposite sign, which is consistent only when `∂q/∂γ₂ · E[wθ] = 0`.
-/
module

public import ExperimentLib.Papers.JohariKoomenPekelisWalsh.NormalMSPRT
public import Mathlib.Probability.ConditionalProbability

@[expose] public section

open MeasureTheory Finset Filter ProbabilityTheory Real Topology
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory

namespace ExperimentLib
namespace JohariKoomenPekelisWalsh

open Statistics.Sequential

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}

/-! ### The information number of eq. (10) -/

/-- The information number of eq. (10): `I(θ, θ₀) = (θ − θ₀)ψ'(θ) − (ψ(θ) − ψ(θ₀))`, with
`dψ` the derivative of the log-partition function `ψ`. -/
def expFamInfo (ψ dψ : ℝ → ℝ) (θ θ₀ : ℝ) : ℝ := (θ - θ₀) * dψ θ - (ψ θ - ψ θ₀)

/-- For `N(m, v)` data the natural parameter is `η = m/v` and `ψ(η) = vη²/2`, so
`I(η, η₀) = v(η − η₀)²/2`. -/
theorem expFamInfo_normal (v η η₀ : ℝ) :
    expFamInfo (fun η => v * η ^ 2 / 2) (fun η => v * η) η η₀ = v * (η - η₀) ^ 2 / 2 := by
  unfold expFamInfo
  ring

/-- In terms of the means, `I = (m − m₀)²/(2v)` for `N(m, v)` data. -/
theorem expFamInfo_normal_mean {v : ℝ} (hv : v ≠ 0) (m m₀ : ℝ) :
    expFamInfo (fun η => v * η ^ 2 / 2) (fun η => v * η) (m / v) (m₀ / v) =
      (m - m₀) ^ 2 / (2 * v) := by
  unfold expFamInfo
  field_simp
  ring

/-- **The information number is the expected log likelihood ratio.** For `N(·, σ²)` data,
`E_θ[log(f_θ(X)/f_θ₀(X))] = (θ − θ₀)²/(2σ²)`. -/
theorem normal_kl {σ2 : ℝ≥0} (hσ : σ2 ≠ 0) (θ θ₀ : ℝ) :
    ∫ x, Real.log (normalLRFactor σ2 θ₀ θ x) ∂(gaussianReal θ σ2) =
      (θ - θ₀) ^ 2 / (2 * σ2) := by
  have hσ' : (σ2 : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hσ
  have hlog : ∀ x, Real.log (normalLRFactor σ2 θ₀ θ x) =
      (θ - θ₀) / σ2 * x - (θ ^ 2 - θ₀ ^ 2) / (2 * σ2) := by
    intro x
    unfold normalLRFactor
    rw [gaussianPDFReal_ratio θ θ₀ hσ x, Real.log_exp]
    field_simp
    ring
  simp_rw [hlog]
  have hint : Integrable (fun x : ℝ => x) (gaussianReal θ σ2) :=
    (memLp_id_gaussianReal (μ := θ) (v := σ2) 1).integrable (by simp)
  rw [integral_sub (hint.const_mul _) (integrable_const _), integral_const_mul,
    integral_id_gaussianReal, integral_const]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  field_simp
  ring

/-- With two streams the differences are `N(θ, 2σ²)`, so the information number against `0` is
`θ²/(4σ²)`. The detectability set `{I(θ, 0) ≥ log(1/α)/M}` is then
`{θ² ≥ 4σ² log(1/α)/M}`: Proposition 6's `b` should carry `4σ²`, not `2σ²`. -/
theorem twoStream_info {σ2 : ℝ≥0} (hσ : σ2 ≠ 0) (θ : ℝ) :
    ∫ x, Real.log (normalLRFactor (σ2 + σ2) 0 θ x) ∂(gaussianReal θ (σ2 + σ2)) =
      θ ^ 2 / (4 * σ2) := by
  rw [normal_kl (by simpa using hσ)]
  push_cast
  ring

/-! ### Proposition 2, given eq. (10) -/

/-- **Proposition 2 follows from eq. (10).** Let `T k` be the mSPRT stopping time at level
`α_k`, `L k = log(1/α_k)` and `M k` the user's horizon. If `E T/L → c` and `T/L → c` in
probability (both implied by the `L²` convergence in eq. (10), with `c = I(θ, θ₀)⁻¹`) and
`M/L → ∞`, then the relative run-length `E min(T, M)/M → 0` and the power `P(T ≤ M) → 1`. -/
theorem tendsto_runLength_power [IsProbabilityMeasure μ] {T : ℕ → Ω → ℝ} {L M : ℕ → ℝ} {c : ℝ}
    (hT0 : ∀ k ω, 0 ≤ T k ω) (hTint : ∀ k, Integrable (T k) μ) (hL : ∀ k, 0 < L k)
    (hM : ∀ k, 0 < M k) (hML : Tendsto (fun k => M k / L k) atTop atTop)
    (hmean : Tendsto (fun k => (∫ ω, T k ω ∂μ) / L k) atTop (𝓝 c))
    (hprob : ∀ ε > 0, Tendsto (fun k => μ.real {ω | ε < |T k ω / L k - c|}) atTop (𝓝 0)) :
    Tendsto (fun k => (∫ ω, min (T k ω) (M k) ∂μ) / M k) atTop (𝓝 0) ∧
      Tendsto (fun k => μ.real {ω | T k ω ≤ M k}) atTop (𝓝 1) := by
  constructor
  · have hLM : Tendsto (fun k => L k / M k) atTop (𝓝 0) := by
      refine hML.inv_tendsto_atTop.congr fun k => ?_
      simp [inv_div]
    have hup : Tendsto (fun k => (∫ ω, T k ω ∂μ) / L k * (L k / M k)) atTop (𝓝 0) := by
      simpa using hmean.mul hLM
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun k => ?_)
      (fun k => ?_)
    · exact div_nonneg (integral_nonneg fun ω => le_min (hT0 k ω) (hM k).le) (hM k).le
    · have h1 : ∫ ω, min (T k ω) (M k) ∂μ ≤ ∫ ω, T k ω ∂μ :=
        integral_mono_of_nonneg (Eventually.of_forall fun ω => le_min (hT0 k ω) (hM k).le)
          (hTint k) (Eventually.of_forall fun ω => min_le_left _ _)
      have h2 : (∫ ω, T k ω ∂μ) / L k * (L k / M k) = (∫ ω, T k ω ∂μ) / M k := by
        have := (hL k).ne'
        field_simp
      show (∫ ω, min (T k ω) (M k) ∂μ) / M k ≤ (∫ ω, T k ω ∂μ) / L k * (L k / M k)
      rw [h2]
      exact div_le_div_of_nonneg_right h1 (hM k).le
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun k => 1 - μ.real {ω | 1 < |T k ω / L k - c|}) (h := fun _ => (1 : ℝ)) ?_
      tendsto_const_nhds ?_ ?_
    · simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hprob 1 one_pos)
    · filter_upwards [hML.eventually_ge_atTop (c + 1)] with k hk
      have hcover : (Set.univ : Set Ω) ⊆
          {ω | T k ω ≤ M k} ∪ {ω | 1 < |T k ω / L k - c|} := by
        intro ω _
        by_cases h : T k ω ≤ M k
        · exact Or.inl h
        · right
          have h' : M k / L k < T k ω / L k :=
            (div_lt_div_iff_of_pos_right (hL k)).2 (not_le.1 h)
          have h'' : 1 < T k ω / L k - c := by linarith
          exact lt_of_lt_of_le h'' (le_abs_self _)
      have h1 := measureReal_mono (μ := μ) hcover
      have h2 := measureReal_union_le (μ := μ) {ω | T k ω ≤ M k} {ω | 1 < |T k ω / L k - c|}
      rw [probReal_univ] at h1
      linarith
    · exact Eventually.of_forall fun k => measureReal_le_one

/-! ### Relative run-length and type II error -/

/-- **Relative run-length is at least the type II error** for a truncated test that stops
before the horizon `M` only to reject (the `(M, α)` user of §5.1): `E τ/M ≥ 1 − P(reject)`. -/
theorem relRunLength_ge_typeII [IsProbabilityMeasure μ] {τ : Ω → ℕ} {M : ℕ} (hM : 0 < M)
    (hτ : Measurable τ) (hle : ∀ ω, τ ω ≤ M) {rej : Set Ω} (hrej : MeasurableSet rej)
    (hstop : ∀ ω, ω ∉ rej → τ ω = M) :
    1 - μ.real rej ≤ (∫ ω, (τ ω : ℝ) ∂μ) / M := by
  have hM' : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hint : Integrable (fun ω => (τ ω : ℝ)) μ := by
    refine Integrable.of_bound (C := (M : ℝ)) (measurable_from_top.comp hτ).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hle ω
  have hpt : ∀ ω, rejᶜ.indicator (fun _ => (M : ℝ)) ω ≤ (τ ω : ℝ) := by
    intro ω
    by_cases hω : ω ∈ rej
    · simp [hω]
    · simp [hω, hstop ω hω]
  have h1 : ∫ ω, rejᶜ.indicator (fun _ => (M : ℝ)) ω ∂μ ≤ ∫ ω, (τ ω : ℝ) ∂μ :=
    integral_mono ((integrable_const _).indicator hrej.compl) hint hpt
  rw [integral_indicator hrej.compl, setIntegral_const, smul_eq_mul, measureReal_compl hrej,
    probReal_univ] at h1
  rw [le_div_iff₀ hM']
  linarith

/-! ### The change of measure behind Proposition 3 -/

/-- **Change of measure.** If `P₁` has likelihood ratio `ℓ` against `P₀`, then for every event
`A` and threshold `c`, `P₁(A) ≤ c P₀(A) + P₁(ℓ > c)`. With `A` the rejection event of a test of
size `α` on `M` observations this bounds the power by `cα + P₁(ℓ_M > c)`, which is the exact
inequality behind Proposition 3. -/
theorem withDensity_le_mul_add (μ₀ : Measure Ω) {ℓ : Ω → ℝ≥0∞} (hℓ : Measurable ℓ) {A : Set Ω}
    (hA : MeasurableSet A) (c : ℝ≥0∞) :
    μ₀.withDensity ℓ A ≤ c * μ₀ A + μ₀.withDensity ℓ {ω | c < ℓ ω} := by
  have hB : MeasurableSet {ω | c < ℓ ω} := measurableSet_lt measurable_const hℓ
  have hsplit : A = (A ∩ {ω | c < ℓ ω}ᶜ) ∪ (A ∩ {ω | c < ℓ ω}) := by
    rw [← Set.inter_union_distrib_left, Set.compl_union_self, Set.inter_univ]
  have h1 : μ₀.withDensity ℓ (A ∩ {ω | c < ℓ ω}ᶜ) ≤ c * μ₀ A := by
    rw [withDensity_apply _ (hA.inter hB.compl)]
    calc ∫⁻ ω in A ∩ {ω | c < ℓ ω}ᶜ, ℓ ω ∂μ₀ ≤ ∫⁻ _ in A ∩ {ω | c < ℓ ω}ᶜ, c ∂μ₀ :=
          setLIntegral_mono' (hA.inter hB.compl) fun ω hω => not_lt.1 hω.2
      _ = c * μ₀ (A ∩ {ω | c < ℓ ω}ᶜ) := setLIntegral_const _ _
      _ ≤ c * μ₀ A := by gcongr; exact Set.inter_subset_left
  calc μ₀.withDensity ℓ A
      ≤ μ₀.withDensity ℓ (A ∩ {ω | c < ℓ ω}ᶜ) + μ₀.withDensity ℓ (A ∩ {ω | c < ℓ ω}) := by
        conv_lhs => rw [hsplit]
        exact measure_union_le _ _
    _ ≤ c * μ₀ A + μ₀.withDensity ℓ {ω | c < ℓ ω} :=
        add_le_add h1 (measure_mono Set.inter_subset_right)

/-! ### Eq. (12): the optimal normal mixture -/

/-- The integrand of eq. (11) for normal data (`I(θ, 0) = θ²/2`) and the `N(0, γ²)` mixing
density `h_γ`: `−I(θ, 0)⁻¹ log h_γ(θ) = θ⁻² log γ² + 1/γ² + θ⁻² log(2π)`. -/
theorem neg_inv_info_mul_log_pdf {γ2 : ℝ≥0} (hγ : γ2 ≠ 0) {θ : ℝ} (hθ : θ ≠ 0) :
    -(θ ^ 2 / 2)⁻¹ * Real.log (gaussianPDFReal 0 γ2 θ) =
      (θ ^ 2)⁻¹ * Real.log γ2 + 1 / γ2 + (θ ^ 2)⁻¹ * Real.log (2 * π) := by
  have hγ' : (0 : ℝ) < γ2 := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hγ)
  have hsq : (0 : ℝ) < √(2 * π * γ2) := Real.sqrt_pos.2 (by positivity)
  rw [gaussianPDFReal, Real.log_mul (inv_ne_zero hsq.ne') (exp_pos _).ne', Real.log_inv,
    Real.log_sqrt (by positivity), Real.log_exp, Real.log_mul (by positivity) hγ'.ne']
  field_simp
  ring

/-- The part of the objective of eq. (11) that depends on the mixing variance `γ²`:
`a log γ² + p/γ²`, with `a = E_G[1_A θ⁻²]` and `p = P_G(A)`. -/
noncomputable def mixObjective (a p g2 : ℝ) : ℝ := a * Real.log g2 + p / g2

/-- **The optimal mixing variance.** `a log γ² + p/γ²` is minimized over `γ² > 0` at
`γ² = p/a`. -/
theorem mixObjective_min {a p : ℝ} (ha : 0 < a) (hp : 0 < p) {g2 : ℝ} (hg : 0 < g2) :
    mixObjective a p (p / a) ≤ mixObjective a p g2 := by
  unfold mixObjective
  have hx : 0 < p / (a * g2) := by positivity
  have hlog := Real.log_le_sub_one_of_pos hx
  have h1 : Real.log (p / (a * g2)) = Real.log (p / a) - Real.log g2 := by
    rw [← div_div, Real.log_div (by positivity) hg.ne']
  have h2 : p / (p / a) = a := by field_simp
  have h3 : a * (p / (a * g2)) = p / g2 := by field_simp
  have h4 := mul_le_mul_of_nonneg_left hlog ha.le
  rw [h1, mul_sub, mul_sub, h3, mul_one] at h4
  rw [h2]
  linarith

/-- **Eq. (12).** With `p = 2Φ(−b)` and `a = (2/τ²)(φ(b)/b − Φ(−b))`, the minimizer `p/a` is
`τ² Φ(−b)/(φ(b)/b − Φ(−b))`. -/
theorem mixture_ratio_eq {τ2 Φb φb b : ℝ} (hτ : τ2 ≠ 0) (hden : φb / b - Φb ≠ 0) :
    2 * Φb / (2 / τ2 * (φb / b - Φb)) = τ2 * (Φb / (φb / b - Φb)) := by
  field_simp

/-! ### Theorem 3: the conjugate-prior display -/

/-- **First-order conditions for a conjugate mixing density** `h_γ = q(γ) exp(γ₁θ − γ₂ψ(θ))` in
eq. (11). With the weight `w = 1_A I⁻¹`, `W = E[w]`, `Wθ = E[wθ]` and `Wψ = E[wψ(θ)]`,
stationarity in `γ₁` and `γ₂` reads `W q₁/q + Wθ = 0` and `W q₂/q − Wψ = 0`, where
`q₁ = ∂q/∂γ₁` and `q₂ = ∂q/∂γ₂`. Hence `q₁ Wψ = −q₂ Wθ`. -/
theorem conjugate_firstOrder {q q₁ q₂ W Wθ Wψ : ℝ} (h1 : W * (q₁ / q) + Wθ = 0)
    (h2 : W * (q₂ / q) - Wψ = 0) : q₁ * Wψ = -(q₂ * Wθ) := by
  have e1 : Wθ = -(W * (q₁ / q)) := by linarith
  have e2 : Wψ = W * (q₂ / q) := by linarith
  rw [e1, e2]
  ring

/-- Theorem 3 prints `q₁/q₂ = E[wθ]/E[wψ]`, i.e. `q₁ Wψ = q₂ Wθ`. Together with the first-order
conditions this forces `q₂ Wθ = 0`: the printed sign is right only in the symmetric case. -/
theorem conjugate_printed_sign {q q₁ q₂ W Wθ Wψ : ℝ} (h1 : W * (q₁ / q) + Wθ = 0)
    (h2 : W * (q₂ / q) - Wψ = 0) (hprinted : q₁ * Wψ = q₂ * Wθ) : q₂ * Wθ = 0 := by
  have := conjugate_firstOrder h1 h2
  linarith

end JohariKoomenPekelisWalsh
end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.JohariKoomenPekelisWalsh

@[deprecated (since := "2026-12-13")] alias prop2_of_eq10 := tendsto_runLength_power
@[deprecated (since := "2026-12-13")] alias eq12_ratio := mixture_ratio_eq

end ExperimentLib.JohariKoomenPekelisWalsh
