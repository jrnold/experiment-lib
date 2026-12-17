module

public import ExperimentLib.Papers.DoudchenkoEtAl.Setting
public import ExperimentLib.Probability.FairCoin
public import Mathlib.Probability.Moments.Variance

/-!
# The variance upper bound of Section 3.3.2

[doudchenko2020] state that the inverse-propensity-weighted estimator
`μ̂(e) = n⁻¹ ∑ᵢ 1{Eᵢ = e} Yᵢ / r(e, Wᵢ)` satisfies
`Var(μ̂(e)) ≤ M² Pr(E = e) / (n δ²) ≤ M² / (n δ²)` under bounded outcomes `|Yᵢ| ≤ M` and positivity
`r ≥ δ`. The appendix proof also assumes the summands are uncorrelated.

* `variance_bound_repair`: under the appendix's assumption the bound holds, with `Pr(E = e)` the
  average of `Pr(Eᵢ = e)`; `variance_bound_repair_simple` gives `M² / (n δ²)`.
* `variance_bound_counterexample`: without it both bounds fail. Five outcome units share one
  diversion unit, treated by a fair coin, so `Eᵢ = Z` for all `i`; with `Yᵢ(e) = 3`, `M = 3` and
  `δ = r(1, W) = 1/2`, `Var(μ̂(1)) = 9`, above `M² Pr(E = 1)/(n δ²) = 18/5` and
  `M²/(n δ²) = 36/5`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory ExperimentLib.Statistics.Causal ExperimentLib.Probability

namespace ExperimentLib.DoudchenkoEtAl

section Repair

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}

/-- The summand `Xᵢ = 1{Aᵢ} Yᵢ / rᵢ` of the weighted estimator. -/
noncomputable def ipwTerm (A : Fin n → Ω → Bool) (Y r : Fin n → Ω → ℝ) (i : Fin n) (ω : Ω) : ℝ :=
  treatedIndicator (A i) ω * Y i ω / r i ω

theorem abs_ipwTerm_le {A : Fin n → Ω → Bool} {Y r : Fin n → Ω → ℝ} {M δ : ℝ} (hδ : 0 < δ)
    {i : Fin n} {ω : Ω} (hY : |Y i ω| ≤ M) (hr : δ ≤ r i ω) :
    |ipwTerm A Y r i ω| ≤ M / δ := by
  have hr0 : 0 < r i ω := hδ.trans_le hr
  have hM : 0 ≤ M := (abs_nonneg _).trans hY
  have hI : |treatedIndicator (A i) ω| ≤ 1 := by
    simpa [Real.norm_eq_abs] using norm_treatedIndicator_le (A i) ω
  rw [ipwTerm, abs_div, abs_of_pos hr0, abs_mul]
  calc |treatedIndicator (A i) ω| * |Y i ω| / r i ω ≤ 1 * M / r i ω := by
        gcongr
    _ ≤ M / δ := by rw [one_mul]; exact div_le_div_of_nonneg_left hM hδ hr

theorem sq_ipwTerm_le {A : Fin n → Ω → Bool} {Y r : Fin n → Ω → ℝ} {M δ : ℝ} (hδ : 0 < δ)
    {i : Fin n} {ω : Ω} (hY : |Y i ω| ≤ M) (hr : δ ≤ r i ω) :
    ipwTerm A Y r i ω ^ 2 ≤ M ^ 2 / δ ^ 2 * treatedIndicator (A i) ω := by
  by_cases h : A i ω = true
  · have hI : treatedIndicator (A i) ω = 1 := by simp [h]
    rw [hI, mul_one, ← div_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_ipwTerm_le hδ hY hr) 2
  · have hI : treatedIndicator (A i) ω = 0 := by simp [h]
    simp [ipwTerm, hI]

/-- **Section 3.3.2, repaired.** If the summands are pairwise uncorrelated, `|Yᵢ| ≤ M` and
`rᵢ ≥ δ > 0` almost surely, then `Var(n⁻¹ ∑ᵢ Xᵢ) ≤ (M²/δ²) · (n⁻¹ ∑ᵢ Pr(Aᵢ)) / n`. -/
theorem variance_bound_repair (hn : 0 < n) {A : Fin n → Ω → Bool} {Y r : Fin n → Ω → ℝ}
    {M δ : ℝ} (hδ : 0 < δ) (hA : ∀ i, Measurable (A i)) (hYm : ∀ i, Measurable (Y i))
    (hrm : ∀ i, Measurable (r i)) (hY : ∀ i, ∀ᵐ ω ∂μ, |Y i ω| ≤ M)
    (hr : ∀ i, ∀ᵐ ω ∂μ, δ ≤ r i ω)
    (hunc : ∀ i j, i ≠ j → cov[ipwTerm A Y r i, ipwTerm A Y r j; μ] = 0) :
    Var[fun ω ↦ (∑ i, ipwTerm A Y r i ω) / n; μ] ≤
      M ^ 2 / δ ^ 2 * ((∑ i, μ.real {ω | A i ω = true}) / n) / n := by
  have hmeas : ∀ i, Measurable (ipwTerm A Y r i) := fun i ↦
    (((measurable_const.indicator ((hA i) (measurableSet_singleton true))).mul (hYm i)).div
      (hrm i))
  have hL2 : ∀ i, MemLp (ipwTerm A Y r i) 2 μ := fun i ↦
    MemLp.of_bound (hmeas i).aestronglyMeasurable (M / δ) (by
      filter_upwards [hY i, hr i] with ω h1 h2
      rw [Real.norm_eq_abs]; exact abs_ipwTerm_le hδ h1 h2)
  have hsq : ∀ i, Var[ipwTerm A Y r i; μ] ≤ M ^ 2 / δ ^ 2 * μ.real {ω | A i ω = true} := by
    intro i
    refine (variance_le_expectation_sq (hmeas i).aestronglyMeasurable).trans ?_
    have hmono : ∫ ω, (ipwTerm A Y r i ^ 2) ω ∂μ ≤
        ∫ ω, M ^ 2 / δ ^ 2 * treatedIndicator (A i) ω ∂μ := by
      refine integral_mono_ae ((hL2 i).integrable_sq)
        ((treatedIndicator_integrable (hA i)).const_mul _) ?_
      filter_upwards [hY i, hr i] with ω h1 h2
      exact sq_ipwTerm_le hδ h1 h2
    refine hmono.trans (le_of_eq ?_)
    rw [integral_const_mul]
    congr 1
    unfold treatedIndicator
    rw [integral_indicator_const _
      (show MeasurableSet {ω | A i ω = true} from (hA i) (measurableSet_singleton true))]
    simp
  have hfun : (fun ω ↦ (∑ i, ipwTerm A Y r i ω) / n) =
      fun ω ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.univ, ipwTerm A Y r i ω := by
    funext ω; rw [div_eq_inv_mul]
  have hsum : Var[fun ω ↦ ∑ i ∈ Finset.univ, ipwTerm A Y r i ω; μ] =
      ∑ i, Var[ipwTerm A Y r i; μ] := by
    rw [variance_fun_sum' (fun i _ ↦ hL2 i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i (fun j _ hji ↦ hunc i j (Ne.symm hji)) (by simp),
      covariance_self (hmeas i).aemeasurable]
  rw [hfun, variance_const_mul, hsum]
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  calc ((n : ℝ)⁻¹) ^ 2 * ∑ i, Var[ipwTerm A Y r i; μ] ≤
      ((n : ℝ)⁻¹) ^ 2 * ∑ i, M ^ 2 / δ ^ 2 * μ.real {ω | A i ω = true} := by
        gcongr with i _; exact hsq i
    _ = M ^ 2 / δ ^ 2 * ((∑ i, μ.real {ω | A i ω = true}) / n) / n := by
        rw [← Finset.mul_sum]; field_simp

/-- **Section 3.3.2, repaired, simpler form:** `Var(n⁻¹ ∑ᵢ Xᵢ) ≤ M² / (n δ²)`. -/
theorem variance_bound_repair_simple (hn : 0 < n) {A : Fin n → Ω → Bool} {Y r : Fin n → Ω → ℝ}
    {M δ : ℝ} (hδ : 0 < δ) (hA : ∀ i, Measurable (A i)) (hYm : ∀ i, Measurable (Y i))
    (hrm : ∀ i, Measurable (r i)) (hY : ∀ i, ∀ᵐ ω ∂μ, |Y i ω| ≤ M)
    (hr : ∀ i, ∀ᵐ ω ∂μ, δ ≤ r i ω)
    (hunc : ∀ i j, i ≠ j → cov[ipwTerm A Y r i, ipwTerm A Y r j; μ] = 0) :
    Var[fun ω ↦ (∑ i, ipwTerm A Y r i ω) / n; μ] ≤ M ^ 2 / (n * δ ^ 2) := by
  refine (variance_bound_repair hn hδ hA hYm hrm hY hr hunc).trans ?_
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hP : (∑ i, μ.real {ω | A i ω = true}) / n ≤ 1 := by
    rw [div_le_one hnr]
    calc ∑ i, μ.real {ω | A i ω = true} ≤ ∑ _i : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ measureReal_le_one
      _ = n := by simp
  have hc : 0 ≤ M ^ 2 / δ ^ 2 := by positivity
  calc M ^ 2 / δ ^ 2 * ((∑ i, μ.real {ω | A i ω = true}) / n) / n ≤ M ^ 2 / δ ^ 2 * 1 / n := by
        gcongr
    _ = M ^ 2 / (n * δ ^ 2) := by field_simp

end Repair

section Counterexample

/-- `true ↦ 1`, `false ↦ 0`. -/
def b2r (b : Bool) : ℝ := if b then 1 else 0

/-- Every outcome unit's exposure is the shared diversion unit's coin. -/
def sharedExpo (z : Bool) : ℝ := b2r z

/-- The network: one fixed graph. -/
def sharedNet (_ : Bool) : Unit := ()

/-- Constant potential outcomes `Y(e) = 3`. -/
def sharedPot (_ : ℝ) (_ : Bool) : ℝ := 3

theorem gps_shared : gps sharedExpo sharedNet 1 fairCoin = fun _ ↦ 1 / 2 := by
  have hn : netSigma sharedNet = (⊥ : MeasurableSpace Bool) :=
    show MeasurableSpace.comap (fun _ : Bool ↦ ()) _ = ⊥ from MeasurableSpace.comap_const ()
  unfold gps propensityScore
  rw [hn, condExp_bot]
  funext _
  rw [integral_fairCoin]
  simp [atLevel, sharedExpo, b2r]

/-- The weighted estimator `μ̂(1)` with five units sharing one diversion unit. -/
noncomputable def sharedEstimator (z : Bool) : ℝ :=
  (∑ _i : Fin 5, treatedIndicator (atLevel sharedExpo 1) z * observed sharedExpo sharedPot z /
    gps sharedExpo sharedNet 1 fairCoin z) / 5

/-- **Section 3.3.2's bound fails without uncorrelated summands.** Five outcome units share one
diversion unit: `|Y| ≤ 3`, `r(1, W) = 1/2 ≥ δ = 1/2`, `Pr(E = 1) = 1/2`, but
`Var(μ̂(1)) = 9 > 18/5 = M² Pr(E = 1)/(n δ²)` and `9 > 36/5 = M²/(n δ²)`. -/
theorem variance_bound_counterexample :
    (∀ e z, |sharedPot e z| ≤ 3) ∧ (∀ z, 1 / 2 ≤ gps sharedExpo sharedNet 1 fairCoin z) ∧
      fairCoin.real {z | sharedExpo z = 1} = 1 / 2 ∧
      Var[sharedEstimator; fairCoin] = 9 ∧
      (3 : ℝ) ^ 2 / (1 / 2) ^ 2 * (1 / 2) / 5 < Var[sharedEstimator; fairCoin] ∧
      (3 : ℝ) ^ 2 / (5 * (1 / 2) ^ 2) < Var[sharedEstimator; fairCoin] := by
  have hest : sharedEstimator = fun z ↦ 6 * b2r z := by
    funext z
    cases z <;> simp [sharedEstimator, gps_shared, atLevel, observed, sharedExpo, sharedPot, b2r]
    norm_num
  have hvar : Var[sharedEstimator; fairCoin] = 9 := by
    rw [variance_eq_sub (MemLp.of_discrete), hest]
    simp only [Pi.pow_apply, integral_fairCoin, b2r]
    norm_num
  refine ⟨fun _ _ ↦ by simp [sharedPot], fun z ↦ by simp [gps_shared], ?_, hvar, ?_, ?_⟩
  · have : {z : Bool | sharedExpo z = 1} = {true} := by
      ext z; cases z <;> simp [sharedExpo, b2r]
    rw [this, fairCoin_real_singleton]
  · rw [hvar]; norm_num
  · rw [hvar]; norm_num

end Counterexample

end ExperimentLib.DoudchenkoEtAl
