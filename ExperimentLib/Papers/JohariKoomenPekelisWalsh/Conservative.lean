/-
Proposition 3 of Johari, Pekelis & Walsh (arXiv:1512.04922v3): when the user waits for
`M = o(log(1/α))` observations, no feasible decision rule has power at any fixed `θ`.

* `measure_eq_withDensity_prod`: on events that depend on finitely many independent observations,
  `P₁` has density `∏ g(X_i)` against `P₀` when each observation has density `g`.
* `IsIIDExpFam.measure_eq_withDensity`: the exponential-family case, with `g` the likelihood ratio
  `exp((θ − θ₀)x − (ψ(θ) − ψ(θ₀)))`.
* `tendsto_power_zero` (**Proposition 3**): for any events `A k` in the past at `M k` with
  `P_θ₀(A k) ≤ α k`, `α k → 0`, `M k → ∞` and `M k / log(1/α k) → 0`, `P_θ(A k) → 0`.
  `tendsto_power_zero_of_rules` states it for truncated decision rules `(T, δ)`.

The proof is the change of measure `P_θ(A) ≤ c P_θ₀(A) + P_θ(ℓ_M > c)` with `c = exp((M+1)(I+1))`,
where `I` is the mean of the log likelihood ratio under `θ`, and the strong law of large numbers.
-/
module

public import ExperimentLib.Papers.JohariKoomenPekelisWalsh.Efficiency
public import ExperimentLib.Papers.JohariKoomenPekelisWalsh.Witness
public import Mathlib.Probability.StrongLaw
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

@[expose] public section

open MeasureTheory Finset Filter ProbabilityTheory Real Topology
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory

namespace ExperimentLib
namespace JohariKoomenPekelisWalsh

open Statistics.Sequential

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- **Change of measure on finitely many independent observations.** If under `μ₀` and `μ₁` the
`X i` are independent, and the law of each `X i` under `μ₁` has density `g` against its law under
`μ₀`, then on every event determined by `(X i)_{i ∈ ι}` the measure `μ₁` has density `∏ g(X i)`
against `μ₀`. -/
lemma measure_eq_withDensity_prod {ι : Type*} [Fintype ι] {μ₀ μ₁ : Measure Ω} {X : ι → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (h₀ : iIndepFun X μ₀) (h₁ : iIndepFun X μ₁) {g : ℝ → ℝ≥0∞}
    (hg : Measurable g) (hlaw : ∀ i, μ₁.map (X i) = (μ₀.map (X i)).withDensity g)
    {B : Set (ι → ℝ)} (hB : MeasurableSet B) :
    μ₁ ((fun ω i => X i ω) ⁻¹' B) =
      μ₀.withDensity (fun ω => ∏ i, g (X i ω)) ((fun ω i => X i ω) ⁻¹' B) := by
  have hXm : Measurable fun ω i => X i ω := measurable_pi_iff.2 hX
  have := h₁.isProbabilityMeasure
  have hprob : ∀ i, IsProbabilityMeasure (μ₁.map (X i)) := fun i =>
    (Measure.isProbabilityMeasure_map_iff (hX i).aemeasurable).2 inferInstance
  have hpi : Measure.pi (fun i => μ₁.map (X i)) =
      (μ₀.withDensity fun ω => ∏ i, g (X i ω)).map fun ω i => X i ω := by
    refine Measure.pi_eq fun s hs => ?_
    have hpre : MeasurableSet ((fun ω i => X i ω) ⁻¹' Set.univ.pi s) :=
      hXm (MeasurableSet.univ_pi hs)
    rw [Measure.map_apply hXm (MeasurableSet.univ_pi hs), withDensity_apply _ hpre,
      ← lintegral_indicator hpre]
    have hprod : ∀ ω, ((fun ω i => X i ω) ⁻¹' Set.univ.pi s).indicator
        (fun ω => ∏ i, g (X i ω)) ω = ∏ i, (s i).indicator g (X i ω) := by
      intro ω
      by_cases h : ∀ i, X i ω ∈ s i
      · rw [Set.indicator_of_mem (by simpa using h)]
        exact prod_congr rfl fun i _ => (Set.indicator_of_mem (h i) _).symm
      · rw [Set.indicator_of_notMem (by simpa using h)]
        push Not at h
        obtain ⟨i, hi⟩ := h
        exact (prod_eq_zero (mem_univ i) (Set.indicator_of_notMem hi _)).symm
    simp_rw [hprod]
    have hgi : ∀ i, Measurable ((s i).indicator g) := fun i => hg.indicator (hs i)
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun univ
      (fun i ω => (s i).indicator g (X i ω)) (h₀.comp _ hgi) fun i => (hgi i).comp (hX i)]
    refine prod_congr rfl fun i _ => ?_
    rw [hlaw i, withDensity_apply _ (hs i), ← lintegral_indicator (hs i),
      lintegral_map (hgi i) (hX i)]
  rw [← Measure.map_apply hXm hB, h₁.map_fun_eq_pi_map fun i => (hX i).aemeasurable, hpi,
    Measure.map_apply hXm hB]

/-- The likelihood ratio of one observation, `exp((θ − θ₀)x − (ψ(θ) − ψ(θ₀)))`. -/
noncomputable def lrFactor (ψ : ℝ → ℝ) (θ₀ θ x : ℝ) : ℝ := exp ((θ - θ₀) * x - (ψ θ - ψ θ₀))

lemma measurable_lrFactor (ψ : ℝ → ℝ) (θ₀ θ : ℝ) : Measurable (lrFactor ψ θ₀ θ) :=
  ((measurable_id.const_mul (θ - θ₀)).sub_const _).exp

/-- The law of one observation under `θ` has density `lrFactor` against its law under `θ₀`. -/
lemma expFam_withDensity_lrFactor {ν : Measure ℝ} {f₀ ψ : ℝ → ℝ} (hf₀ : Measurable f₀)
    (hnn : ∀ x, 0 ≤ f₀ x) (θ₀ θ : ℝ) :
    (ν.withDensity fun x => ENNReal.ofReal (expFam f₀ ψ θ x)) =
      (ν.withDensity fun x => ENNReal.ofReal (expFam f₀ ψ θ₀ x)).withDensity
        fun x => ENNReal.ofReal (lrFactor ψ θ₀ θ x) := by
  have hm : Measurable fun x => ENNReal.ofReal (expFam f₀ ψ θ₀ x) :=
    (hf₀.mul ((measurable_id.const_mul θ₀).sub_const _).exp).ennreal_ofReal
  rw [← withDensity_mul _ hm (measurable_lrFactor ψ θ₀ θ).ennreal_ofReal]
  congr 1
  funext x
  have h0 : 0 ≤ expFam f₀ ψ θ₀ x := mul_nonneg (hnn x) (exp_pos _).le
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul h0]
  congr 1
  unfold expFam lrFactor
  rw [mul_assoc, ← exp_add]
  congr 2
  ring

/-- **The likelihood ratio of the first observations.** On events in the past at `n` the law under
`θ` has density `∏_{i ≤ n} exp((θ − θ₀)X_i − (ψ(θ) − ψ(θ₀)))` against the law under `θ₀`. -/
theorem IsIIDExpFam.measure_eq_withDensity {μ₀ μ₁ : Measure Ω} {X : ℕ → Ω → ℝ} {ν : Measure ℝ}
    {f₀ ψ : ℝ → ℝ} {θ₀ θ : ℝ} (h₀ : IsIIDExpFam μ₀ X ν f₀ ψ θ₀) (h₁ : IsIIDExpFam μ₁ X ν f₀ ψ θ)
    (hf₀ : Measurable f₀) (hnn : ∀ x, 0 ≤ f₀ x) {n : ℕ} {A : Set Ω}
    (hA : MeasurableSet[dataFiltration X h₀.meas n] A) :
    μ₁ A = μ₀.withDensity
      (fun ω => ∏ i : Set.Iic n, ENNReal.ofReal (lrFactor ψ θ₀ θ (X i ω))) A := by
  rw [dataFiltration, Filtration.natural_eq_comap] at hA
  obtain ⟨B, hB, rfl⟩ := hA
  exact measure_eq_withDensity_prod (X := fun (i : Set.Iic n) => X i) (fun i => h₀.meas i)
    (h₀.indep.precomp (g := fun i : Set.Iic n => (i : ℕ)) Subtype.val_injective)
    (h₁.indep.precomp (g := fun i : Set.Iic n => (i : ℕ)) Subtype.val_injective)
    (measurable_lrFactor ψ θ₀ θ).ennreal_ofReal
    (fun i => by rw [h₀.law, h₁.law, expFam_withDensity_lrFactor hf₀ hnn θ₀ θ]) hB

/-- **Proposition 3.** Let the data be iid from a one-parameter exponential family with finite mean
under `θ`. Let `A k` be the rejection event of a decision rule that uses at most `M k` observations
and has size at most `α k`. If `α k → 0`, `M k → ∞` and `M k / log(1/α k) → 0`, the power
`P_θ(A k)` tends to zero. -/
theorem tendsto_power_zero {μ₀ μ₁ : Measure Ω} [IsProbabilityMeasure μ₁] {X : ℕ → Ω → ℝ}
    {ν : Measure ℝ} {f₀ ψ : ℝ → ℝ} {θ₀ θ : ℝ} (h₀ : IsIIDExpFam μ₀ X ν f₀ ψ θ₀)
    (h₁ : IsIIDExpFam μ₁ X ν f₀ ψ θ) (hf₀ : Measurable f₀) (hnn : ∀ x, 0 ≤ f₀ x)
    (hint : Integrable (X 0) μ₁) {α : ℕ → ℝ} {M : ℕ → ℕ} (hα0 : ∀ k, 0 < α k)
    (hα : Tendsto α atTop (𝓝 0)) (hM : Tendsto M atTop atTop)
    (hMα : Tendsto (fun k => (M k : ℝ) / Real.log (1 / α k)) atTop (𝓝 0)) (A : ℕ → Set Ω)
    (hA : ∀ k, MeasurableSet[dataFiltration X h₀.meas (M k)] (A k))
    (hsize : ∀ k, μ₀ (A k) ≤ ENNReal.ofReal (α k)) :
    Tendsto (fun k => μ₁ (A k)) atTop (𝓝 0) := by
  -- the log likelihood ratio of one observation and its mean
  set Y : ℕ → Ω → ℝ := fun i ω => (θ - θ₀) * X i ω - (ψ θ - ψ θ₀) with hY
  have hYm : ∀ i, Measurable (Y i) := fun i => ((h₀.meas i).const_mul _).sub_const _
  set I : ℝ := μ₁[Y 0] with hI
  set S : ℕ → Ω → ℝ := fun n ω => ∑ i ∈ range n, Y i ω with hS
  have hSm : ∀ n, Measurable (S n) := fun n => Finset.measurable_sum _ fun i _ => hYm i
  have hlaw : ∀ i, IdentDistrib (Y i) (Y 0) μ₁ μ₁ := by
    intro i
    have h : IdentDistrib (X i) (X 0) μ₁ μ₁ :=
      ⟨(h₁.meas i).aemeasurable, (h₁.meas 0).aemeasurable, by rw [h₁.law, h₁.law]⟩
    exact h.comp (u := fun x => (θ - θ₀) * x - (ψ θ - ψ θ₀))
      ((measurable_id.const_mul _).sub_const _)
  have hind : Pairwise fun i j => IndepFun (Y i) (Y j) μ₁ := fun i j hij =>
    (h₁.indep.indepFun hij).comp (φ := fun x => (θ - θ₀) * x - (ψ θ - ψ θ₀))
      (ψ := fun x => (θ - θ₀) * x - (ψ θ - ψ θ₀)) ((measurable_id.const_mul _).sub_const _)
      ((measurable_id.const_mul _).sub_const _)
  have hYint : Integrable (Y 0) μ₁ := (hint.const_mul _).sub (integrable_const _)
  have hslln := strong_law_ae_real Y hYint hind hlaw
  have hmeasure : TendstoInMeasure μ₁ (fun n ω => S n ω / n) atTop fun _ => I :=
    tendstoInMeasure_of_tendsto_ae (fun n => ((hSm n).div_const _).aestronglyMeasurable) hslln
  have htail : Tendsto (fun n : ℕ => μ₁ {ω | (n : ℝ) * (I + 1) < S n ω}) atTop (𝓝 0) := by
    have h1 := hmeasure 1 one_pos
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    refine measure_mono fun ω hω => ?_
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have h2 : I + 1 < S n ω / n := by rw [lt_div_iff₀ hn']; linarith
    rw [edist_dist, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.dist_eq]
    exact le_trans (by linarith) (le_abs_self _)
  -- the bound for each `k`
  have hbound : ∀ k, μ₁ (A k) ≤ ENNReal.ofReal (exp (((M k + 1 : ℕ) : ℝ) * (I + 1)) * α k) +
      μ₁ {ω | ((M k + 1 : ℕ) : ℝ) * (I + 1) < S (M k + 1) ω} := by
    intro k
    set ℓ : Ω → ℝ≥0∞ :=
      fun ω => ∏ i : Set.Iic (M k), ENNReal.ofReal (lrFactor ψ θ₀ θ (X i ω)) with hℓ
    have hℓS : ∀ ω, ℓ ω = ENNReal.ofReal (exp (S (M k + 1) ω)) := by
      intro ω
      simp only [hℓ, hS, lrFactor, hY]
      rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => (exp_pos _).le, ← Real.exp_sum]
      congr 2
      refine (Finset.sum_subtype (range (M k + 1)) (fun i => ?_)
        fun i => (θ - θ₀) * X i ω - (ψ θ - ψ θ₀)).symm
      simp
    have hXF : ∀ i ≤ M k, Measurable[dataFiltration X h₀.meas (M k)] (X i) := fun i hi =>
      ((Filtration.stronglyAdapted_natural
        fun i => (h₀.meas i).stronglyMeasurable) i).measurable.mono
          ((dataFiltration X h₀.meas).mono hi) le_rfl
    have hSF : Measurable[dataFiltration X h₀.meas (M k)] (S (M k + 1)) :=
      Finset.measurable_sum _ fun i hi =>
        ((hXF i (Nat.lt_succ_iff.1 (mem_range.1 hi))).const_mul _).sub_const _
    have hℓm : Measurable ℓ := by
      have : ℓ = fun ω => ENNReal.ofReal (exp (S (M k + 1) ω)) := funext hℓS
      rw [this]
      exact (hSm _).exp.ennreal_ofReal
    set c : ℝ≥0∞ := ENNReal.ofReal (exp (((M k + 1 : ℕ) : ℝ) * (I + 1))) with hc
    have hset : {ω | c < ℓ ω} = {ω | ((M k + 1 : ℕ) : ℝ) * (I + 1) < S (M k + 1) ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq, hℓS, hc]
      rw [ENNReal.ofReal_lt_ofReal_iff (exp_pos _), Real.exp_lt_exp]
    have hB : MeasurableSet[dataFiltration X h₀.meas (M k)] {ω | c < ℓ ω} := by
      rw [hset]
      exact measurableSet_lt measurable_const hSF
    calc μ₁ (A k) = μ₀.withDensity ℓ (A k) := h₀.measure_eq_withDensity h₁ hf₀ hnn (hA k)
      _ ≤ c * μ₀ (A k) + μ₀.withDensity ℓ {ω | c < ℓ ω} :=
          withDensity_le_mul_add μ₀ hℓm ((dataFiltration X h₀.meas).le _ _ (hA k)) c
      _ = c * μ₀ (A k) + μ₁ {ω | c < ℓ ω} := by
          rw [h₀.measure_eq_withDensity h₁ hf₀ hnn hB]
      _ ≤ _ := by
          rw [hset, ENNReal.ofReal_mul (exp_pos _).le]
          gcongr
          exact hsize k
  -- both terms tend to zero
  have hL : Tendsto (fun k => Real.log (1 / α k)) atTop atTop := by
    have h1 : Tendsto (fun k => 1 / α k) atTop atTop := by
      simp_rw [one_div]
      exact tendsto_inv_nhdsGT_zero.comp
        (tendsto_nhdsWithin_iff.2 ⟨hα, Eventually.of_forall hα0⟩)
    exact Real.tendsto_log_atTop.comp h1
  have hexp : Tendsto (fun k => exp (((M k + 1 : ℕ) : ℝ) * (I + 1)) * α k) atTop (𝓝 0) := by
    have hrate : Tendsto (fun k => ((M k + 1 : ℕ) : ℝ) / Real.log (1 / α k) * (I + 1) - 1) atTop
        (𝓝 (-1)) := by
      have h1 : Tendsto (fun k => (M k : ℝ) / Real.log (1 / α k) + (Real.log (1 / α k))⁻¹) atTop
          (𝓝 (0 + 0)) := hMα.add hL.inv_tendsto_atTop
      have h2 := (h1.mul_const (I + 1)).sub_const 1
      simp only [add_zero, zero_mul, zero_sub] at h2
      refine h2.congr fun k => ?_
      push_cast
      ring
    have h3 : Tendsto (fun k => Real.log (1 / α k) *
        (((M k + 1 : ℕ) : ℝ) / Real.log (1 / α k) * (I + 1) - 1)) atTop atBot :=
      hL.atTop_mul_neg (by norm_num) hrate
    refine (Real.tendsto_exp_atBot.comp h3).congr' ?_
    filter_upwards [hL.eventually_gt_atTop 0] with k hk
    have h4 : Real.log (1 / α k) * (((M k + 1 : ℕ) : ℝ) / Real.log (1 / α k) * (I + 1) - 1) =
        ((M k + 1 : ℕ) : ℝ) * (I + 1) + Real.log (α k) := by
      have h5 : Real.log (α k) = -Real.log (1 / α k) := by rw [one_div, Real.log_inv, neg_neg]
      rw [h5]
      field_simp
      ring
    rw [Function.comp_apply, h4, Real.exp_add, Real.exp_log (hα0 k)]
  have hlim := (ENNReal.tendsto_ofReal hexp).add
    (htail.comp ((tendsto_add_atTop_nat 1).comp hM))
  rw [ENNReal.ofReal_zero, add_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => bot_le) hbound

/-- **Proposition 3 for decision rules.** `(T k, δ k)` is a decision rule with `T k ≤ M k` almost
surely under `θ`, rejection measurable with respect to the past at `T k`, and size at most
`α k`. If `α k → 0`, `M k → ∞` and `M k / log(1/α k) → 0`, its power at `θ` tends to zero. -/
theorem tendsto_power_zero_of_rules {μ₀ μ₁ : Measure Ω} [IsProbabilityMeasure μ₁]
    {X : ℕ → Ω → ℝ} {ν : Measure ℝ} {f₀ ψ : ℝ → ℝ} {θ₀ θ : ℝ} (h₀ : IsIIDExpFam μ₀ X ν f₀ ψ θ₀)
    (h₁ : IsIIDExpFam μ₁ X ν f₀ ψ θ) (hf₀ : Measurable f₀) (hnn : ∀ x, 0 ≤ f₀ x)
    (hint : Integrable (X 0) μ₁) {α : ℕ → ℝ} {M : ℕ → ℕ} (hα0 : ∀ k, 0 < α k)
    (hα : Tendsto α atTop (𝓝 0)) (hM : Tendsto M atTop atTop)
    (hMα : Tendsto (fun k => (M k : ℝ) / Real.log (1 / α k)) atTop (𝓝 0))
    (T : ℕ → Ω → WithTop ℕ) (δ : ℕ → Ω → Bool)
    (hT : ∀ k, IsStoppingTime (dataFiltration X h₀.meas) (T k))
    (hδ : ∀ k, MeasurableSet[(hT k).measurableSpace] {ω | δ k ω = true})
    (hTM : ∀ k, ∀ᵐ ω ∂μ₁, T k ω ≤ M k)
    (hsize : ∀ k, μ₀ {ω | δ k ω = true} ≤ ENNReal.ofReal (α k)) :
    Tendsto (fun k => μ₁ {ω | δ k ω = true}) atTop (𝓝 0) := by
  have h := tendsto_power_zero h₀ h₁ hf₀ hnn hint hα0 hα hM hMα
    (fun k => {ω | δ k ω = true} ∩ {ω | T k ω ≤ M k})
    (fun k => (((hT k).measurableSet _).1 (hδ k)).2 (M k))
    (fun k => (measure_mono Set.inter_subset_left).trans (hsize k))
  refine h.congr fun k => measure_congr ?_
  filter_upwards [hTM k] with ω hω
  exact ⟨And.left, fun h => ⟨h, hω⟩⟩

end JohariKoomenPekelisWalsh
end ExperimentLib
