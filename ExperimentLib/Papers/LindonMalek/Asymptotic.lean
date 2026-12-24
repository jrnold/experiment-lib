/-
Theorem 2.3 of Lindon & Malek (arXiv:2011.03567v2): under independent `Multinomial(1, θ)` data,
`(1/n) log O_n(θ₀) → D_KL(θ ‖ θ₀)` almost surely.

The paper's proof (Appendix A.8) expands `log O_n` with Stirling's formula. This proof avoids
Stirling: unrolling eq. (4), `log O_n = ∑_{k<n} log(p_k(x_{k+1}) / θ₀(x_{k+1}))` with `p_k` the
posterior predictive (`bfProc_eq_predLR`). Split each term as
`log(p_k(x_{k+1}) / θ(x_{k+1})) + log(θ(x_{k+1}) / θ₀(x_{k+1}))`. The second terms are
independent and identically distributed with mean `D_KL(θ ‖ θ₀)`, so their average converges by
the strong law. The first terms tend to `0` because `p_k → θ` (strong law for the counts), so
their Cesàro average tends to `0`.

* `IsIIDCat.tendsto_avg`: the strong law for `g(X_k)`, `g : ι → ℝ`.
* `IsIIDCat.tendsto_counts`: `Sₙ(j)/n → θⱼ` a.s. for every `j`.
* `tendsto_pred`: the posterior predictive `(αⱼ + Sₙ(j))/(|α| + n)` converges to `θⱼ`.
* `tendsto_log_bfProc_div`: **Theorem 2.3** when `D_KL(θ ‖ θ₀) < ∞`, i.e. `θ₀ⱼ > 0` wherever
  `θⱼ > 0`. The hypothesis `θ ≠ θ₀` is not needed (for `θ = θ₀` the limit is `0`).
* `catKL_pos`: Gibbs' inequality, `D_KL(θ ‖ θ₀) > 0` for `θ ≠ θ₀` in the simplex.
* `ae_exists_le_bfProc`, `measure_exists_le_bfProc_eq_one`: the remark after Theorem 2.3, the test
  has asymptotic power one: for `θ ≠ θ₀` the odds reach every threshold `1/u` almost surely.
  `ae_tendsto_bfProc_atTop`, `ae_tendsto_seqP_zero`: the odds diverge and the p-value of eq. (7)
  tends to zero almost surely.
-/
module

public import ExperimentLib.Papers.LindonMalek.Test
public import Mathlib.Probability.StrongLaw
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.InformationTheory.KullbackLeibler.KLFun

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter Real Topology

namespace ExperimentLib
namespace LindonMalek

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ι : Type*} [Fintype ι]

/-- The Kullback–Leibler divergence `∑ⱼ θⱼ log(θⱼ/θ₀ⱼ)` of `Multinomial(1, θ)` from
`Multinomial(1, θ₀)` (terms with `θⱼ = 0` are `0`). -/
noncomputable def catKL (θ θ₀ : ι → ℝ) : ℝ :=
  ∑ j, θ j * log (θ j / θ₀ j)

lemma pred_pos [Nonempty ι] {α : ι → ℝ} (hα : ∀ i, 0 < α i) (s : ι → ℕ) (j : ι) :
    0 < pred α s j := by
  unfold pred
  have hA : 0 < ∑ i, α i := Finset.sum_pos (fun i _ => hα i) Finset.univ_nonempty
  have hS : 0 ≤ ∑ i, (s i : ℝ) := sum_nonneg fun i _ => Nat.cast_nonneg _
  have := hα j
  positivity

/-- The posterior predictive converges to `θ` when the empirical frequencies do. -/
lemma tendsto_pred {α : ι → ℝ} {S : ℕ → ι → ℕ} {θ : ι → ℝ}
    (hS : ∀ j, Tendsto (fun n : ℕ => (S n j : ℝ) / n) atTop (𝓝 (θ j)))
    (hsum : ∀ n, ∑ j, S n j = n) (j : ι) :
    Tendsto (fun n => pred α (S n) j) atTop (𝓝 (θ j)) := by
  have h1 : Tendsto (fun n : ℕ => (α j / n + (S n j : ℝ) / n) / ((∑ i, α i) / n + 1)) atTop
      (𝓝 ((0 + θ j) / (0 + 1))) :=
    ((tendsto_const_div_atTop_nhds_zero_nat _).add (hS j)).div
      ((tendsto_const_div_atTop_nhds_zero_nat _).add tendsto_const_nhds) (by norm_num)
  rw [zero_add, zero_add, div_one] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hsn : ∑ i, (S n i : ℝ) = n := by exact_mod_cast hsum n
  rw [pred, hsn]
  field_simp

/-! ### Gibbs' inequality -/

omit [Fintype ι] in
/-- `t log(t/t₀) = t₀ klFun(t/t₀) − t₀ + t` (with `klFun x = x log x + 1 − x`) when `t > 0`
implies `t₀ > 0`. -/
lemma kl_term_eq {t t₀ : ℝ} (hac : 0 < t → 0 < t₀) (ht : 0 ≤ t) (ht₀ : 0 ≤ t₀) :
    t * log (t / t₀) = t₀ * InformationTheory.klFun (t / t₀) - t₀ + t := by
  rcases ht₀.lt_or_eq with hpos | hzero
  · have hx : t₀ * (t / t₀) = t := by field_simp
    rw [InformationTheory.klFun_apply]
    linear_combination (1 - log (t / t₀)) * hx
  · have ht0 : t = 0 := by
      by_contra hne
      have := hac (lt_of_le_of_ne ht (Ne.symm hne))
      rw [← hzero] at this
      exact lt_irrefl 0 this
    rw [ht0, ← hzero]
    simp

lemma catKL_eq_sum_klFun {θ θ₀ : ι → ℝ} (hθ : ∀ j, 0 ≤ θ j) (hθ1 : ∑ j, θ j = 1)
    (hθ₀ : ∀ j, 0 ≤ θ₀ j) (hθ₀1 : ∑ j, θ₀ j = 1) (hac : ∀ j, 0 < θ j → 0 < θ₀ j) :
    catKL θ θ₀ = ∑ j, θ₀ j * InformationTheory.klFun (θ j / θ₀ j) := by
  rw [catKL, sum_congr rfl fun j _ => kl_term_eq (hac j) (hθ j) (hθ₀ j), sum_add_distrib,
    sum_sub_distrib, hθ1, hθ₀1]
  ring

/-- **Gibbs' inequality.** `D_KL(θ ‖ θ₀) > 0` for `θ ≠ θ₀` in the simplex with `θ ≪ θ₀`. -/
lemma catKL_pos {θ θ₀ : ι → ℝ} (hθ : ∀ j, 0 ≤ θ j) (hθ1 : ∑ j, θ j = 1)
    (hθ₀ : ∀ j, 0 ≤ θ₀ j) (hθ₀1 : ∑ j, θ₀ j = 1) (hac : ∀ j, 0 < θ j → 0 < θ₀ j)
    (hne : θ ≠ θ₀) : 0 < catKL θ θ₀ := by
  rw [catKL_eq_sum_klFun hθ hθ1 hθ₀ hθ₀1 hac]
  have hnn : ∀ j ∈ (univ : Finset ι), 0 ≤ θ₀ j * InformationTheory.klFun (θ j / θ₀ j) :=
    fun j _ => mul_nonneg (hθ₀ j)
      (InformationTheory.klFun_nonneg (div_nonneg (hθ j) (hθ₀ j)))
  refine lt_of_le_of_ne (sum_nonneg hnn) fun h0 => hne ?_
  have hz := (sum_eq_zero_iff_of_nonneg hnn).1 h0.symm
  funext j
  rcases (hθ₀ j).lt_or_eq with hpos | hzero
  · rcases mul_eq_zero.1 (hz j (mem_univ j)) with h1 | h1
    · exact absurd h1 hpos.ne'
    · exact (div_eq_one_iff_eq hpos.ne').1
        ((InformationTheory.klFun_eq_zero_iff (div_nonneg (hθ j) (hθ₀ j))).1 h1)
  · rw [← hzero]
    by_contra hne'
    have := hac j (lt_of_le_of_ne (hθ j) (Ne.symm hne'))
    rw [← hzero] at this
    exact lt_irrefl 0 this

variable [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- The observations are identically distributed. -/
lemma IsIIDCat.identDistrib [IsFiniteMeasure μ] {X : ℕ → Ω → ι} {θ : ι → ℝ}
    (h : IsIIDCat μ X θ) (n m : ℕ) : IdentDistrib (X n) (X m) μ μ where
  aemeasurable_fst := (h.meas n).aemeasurable
  aemeasurable_snd := (h.meas m).aemeasurable
  map_eq := by
    refine Measure.ext_iff_singleton.2 fun j => ?_
    rw [Measure.map_apply (h.meas n) (measurableSet_singleton j),
      Measure.map_apply (h.meas m) (measurableSet_singleton j)]
    have h1 := h.law n j
    rw [← h.law m j, measureReal_def, measureReal_def] at h1
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 h1

/-- **The strong law for a function of the observations.** `(1/n) ∑_{k<n} g(X_{k+1}) → ∑ⱼ g(j) θⱼ`
almost surely. -/
lemma IsIIDCat.tendsto_avg [IsProbabilityMeasure μ] {X : ℕ → Ω → ι} {θ : ι → ℝ}
    (h : IsIIDCat μ X θ) (g : ι → ℝ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (∑ k ∈ range n, g (X (k + 1) ω)) / n) atTop
      (𝓝 (∑ j, g j * θ j)) := by
  classical
  have hg : Measurable g := measurable_of_countable g
  have hind : ∀ j, (fun ω => if X 1 ω = j then (1 : ℝ) else 0) =
      ({ω | X 1 ω = j} : Set Ω).indicator 1 := fun j => by
    funext ω; simp [Set.indicator_apply]
  have hind_int : ∀ j, Integrable (fun ω => if X 1 ω = j then (1 : ℝ) else 0) μ := fun j => by
    rw [hind j]
    exact (integrable_const (1 : ℝ)).indicator (h.meas 1 (measurableSet_singleton j))
  have hrepr : (fun ω => g (X 1 ω)) =
      fun ω => ∑ j, g j * (if X 1 ω = j then (1 : ℝ) else 0) := by
    funext ω; simp [mul_ite]
  have hint : Integrable (fun ω => g (X 1 ω)) μ := by
    rw [hrepr]
    exact integrable_finsetSum _ fun j _ => (hind_int j).const_mul (g j)
  have hmean : ∫ ω, g (X 1 ω) ∂μ = ∑ j, g j * θ j := by
    rw [hrepr, integral_finsetSum _ fun j _ => (hind_int j).const_mul (g j)]
    refine sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, ← h.law 1 j, hind j, integral_indicator_one
      (show MeasurableSet {ω | X 1 ω = j} from h.meas 1 (measurableSet_singleton j))]
  have hslln := strong_law_ae_real (μ := μ) (fun i ω => g (X (i + 1) ω)) hint
    (fun i j hij => (h.indep.indepFun fun h' => hij (Nat.succ_injective h')).comp hg hg)
    (fun i => (h.identDistrib (i + 1) 1).comp hg)
  filter_upwards [hslln] with ω hω
  simpa [hmean] using hω

/-- **The empirical frequencies converge**: `Sₙ(j)/n → θⱼ` for every `j`, almost surely. -/
lemma IsIIDCat.tendsto_counts [IsProbabilityMeasure μ] [DecidableEq ι] {X : ℕ → Ω → ι}
    {θ : ι → ℝ} (h : IsIIDCat μ X θ) :
    ∀ᵐ ω ∂μ, ∀ j, Tendsto (fun n : ℕ => (counts X n ω j : ℝ) / n) atTop (𝓝 (θ j)) := by
  rw [ae_all_iff]
  intro j
  filter_upwards [h.tendsto_avg (fun x => if x = j then (1 : ℝ) else 0)] with ω hω
  have hθ : ∑ i, (if i = j then (1 : ℝ) else 0) * θ i = θ j := by simp
  rw [hθ] at hω
  refine hω.congr fun n => ?_
  rw [counts_eq_sum]

/-- **Theorem 2.3.** For independent `Multinomial(1, θ)` observations and a Dirichlet prior with
`α > 0`, `(1/n) log O_n(θ₀) → D_KL(θ ‖ θ₀)` almost surely, whenever the divergence is finite
(`θ₀ⱼ > 0` wherever `θⱼ > 0`). The paper's hypothesis `θ ≠ θ₀` is not needed. -/
theorem tendsto_log_bfProc_div [IsProbabilityMeasure μ] [DecidableEq ι] [Nonempty ι] {X : ℕ → Ω → ι}
    {θ θ₀ α : ι → ℝ} (h : IsIIDCat μ X θ) (hα : ∀ i, 0 < α i)
    (hθ₀ : ∀ j, 0 < θ j → 0 < θ₀ j) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => log (bfProc α θ₀ X n ω) / n) atTop (𝓝 (catKL θ θ₀)) := by
  have hnz : ∀ᵐ ω ∂μ, ∀ k, θ (X k ω) ≠ 0 := by
    rw [ae_iff]
    simpa using h.null_zero
  filter_upwards [hnz, h.tendsto_counts, h.tendsto_avg (fun x => log (θ x / θ₀ x))]
    with ω hnz hcnt havg
  -- the positive categories
  set P := univ.filter fun j => 0 < θ j with hP
  have hpos : ∀ k, 0 < θ (X k ω) := fun k => lt_of_le_of_ne (h.nonneg _) (hnz k).symm
  have hmemP : ∀ k, X k ω ∈ P := fun k => by simp [hP, hpos k]
  -- the first terms
  set a : ℕ → ℝ := fun k =>
    log (pred α (counts X k ω) (X (k + 1) ω) / θ (X (k + 1) ω)) with ha
  set b : ℕ → ℝ := fun k => ∑ j ∈ P, |log (pred α (counts X k ω) j / θ j)| with hb
  have hb0 : Tendsto b atTop (𝓝 0) := by
    have : Tendsto b atTop (𝓝 (∑ j ∈ P, |log (θ j / θ j)|)) := by
      refine tendsto_finsetSum _ fun j hj => ?_
      have hθj : 0 < θ j := by simpa [hP] using hj
      have hp := tendsto_pred (α := α) hcnt (sum_counts X · ω) j
      have hq : Tendsto (fun k => pred α (counts X k ω) j / θ j) atTop (𝓝 (θ j / θ j)) :=
        hp.div_const _
      have hlog := ((continuousAt_log (div_ne_zero hθj.ne' hθj.ne')).tendsto.comp hq)
      exact (continuous_abs.tendsto _).comp hlog
    simpa [div_self (ne_of_gt _)] using this
  have ha0 : Tendsto a atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k => ?_) hb0
    rw [Real.norm_eq_abs, ha]
    exact single_le_sum (f := fun j => |log (pred α (counts X k ω) j / θ j)|)
      (fun j _ => abs_nonneg _) (hmemP (k + 1))
  have hces : Tendsto (fun n : ℕ => (∑ k ∈ range n, a k) / n) atTop (𝓝 0) := by
    simpa [div_eq_inv_mul] using ha0.cesaro
  have hsum := hces.add havg
  rw [zero_add] at hsum
  have hkl : ∑ j, log (θ j / θ₀ j) * θ j = catKL θ θ₀ := by
    simp only [catKL, mul_comm]
  rw [hkl] at hsum
  refine hsum.congr fun n => ?_
  -- `log O_n = ∑_{k<n} a_k + ∑_{k<n} log(θ(X_{k+1})/θ₀(X_{k+1}))`
  have hfac : ∀ k ∈ range n, pred α (counts X k ω) (X (k + 1) ω) / θ₀ (X (k + 1) ω) ≠ 0 :=
    fun k _ => (div_pos (pred_pos hα _ _) (hθ₀ _ (hpos (k + 1)))).ne'
  have hsplit : ∀ k ∈ range n,
      log (pred α (counts X k ω) (X (k + 1) ω) / θ₀ (X (k + 1) ω)) =
        a k + log (θ (X (k + 1) ω) / θ₀ (X (k + 1) ω)) := fun k _ => by
    have h1 := (pred_pos hα (counts X k ω) (X (k + 1) ω)).ne'
    have h2 := (hpos (k + 1)).ne'
    have h3 := (hθ₀ _ (hpos (k + 1))).ne'
    rw [ha]
    simp only
    rw [log_div h1 h3, log_div h1 h2, log_div h2 h3]
    ring
  rw [bfProc_eq_predLR hα, predLR, log_prod hfac, sum_congr rfl hsplit, sum_add_distrib,
    add_div]

/-! ### Power one -/

/-- **Asymptotic power one** (the remark after Theorem 2.3). If `θ ≠ θ₀` (with `θ ≪ θ₀`), then
almost surely `O_n(θ₀) ≥ 1/u` for some `n`: the test rejects at every level `u > 0`. -/
theorem ae_exists_le_bfProc [IsProbabilityMeasure μ] [DecidableEq ι] [Nonempty ι]
    {X : ℕ → Ω → ι} {θ θ₀ α : ι → ℝ} (h : IsIIDCat μ X θ) (hα : ∀ i, 0 < α i)
    (hθ₀ : ∀ j, 0 ≤ θ₀ j) (hθ₀1 : ∑ j, θ₀ j = 1) (hac : ∀ j, 0 < θ j → 0 < θ₀ j)
    (hne : θ ≠ θ₀) {u : ℝ} (hu : 0 < u) :
    ∀ᵐ ω ∂μ, ∃ n, 1 / u ≤ bfProc α θ₀ X n ω := by
  have hc := catKL_pos h.nonneg h.sum_eq_one hθ₀ hθ₀1 hac hne
  have hnz : ∀ᵐ ω ∂μ, ∀ k, θ (X k ω) ≠ 0 := by
    rw [ae_iff]
    simpa using h.null_zero
  filter_upwards [tendsto_log_bfProc_div h hα hac, hnz] with ω hlim hnz
  have hpos : ∀ n, 0 < bfProc α θ₀ X n ω := bfProc_pos_of hα hθ₀
    fun k => (hac _ (lt_of_le_of_ne (h.nonneg _) (hnz k).symm)).ne'
  have h1 : ∀ᶠ n : ℕ in atTop, catKL θ θ₀ / 2 < log (bfProc α θ₀ X n ω) / n :=
    hlim.eventually (lt_mem_nhds (half_lt_self hc))
  have h2 : ∀ᶠ n : ℕ in atTop, log (1 / u) ≤ catKL θ θ₀ / 2 * n :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos hc)).eventually_ge_atTop _
  obtain ⟨n, hn1, hn2, hn3⟩ := (h1.and (h2.and (eventually_gt_atTop 0))).exists
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn3
  refine ⟨n, ?_⟩
  rw [← log_le_log_iff (by positivity) (hpos n)]
  rw [lt_div_iff₀ hn'] at hn1
  exact (hn2.trans_lt hn1).le

/-- **Remark after Theorem 2.3.** If `θ ≠ θ₀` (with `θ ≪ θ₀`), the Bayes factor diverges to
infinity almost surely. -/
theorem ae_tendsto_bfProc_atTop [IsProbabilityMeasure μ] [DecidableEq ι] [Nonempty ι]
    {X : ℕ → Ω → ι} {θ θ₀ α : ι → ℝ} (h : IsIIDCat μ X θ) (hα : ∀ i, 0 < α i)
    (hθ₀ : ∀ j, 0 ≤ θ₀ j) (hθ₀1 : ∑ j, θ₀ j = 1) (hac : ∀ j, 0 < θ j → 0 < θ₀ j)
    (hne : θ ≠ θ₀) : ∀ᵐ ω ∂μ, Tendsto (fun n => bfProc α θ₀ X n ω) atTop atTop := by
  have hc := catKL_pos h.nonneg h.sum_eq_one hθ₀ hθ₀1 hac hne
  have hnz : ∀ᵐ ω ∂μ, ∀ k, θ (X k ω) ≠ 0 := by
    rw [ae_iff]
    simpa using h.null_zero
  filter_upwards [tendsto_log_bfProc_div h hα hac, hnz] with ω hlim hnz
  have hpos : ∀ n, 0 < bfProc α θ₀ X n ω := bfProc_pos_of hα hθ₀
    fun k => (hac _ (lt_of_le_of_ne (h.nonneg _) (hnz k).symm)).ne'
  have hlog : Tendsto (fun n : ℕ => log (bfProc α θ₀ X n ω)) atTop atTop := by
    refine (hlim.pos_mul_atTop hc tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_mul_cancel₀ _ (Nat.cast_pos.2 hn).ne'
  exact (tendsto_exp_atTop.comp hlog).congr fun n => exp_log (hpos n)

/-- **Remark after Theorem 2.3.** If `θ ≠ θ₀` (with `θ ≪ θ₀`), the sequential p-value of eq. (7)
tends to zero almost surely. -/
theorem ae_tendsto_seqP_zero [IsProbabilityMeasure μ] [DecidableEq ι] [Nonempty ι]
    {X : ℕ → Ω → ι} {θ θ₀ α : ι → ℝ} (h : IsIIDCat μ X θ) (hα : ∀ i, 0 < α i)
    (hθ₀ : ∀ j, 0 ≤ θ₀ j) (hθ₀1 : ∑ j, θ₀ j = 1) (hac : ∀ j, 0 < θ j → 0 < θ₀ j)
    (hne : θ ≠ θ₀) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => seqP (bfProc α θ₀ X) n ω) atTop (𝓝 0) := by
  filter_upwards [ae_tendsto_bfProc_atTop h hα hθ₀ hθ₀1 hac hne] with ω hω
  have hnn : ∀ n, 0 ≤ seqP (bfProc α θ₀ X) n ω := fun n => by
    induction n with
    | zero => exact zero_le_one
    | succ n ih => exact le_min ih (one_div_nonneg.2 (bfProc_nonneg hα hθ₀ X (n + 1) ω))
  have hinv : Tendsto (fun n => 1 / bfProc α θ₀ X n ω) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hω
  refine (tendsto_add_atTop_iff_nat 1).1 ?_
  exact squeeze_zero (fun n => hnn (n + 1)) (fun n => min_le_right _ _)
    ((tendsto_add_atTop_iff_nat 1).2 hinv)

/-- Asymptotic power one as a probability: `P_θ(∃ n, O_n(θ₀) ≥ 1/u) = 1` for `θ ≠ θ₀`. -/
theorem measure_exists_le_bfProc_eq_one [IsProbabilityMeasure μ] [DecidableEq ι] [Nonempty ι]
    {X : ℕ → Ω → ι} {θ θ₀ α : ι → ℝ} (h : IsIIDCat μ X θ) (hα : ∀ i, 0 < α i)
    (hθ₀ : ∀ j, 0 ≤ θ₀ j) (hθ₀1 : ∑ j, θ₀ j = 1) (hac : ∀ j, 0 < θ j → 0 < θ₀ j)
    (hne : θ ≠ θ₀) {u : ℝ} (hu : 0 < u) :
    μ {ω | ∃ n, 1 / u ≤ bfProc α θ₀ X n ω} = 1 := by
  have hpow := ae_exists_le_bfProc h hα hθ₀ hθ₀1 hac hne hu
  rw [measure_congr (eventuallyEqSet_univ.2 hpow), measure_univ]

end LindonMalek
end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.LindonMalek

@[deprecated (since := "2026-12-13")] alias thm_2_3 := tendsto_log_bfProc_div
@[deprecated (since := "2026-12-13")] alias thm_2_3_power_one := ae_exists_le_bfProc
@[deprecated (since := "2026-12-13")]
alias thm_2_3_power_one_measure := measure_exists_le_bfProc_eq_one

end ExperimentLib.LindonMalek
