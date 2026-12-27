/-
The quantile central limit theorem, eq. (7) of Deng, Knoblich & Lu (arXiv:1803.06336v4),
Section 4.1, for iid and for clustered observations.

`quantile_clt_clustered`: clusters `i = 0, 1, …` have sizes `Nᵢ` and observations `Yᵢⱼ`, `j < Nᵢ`.
Let `Sᵢ(s) = #{j < Nᵢ : Yᵢⱼ ≤ s}` and `F(s) = E S₀(s)/E N₀`, the population fraction of
observations at or below `s`. If `F(q) = p` and `F` has derivative `f > 0` at `q`, the sample
quantile `x₍⌊Mp⌋₎` of the `M` pooled observations of `K` clusters satisfies
`√K (x₍⌊Mp⌋₎ − q) ⇒ N(0, τ²/f²)`, with `τ²/K` the variance of eq. (6) for the indicators
`1{Yᵢⱼ ≤ q}`. `quantile_clt_iid` is the case `Nᵢ = 1`, where `τ² = p(1 − p)`.

The proof is the count duality: `√K (x₍⌊Mp⌋₎ − q) ≤ t` iff
`0 < ∑ᵢ (Sᵢ(q + t/√K) − p Nᵢ) + 1`. Replacing `Sᵢ(q + t/√K)` by `Sᵢ(q)` changes the sum, divided by
`√K`, by a term with mean tending to `E N₀ f t` and variance tending to `0`; the central limit
theorem applies to the rest. Convergence in distribution is stated through distribution functions.
-/
module

public import ExperimentLib.Papers.DengKnoblichLu.Coverage

@[expose] public section

open scoped Topology ENNReal
open MeasureTheory ProbabilityTheory Finset Filter

namespace ExperimentLib
namespace DengKnoblichLu

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma clusterCount_le (N : ℕ → ℕ) (Y : ℕ → ℕ → ℝ) (s : ℝ) (i : ℕ) :
    clusterCount N Y s i ≤ N i := by
  unfold clusterCount countLE
  exact (card_filter_le _ _).trans (by simp)

lemma clusterCount_mono (N : ℕ → ℕ) (Y : ℕ → ℕ → ℝ) {a b : ℝ} (h : a ≤ b) (i : ℕ) :
    clusterCount N Y a i ≤ clusterCount N Y b i :=
  countLE_mono _ h

/-- Truncation: if `|Dₙ| ≤ N` with `N ∈ L²` and `E|Dₙ| → 0`, then `E Dₙ² → 0`. -/
lemma tendsto_integral_sq_of_dominated {D : ℕ → Ω → ℝ} {N : Ω → ℝ} (hDm : ∀ n, Measurable (D n))
    (hNm : Measurable N) (hN : MemLp N 2 P) (hDN : ∀ n ω, |D n ω| ≤ N ω)
    (h1 : Tendsto (fun n => ∫ ω, |D n ω| ∂P) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, D n ω ^ 2 ∂P) atTop (𝓝 0) := by
  have hN2 : Integrable (fun ω => N ω ^ 2) P := hN.integrable_sq
  have hN0 : ∀ ω, 0 ≤ N ω := fun ω => (abs_nonneg _).trans (hDN 0 ω)
  have hD1 : ∀ n, Integrable (fun ω => |D n ω|) P := fun n =>
    (hN.integrable one_le_two).mono' (continuous_abs.measurable.comp (hDm n)).aestronglyMeasurable
      (ae_of_all _ fun ω => by simpa using hDN n ω)
  have hD2 : ∀ n, Integrable (fun ω => D n ω ^ 2) P := fun n =>
    hN2.mono' ((hDm n).pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hDN n ω) 2)
  set T : ℕ → Ω → ℝ := fun c => {ω | (c : ℝ) < N ω}.indicator fun ω => N ω ^ 2 with hT
  have hTm : ∀ c, MeasurableSet {ω | (c : ℝ) < N ω} := fun c =>
    measurableSet_lt measurable_const hNm
  have hTi : ∀ c, Integrable (T c) P := fun c => hN2.indicator (hTm c)
  have htail : Tendsto (fun c => ∫ ω, T c ω ∂P) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := P) (F := T) (f := fun _ => 0)
      (fun ω => N ω ^ 2) (fun c => (hTi c).aestronglyMeasurable) hN2
      (fun c => ae_of_all _ fun ω => by
        simp only [hT, Set.indicator_apply]
        split_ifs
        · simp
        · simpa using sq_nonneg (N ω))
      (ae_of_all _ fun ω => by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop ⌈N ω⌉₊] with c hc
        have : ¬ (c : ℝ) < N ω := not_lt.mpr (Nat.ceil_le.mp hc)
        simp [hT, this])
    simpa using this
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨c, hc⟩ := (htail.eventually_lt_const (half_pos hε)).exists
  have h2 : Tendsto (fun n => (c : ℝ) * ∫ ω, |D n ω| ∂P) atTop (𝓝 0) := by
    simpa using h1.const_mul (c : ℝ)
  obtain ⟨n0, hn0⟩ := eventually_atTop.mp (h2.eventually_lt_const (half_pos hε))
  refine ⟨n0, fun n hn => ?_⟩
  have hle : ∫ ω, D n ω ^ 2 ∂P ≤ c * ∫ ω, |D n ω| ∂P + ∫ ω, T c ω ∂P := by
    rw [← integral_const_mul, ← integral_add ((hD1 n).const_mul _) (hTi c)]
    refine integral_mono (hD2 n) (((hD1 n).const_mul _).add (hTi c)) fun ω => ?_
    have hab := abs_nonneg (D n ω)
    have hd := hDN n ω
    simp only [hT, Set.indicator_apply, Set.mem_ofPred_eq]
    rw [← sq_abs (D n ω)]
    split_ifs with h
    · have := mul_nonneg (Nat.cast_nonneg (α := ℝ) c) hab
      nlinarith
    · rw [not_lt] at h
      nlinarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun ω => sq_nonneg _)]
  linarith [hn0 n hn]

/-- If `Rₙ` has mean tending to `c` and variance tending to `0`, then `Rₙ → c` in probability. -/
lemma tendstoInMeasure_of_mean_variance {R : ℕ → Ω → ℝ} {c : ℝ} (hR : ∀ n, MemLp (R n) 2 P)
    (hm : Tendsto (fun n => ∫ ω, R n ω ∂P) atTop (𝓝 c))
    (hv : Tendsto (fun n => Var[R n; P]) atTop (𝓝 0)) :
    TendstoInMeasure P R atTop fun _ => c := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hb : Tendsto (fun n => ENNReal.ofReal (Var[R n; P] / (ε / 2) ^ 2)) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (hv.div_const ((ε / 2) ^ 2))
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (Eventually.of_forall fun _ => zero_le) ?_
  have hclose := (Metric.tendsto_nhds.mp hm) (ε / 2) (half_pos hε)
  filter_upwards [hclose] with n hn
  refine (measure_mono fun ω hω => ?_).trans (meas_ge_le_variance_div_sq (hR n) (half_pos hε))
  simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, Real.dist_eq] at hω hn ⊢
  have := abs_sub_le (R n ω) (∫ ω, R n ω ∂P) c
  linarith

/-- If `Wₙ ⇒ a g + b` with `g ~ N(0, 1)` and `a ≠ 0`, then `P(0 < Wₙ) → P(0 < a g + b)`. -/
lemma tendsto_measure_pos {W : ℕ → Ω → ℝ} {a b : ℝ} (ha : a ≠ 0)
    (hW : TendstoInDistribution W atTop (fun g : ℝ => a * g + b) (fun _ => P)
      (gaussianReal 0 1)) :
    Tendsto (fun n => P {ω | 0 < W n ω}) atTop (𝓝 (gaussianReal 0 1 {g | 0 < a * g + b})) := by
  have hmeas : Measurable fun g : ℝ => a * g + b := by fun_prop
  have hnull : ((gaussianReal 0 1).map fun g : ℝ => a * g + b) (frontier (Set.Ioi 0)) = 0 := by
    rw [frontier_Ioi, Measure.map_apply hmeas (measurableSet_singleton 0)]
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    refine measure_mono_null (t := {-b / a}) (fun g hg => ?_) (measure_singleton _)
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hg ⊢
    rw [eq_div_iff ha]
    linarith
  have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hW.tendsto hnull
  change Tendsto (fun n => P.map (W n) (Set.Ioi 0)) atTop
    (𝓝 ((gaussianReal 0 1).map (fun g : ℝ => a * g + b) (Set.Ioi 0))) at h
  rw [Measure.map_apply hmeas measurableSet_Ioi] at h
  refine h.congr fun n => ?_
  rw [Measure.map_apply_of_aemeasurable (hW.forall_aemeasurable n) measurableSet_Ioi]
  rfl

/-- The slope of `F` along `q + t/√K`: `√K (F(q + t/√K) − F(q)) → t f`. -/
lemma tendsto_sqrt_mul_sub {F : ℝ → ℝ} {q f : ℝ} (hF : HasDerivAt F f q) (t : ℝ) :
    Tendsto (fun K : ℕ => Real.sqrt K * (F (q + t / Real.sqrt K) - F q)) atTop (𝓝 (t * f)) := by
  have hg : HasDerivAt (fun u : ℝ => F (q + t * u)) (f * t) 0 := by
    have hi : HasDerivAt (fun u : ℝ => q + t * u) t 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul t).const_add q
    exact HasDerivAt.comp (0 : ℝ) (by simpa using hF) hi
  have hs := hg.tendsto_slope_zero_right
  have hu : Tendsto (fun K : ℕ => (Real.sqrt K)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have h := hs.comp hu
  rw [mul_comm f t] at h
  refine h.congr fun K => ?_
  simp [div_eq_mul_inv]

/-- **The quantile CLT for clustered observations** (eq. (7), Section 4.1). `S s i` counts the
observations of cluster `i` at or below `s`; the triples `(Nᵢ, Sᵢ(q), Sᵢ(s))` are iid across
clusters for every `s`, `N₀` is square integrable, `F(s) = E S₀(s)/E N₀` satisfies `F(q) = p` and
`F'(q) = f > 0`, and `τ²/K` is the variance of eq. (6) for the indicators at `q`. Then the
distribution function of `√K (x₍⌊Mp⌋₎ − q)`, for the `M` pooled observations of `K` clusters,
tends to that of `N(0, τ²/f²)` at every `t`. -/
theorem quantile_clt_clustered {N : ℕ → Ω → ℕ} {Y : ℕ → ℕ → Ω → ℝ} (S : ℝ → ℕ → Ω → ℕ)
    (hSdef : ∀ s i ω, S s i ω = clusterCount (fun i => N i ω) (fun i j => Y i j ω) s i)
    {q p τ f : ℝ} (hNm : ∀ i, Measurable (N i)) (hSm : ∀ s i, Measurable (S s i))
    (hN2 : MemLp (fun ω => (N 0 ω : ℝ)) 2 P)
    (hindep : ∀ s, iIndepFun (fun i ω => ((N i ω : ℝ), (S q i ω : ℝ), (S s i ω : ℝ))) P)
    (hident : ∀ s i, IdentDistrib (fun ω => ((N i ω : ℝ), (S q i ω : ℝ), (S s i ω : ℝ)))
      (fun ω => ((N 0 ω : ℝ), (S q 0 ω : ℝ), (S s 0 ω : ℝ))) P P)
    (hN0 : ∫ ω, (N 0 ω : ℝ) ∂P ≠ 0) (hp0 : 0 < p)
    (hFq : (∫ ω, (S q 0 ω : ℝ) ∂P) / ∫ ω, (N 0 ω : ℝ) ∂P = p)
    (hF : HasDerivAt (fun s => (∫ ω, (S s 0 ω : ℝ) ∂P) / ∫ ω, (N 0 ω : ℝ) ∂P) f q) (hf : 0 < f)
    (hτ2 : τ ^ 2 = (Var[fun ω => (S q 0 ω : ℝ); P]
      - 2 * p * cov[fun ω => (N 0 ω : ℝ), fun ω => (S q 0 ω : ℝ); P]
      + p ^ 2 * Var[fun ω => (N 0 ω : ℝ); P]) / (∫ ω, (N 0 ω : ℝ) ∂P) ^ 2)
    (hτ : 0 < τ) (t : ℝ) :
    Tendsto (fun K : ℕ => P {ω | Real.sqrt K *
      (orderStat (pooled (fun i => N i ω) (fun i j => Y i j ω) K)
        ⌊((∑ i : Fin K, N i ω : ℕ) : ℝ) * p⌋₊ - q) ≤ t}) atTop
      (𝓝 (gaussianReal 0 (τ ^ 2 / f ^ 2).toNNReal (Set.Iic t))) := by
  set μN := ∫ ω, (N 0 ω : ℝ) ∂P with hμN
  have hμpos : 0 < μN := lt_of_le_of_ne (integral_nonneg fun ω => Nat.cast_nonneg _) hN0.symm
  have hNm' : ∀ i, Measurable fun ω => (N i ω : ℝ) := fun i => measurable_from_top.comp (hNm i)
  have hSm' : ∀ s i, Measurable fun ω => (S s i ω : ℝ) := fun s i =>
    measurable_from_top.comp (hSm s i)
  have hSN : ∀ s i ω, (S s i ω : ℝ) ≤ N i ω := fun s i ω => by
    rw [hSdef]; exact_mod_cast clusterCount_le _ _ s i
  have hS2 : ∀ s, MemLp (fun ω => (S s 0 ω : ℝ)) 2 P := fun s =>
    hN2.mono (hSm' s 0).aestronglyMeasurable (ae_of_all _ fun ω => by
      simpa using hSN s 0 ω)
  have hN1 := hN2.integrable one_le_two
  have hS1 : ∀ s, Integrable (fun ω => (S s 0 ω : ℝ)) P := fun s => (hS2 s).integrable one_le_two
  have hESq : ∫ ω, (S q 0 ω : ℝ) ∂P = p * μN := by rw [← hFq]; field_simp
  -- the centred cluster totals `Wᵢ = Sᵢ(q) − p Nᵢ` and their CLT
  set W : ℕ → Ω → ℝ := fun i ω => (S q i ω : ℝ) - p * N i ω with hW
  have hgW : Measurable fun x : ℝ × ℝ × ℝ => x.2.1 - p * x.1 := by fun_prop
  have hW2 : MemLp (W 0) 2 P := (hS2 q).sub (hN2.const_mul p)
  have hEW : ∫ ω, W 0 ω ∂P = 0 := by
    simp only [hW]
    rw [integral_sub (hS1 q) (hN1.const_mul p), integral_const_mul, hESq, ← hμN, sub_self]
  have hVW : Var[W 0; P] = (-(τ * μN)) ^ 2 := by
    have h := variance_ratioW hN2 (hS2 q) 1 p one_ne_zero
    simp only [ratioW, div_one, one_pow] at h
    simp only [hW]
    rw [h, neg_sq, mul_pow, hτ2]
    field_simp
  have hG := tendstoInDistribution_inv_sqrt_mul_sum_sub (X := W) (P' := gaussianReal 0 1)
    (Y := fun g : ℝ => -(τ * μN) * g) (hasLaw_const_mul_gaussian hVW) hW2
    ((hindep q).comp (fun _ x => x.2.1 - p * x.1) fun _ => hgW)
    (fun i => (hident q i).comp hgW)
  simp only [hEW, mul_zero, sub_zero] at hG
  -- the increments `Dᵢ = Sᵢ(q + t/√K) − Sᵢ(q)`
  set s : ℕ → ℝ := fun K => q + t / Real.sqrt K with hs
  set D : ℕ → ℕ → Ω → ℝ := fun K i ω => (S (s K) i ω : ℝ) - S q i ω with hD
  have hgD : Measurable fun x : ℝ × ℝ × ℝ => x.2.2 - x.2.1 := by fun_prop
  have hDm : ∀ K i, Measurable (D K i) := fun K i => (hSm' _ i).sub (hSm' _ i)
  have hD0 : ∀ K, MemLp (D K 0) 2 P := fun K => (hS2 _).sub (hS2 q)
  have hDid : ∀ K i, IdentDistrib (D K i) (D K 0) P P := fun K i => (hident (s K) i).comp hgD
  have hDL : ∀ K i, MemLp (D K i) 2 P := fun K i => (hDid K i).memLp_iff.mpr (hD0 K)
  have hED : ∀ K, ∫ ω, D K 0 ω ∂P =
      μN * ((∫ ω, (S (s K) 0 ω : ℝ) ∂P) / μN - (∫ ω, (S q 0 ω : ℝ) ∂P) / μN) := fun K => by
    simp only [hD]
    rw [integral_sub (hS1 _) (hS1 q)]
    field_simp
  have hsl := (tendsto_sqrt_mul_sub hF t).const_mul μN
  have hEDlim : Tendsto (fun K : ℕ => Real.sqrt K * ∫ ω, D K 0 ω ∂P) atTop
      (𝓝 (μN * (t * f))) := by
    refine hsl.congr fun K => ?_
    rw [hED]
    ring
  have hinv : Tendsto (fun K : ℕ => (Real.sqrt K)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hED0 : Tendsto (fun K : ℕ => ∫ ω, D K 0 ω ∂P) atTop (𝓝 0) := by
    have h := hinv.mul hEDlim
    rw [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with K hK
    have : Real.sqrt K ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hK)).ne'
    field_simp
  -- the sign of `D` is that of `t`, so `E|D| = |E D| → 0`
  have hE1 : ∀ K, ∫ ω, |D K 0 ω| ∂P = |∫ ω, D K 0 ω ∂P| := by
    intro K
    have hmono : ∀ {a b : ℝ}, a ≤ b → ∀ ω, (S a 0 ω : ℝ) ≤ S b 0 ω := fun h ω => by
      rw [hSdef, hSdef]; exact_mod_cast clusterCount_mono _ _ h 0
    rcases le_total 0 t with ht | ht
    · have h : ∀ ω, 0 ≤ D K 0 ω := fun ω => sub_nonneg.mpr
        (hmono (by simp only [hs]; linarith [div_nonneg ht (Real.sqrt_nonneg K)]) ω)
      rw [abs_of_nonneg (integral_nonneg h)]
      exact integral_congr_ae (ae_of_all _ fun ω => abs_of_nonneg (h ω))
    · have h : ∀ ω, D K 0 ω ≤ 0 := fun ω => sub_nonpos.mpr
        (hmono (by
          simp only [hs]
          linarith [div_nonpos_of_nonpos_of_nonneg ht (Real.sqrt_nonneg (K : ℝ))]) ω)
      rw [abs_of_nonpos (integral_nonpos h), ← integral_neg]
      exact integral_congr_ae (ae_of_all _ fun ω => abs_of_nonpos (h ω))
  have hDN : ∀ K ω, |D K 0 ω| ≤ (N 0 ω : ℝ) := fun K ω => by
    have h1 := hSN (s K) 0 ω
    have h2 := hSN q 0 ω
    have h3 : (0 : ℝ) ≤ S (s K) 0 ω := Nat.cast_nonneg _
    have h4 : (0 : ℝ) ≤ S q 0 ω := Nat.cast_nonneg _
    simp only [hD]
    rw [abs_le]
    constructor <;> linarith
  have hD2 : Tendsto (fun K => ∫ ω, D K 0 ω ^ 2 ∂P) atTop (𝓝 0) :=
    tendsto_integral_sq_of_dominated (fun K => hDm K 0) (hNm' 0) hN2 hDN
      (by simpa only [hE1, abs_zero] using hED0.abs)
  -- the remainder `R = (∑ Dᵢ + 1)/√K` tends to `E N₀ f t` in probability
  set R : ℕ → Ω → ℝ := fun K ω => Real.sqrt K * smean (D K) K ω + (Real.sqrt K)⁻¹ with hR
  have hsm2 : ∀ K, MemLp (smean (D K) K) 2 P := fun K => by
    have := (memLp_finsetSum (range K) fun i _ => hDL K i).mul_const ((K : ℝ)⁻¹)
    have e : smean (D K) K = fun ω => (∑ i ∈ range K, D K i ω) * (K : ℝ)⁻¹ := by
      funext ω; simp only [smean, div_eq_mul_inv]
    rw [e]
    exact this
  have hRc : TendstoInMeasure P R atTop fun _ => μN * (t * f) := by
    refine tendstoInMeasure_of_mean_variance
      (fun K => ((hsm2 K).const_mul _).add (memLp_const _)) ?_ ?_
    · have h := hEDlim.add hinv
      rw [add_zero] at h
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with K hK
      have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
      simp only [hR]
      rw [integral_add (((hsm2 K).integrable one_le_two).const_mul _) (integrable_const _),
        integral_const_mul]
      simp only [smean]
      rw [integral_div, integral_finsetSum _ fun i _ => (hDL K i).integrable one_le_two]
      simp only [(hDid K _).integral_eq, sum_const, card_range, nsmul_eq_mul, integral_const,
        probReal_univ, smul_eq_mul, one_mul]
      field_simp
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hD2
        (Eventually.of_forall fun _ => variance_nonneg _ _) ?_
      filter_upwards [eventually_gt_atTop 0] with K hK
      have hK' : (0 : ℝ) < K := by exact_mod_cast hK
      have hmm := cov_mean_mean_iid (hDL K) (hDL K)
        ((hindep (s K)).comp (fun _ x => (x.2.2 - x.2.1, x.2.2 - x.2.1)) fun _ => hgD.prodMk hgD)
        (fun i => (hident (s K) i).comp (hgD.prodMk hgD)) K
      have hvar : Var[R K; P] = Var[D K 0; P] := by
        simp only [hR]
        rw [variance_add_const ((hsm2 K).const_mul _).aestronglyMeasurable, variance_const_mul,
          Real.sq_sqrt hK'.le, ← covariance_self (hsm2 K).aemeasurable,
          ← covariance_self (hD0 K).aemeasurable]
        unfold smean
        rw [hmm]
        field_simp
      rw [hvar]
      exact variance_le_expectation_sq (hDm K 0).aestronglyMeasurable
  have hRm : ∀ K, AEMeasurable (R K) P := fun K =>
    (((hsm2 K).const_mul _).add (memLp_const _)).aemeasurable
  have hlimW := hG.add_of_tendstoInMeasure_const hRc hRm
  have hne : -(τ * μN) ≠ 0 := neg_ne_zero.mpr (mul_pos hτ hμpos).ne'
  have hA := tendsto_measure_pos hne hlimW
  -- the limit
  have hlim : gaussianReal 0 1 {g | 0 < -(τ * μN) * g + μN * (t * f)} =
      gaussianReal 0 (τ ^ 2 / f ^ 2).toNNReal (Set.Iic t) := by
    have hlaw := (hasLaw_const_mul_gaussian (τ := τ / f) (v := τ ^ 2 / f ^ 2) (by ring)).map_eq
    rw [← hlaw, Measure.map_apply (by fun_prop) measurableSet_Iic]
    have hnull := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    have hset : (fun g : ℝ => τ / f * g) ⁻¹' Set.Iic t = Set.Iic (t * f / τ) := by
      ext g
      simp only [Set.mem_preimage, Set.mem_Iic]
      rw [le_div_iff₀ hτ, div_mul_eq_mul_div, div_le_iff₀ hf, mul_comm g τ]
    have hset' : {g : ℝ | 0 < -(τ * μN) * g + μN * (t * f)} = Set.Iio (t * f / τ) := by
      ext g
      simp only [Set.mem_ofPred_eq, Set.mem_Iio]
      rw [lt_div_iff₀ hτ, show -(τ * μN) * g + μN * (t * f) = μN * (t * f - g * τ) by ring,
        mul_pos_iff_of_pos_left hμpos, sub_pos]
    rw [hset, hset']
    exact measure_congr Iio_ae_eq_Iic
  rw [hlim] at hA
  -- the pooled sample has at least `1/p` observations with probability tending to one
  have hsum : ∀ (K : ℕ) ω, ((∑ i : Fin K, N i ω : ℕ) : ℝ) = ∑ i ∈ range K, (N i ω : ℝ) := by
    intro K ω
    rw [Fin.sum_univ_eq_sum_range (fun i => N i ω) K]
    push_cast
    rfl
  have hgN : Measurable fun x : ℝ × ℝ × ℝ => (x.1, x.2.1) := by fun_prop
  have hlln : TendstoInMeasure P (smean fun i ω => (N i ω : ℝ)) atTop fun _ => μN :=
    tendstoInMeasure_of_tendsto_ae
      (fun K => ((Finset.measurable_fun_sum _ fun k _ => hNm' k).div_const _).aestronglyMeasurable)
      (smean_X_ae_tendsto (Y := fun i ω => (S q i ω : ℝ)) hN2
        ((hindep q).comp (fun _ x => (x.1, x.2.1)) fun _ => hgN)
        (fun i => (hident q i).comp hgN))
  have hbad := (tendstoInMeasure_iff_norm.mp hlln) (μN / 2) (half_pos hμpos)
  refine Statistics.Asymptotics.tendsto_measure_of_agree hA hbad ?_
  have hbig : Tendsto (fun K : ℕ => (K : ℝ) * (μN / 2 * p)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (mul_pos (half_pos hμpos) hp0)
  filter_upwards [hbig.eventually_ge_atTop 1, eventually_gt_atTop 0] with K hK hK0 ω hω
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK0
  have hsq : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK'
  simp only [not_le, Real.norm_eq_abs, abs_lt] at hω
  have hMK : (K : ℝ) * (μN / 2) ≤ ((∑ i : Fin K, N i ω : ℕ) : ℝ) := by
    have h1 := hω.1
    unfold smean at h1
    rw [← hsum] at h1
    have h2 : μN / 2 < ((∑ i : Fin K, N i ω : ℕ) : ℝ) / K := by linarith
    rw [lt_div_iff₀ hK'] at h2
    linarith
  set M : ℕ := ∑ i : Fin K, N i ω with hMdef
  have hMp : 1 ≤ (M : ℝ) * p := by nlinarith
  have hr1 : 1 ≤ ⌊(M : ℝ) * p⌋₊ := (Nat.one_le_floor_iff _).mpr hMp
  by_cases hp1 : p ≤ 1
  swap
  · -- `p ≤ 1` because `S ≤ N`
    exfalso
    apply hp1
    rw [← hFq, div_le_one hμpos]
    exact integral_mono (hS1 q) hN1 fun ω => hSN q 0 ω
  have hrM : ⌊(M : ℝ) * p⌋₊ ≤ M := Nat.floor_le_of_le (by
    have : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    nlinarith)
  have hcount : ((countLE (pooled (fun i => N i ω) (fun i j => Y i j ω) K) (s K) : ℕ) : ℝ) =
      ∑ i ∈ range K, (S (s K) i ω : ℝ) := by
    rw [countLE_pooled]
    simp only [hSdef]
    push_cast
    rfl
  have hstep : Real.sqrt K * (orderStat (pooled (fun i => N i ω) (fun i j => Y i j ω) K)
      ⌊(M : ℝ) * p⌋₊ - q) ≤ t ↔
      orderStat (pooled (fun i => N i ω) (fun i j => Y i j ω) K) ⌊(M : ℝ) * p⌋₊ ≤ s K := by
    simp only [hs]
    rw [← le_div_iff₀' hsq, sub_le_iff_le_add']
  change Real.sqrt K * _ ≤ t ↔ 0 < _
  rw [hstep, orderStat_le_iff _ hr1 hrM, ← Nat.lt_succ_iff,
    Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _) hp0.le)]
  push_cast
  rw [hcount]
  have hexp : (Real.sqrt K)⁻¹ * (∑ i ∈ range K, W i ω) + R K ω =
      (Real.sqrt K)⁻¹ * (∑ i ∈ range K, (S (s K) i ω : ℝ) + 1 - (M : ℝ) * p) := by
    have hKs : Real.sqrt K * (1 / K) = (Real.sqrt K)⁻¹ := by
      rw [mul_one_div, Real.sqrt_div_self', one_div]
    simp only [hR, smean, hW, hD, sum_sub_distrib, ← mul_sum]
    rw [hMdef, hsum, ← hKs]
    ring
  simp only [Pi.add_apply]
  rw [hexp, mul_pos_iff_of_pos_left (inv_pos.mpr hsq), sub_pos]

/-- Two samples with the same counts have the same order statistics. -/
lemma orderStat_congr {m n : ℕ} (x : Fin m → ℝ) (y : Fin n → ℝ)
    (h : ∀ q, countLE x q = countLE y q) {r : ℕ} (hr : 1 ≤ r) (hm : r ≤ m) (hn : r ≤ n) :
    orderStat x r = orderStat y r := by
  refine le_antisymm ?_ ?_
  · rw [orderStat_le_iff x hr hm, h, ← orderStat_le_iff y hr hn]
  · rw [orderStat_le_iff y hr hn, ← h, ← orderStat_le_iff x hr hm]

/-- **The quantile CLT for iid observations** (eq. (7), Section 4.1): if `F(s) = P(X ≤ s)` has
`F(q) = p ∈ (0, 1)` and `F'(q) = f > 0`, then for every `t`,
`P(√n (X₍⌊np⌋₎ − q) ≤ t) → Φ_{p(1 − p)/f²}(t)`. -/
theorem quantile_clt_iid {X : ℕ → Ω → ℝ} (hXm : ∀ k, Measurable (X k)) (hind : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) {q p f : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hFq : P.real {ω | X 0 ω ≤ q} = p)
    (hF : HasDerivAt (fun s => P.real {ω | X 0 ω ≤ s}) f q) (hf : 0 < f) (t : ℝ) :
    Tendsto (fun n : ℕ => P {ω | Real.sqrt n *
      (orderStat (fun i : Fin n => X i ω) ⌊(n : ℝ) * p⌋₊ - q) ≤ t}) atTop
      (𝓝 (gaussianReal 0 (p * (1 - p) / f ^ 2).toNNReal (Set.Iic t))) := by
  set S : ℝ → ℕ → Ω → ℕ := fun s i ω => if X i ω ≤ s then 1 else 0 with hS
  have hSdef : ∀ s i ω, S s i ω = clusterCount (fun _ => 1) (fun i _ => X i ω) s i := by
    intro s i ω
    simp only [hS, clusterCount, countLE, card_filter, sum_const, card_univ, Fintype.card_fin,
      one_smul]
  have hSr : ∀ s i ω, (S s i ω : ℝ) = {x : ℝ | x ≤ s}.indicator 1 (X i ω) := by
    intro s i ω
    simp only [hS, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
    split_ifs <;> simp
  have hSm : ∀ s i, Measurable (S s i) := fun s i =>
    Measurable.ite (hXm i measurableSet_Iic) measurable_const measurable_const
  have hES : ∀ s, ∫ ω, (S s 0 ω : ℝ) ∂P = P.real {ω | X 0 ω ≤ s} := by
    intro s
    have e : (fun ω => (S s 0 ω : ℝ)) = {ω | X 0 ω ≤ s}.indicator 1 := by
      funext ω; rw [hSr]; simp [Set.indicator_apply]
    have hm : MeasurableSet {ω | X 0 ω ≤ s} := hXm 0 measurableSet_Iic
    rw [e, integral_indicator_one hm]
  have hg : ∀ s, Measurable fun x : ℝ =>
      ((1 : ℝ), ({x : ℝ | x ≤ q}.indicator (1 : ℝ → ℝ) x,
        {x : ℝ | x ≤ s}.indicator (1 : ℝ → ℝ) x)) :=
    fun s => measurable_const.prodMk ((measurable_one.indicator measurableSet_Iic).prodMk
      (measurable_one.indicator measurableSet_Iic))
  have hv0 : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
  have hS2 : MemLp (fun ω => (S q 0 ω : ℝ)) 2 P :=
    MemLp.of_bound (measurable_from_top.comp (hSm q 0)).aestronglyMeasurable 1
      (ae_of_all _ fun ω => by simp only [hS]; split_ifs <;> simp)
  have hVS : Var[fun ω => (S q 0 ω : ℝ); P] = p * (1 - p) := by
    rw [variance_eq_sub hS2, hES, hFq]
    have e : (fun ω => (S q 0 ω : ℝ)) ^ 2 = fun ω => (S q 0 ω : ℝ) := by
      funext ω; simp only [Pi.pow_apply, hS]; split_ifs <;> simp
    rw [e, hES, hFq]
    ring
  have h := quantile_clt_clustered (N := fun _ _ => 1) (Y := fun i _ => X i) S hSdef
    (q := q) (p := p) (τ := Real.sqrt (p * (1 - p))) (f := f) (fun _ => measurable_const) hSm
    (memLp_const _)
    (fun s => by
      simpa only [hSr, Nat.cast_one, Function.comp_def] using hind.comp (fun _ => _) fun _ => hg s)
    (fun s i => by
      simpa only [hSr, Nat.cast_one, Function.comp_def] using (hident i).comp (hg s))
    (by simp) hp0 (by rw [hES, hFq]; simp) (by simpa [hES] using hF) hf
    (by
      rw [Real.sq_sqrt hv0.le, hVS]
      have hc : Var[fun _ : Ω => (1 : ℝ); P] = 0 := by
        rw [← covariance_self aemeasurable_const, covariance_const_left]
      simp only [Nat.cast_one, covariance_const_left, hc]
      simp)
    (Real.sqrt_pos.mpr hv0) t
  rw [Real.sq_sqrt hv0.le] at h
  refine h.congr' ?_
  have hbig : Tendsto (fun n : ℕ => (n : ℝ) * p) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hp0
  filter_upwards [hbig.eventually_ge_atTop 1] with n hn
  have hr1 : 1 ≤ ⌊(n : ℝ) * p⌋₊ := (Nat.one_le_floor_iff _).mpr hn
  have hrn : ⌊(n : ℝ) * p⌋₊ ≤ n := Nat.floor_le_of_le (by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    nlinarith)
  have hn1 : (∑ _i : Fin n, 1) = n := by simp
  congr 1
  ext ω
  have hc : ∀ s, countLE (pooled (fun _ => 1) (fun i _ => X i ω) n) s =
      countLE (fun i : Fin n => X i ω) s := by
    intro s
    rw [countLE_pooled]
    simp only [← hSdef, hS, countLE, card_filter]
    exact (Fin.sum_univ_eq_sum_range (fun k => if X k ω ≤ s then 1 else 0) n).symm
  simp only [Set.mem_ofPred_eq, hn1]
  rw [orderStat_congr _ _ hc hr1 (by rw [hn1]; exact hrn) hrn]

end DengKnoblichLu
end ExperimentLib
