/-
Coverage of the outer confidence interval for a quantile, Deng, Knoblich & Lu
(arXiv:1803.06336v4), Section 4.2.

With ranks `L = ⌈M(p − h)⌉` and `U = ⌊M(p + h)⌋ + 1` for a sample of size `M`, the event
`x₍L₎ ≤ q < x₍U₎` is `|Ȳ − p| ≤ h`, where `Ȳ` is the fraction of observations at or below `q`
(`outerCI_ranks_iff`). So a normal limit for `Ȳ` gives the coverage.

* `outerCI_coverage`: the general statement. If `√K (Ȳ_K − p) ⇒ N(0, τ²)` and `τ̂_K → τ > 0` in
  probability, the interval with `h = z τ̂_K/√K` covers `q` with probability tending to
  `P(|N(0, 1)| ≤ z)`, which is `1 − α` for `z = z_{α/2}`.
* `printed_ranks_example`: step 5 as printed, `n(p ± zσ)`, gives ranks outside the sample.
* `outerCI_coverage_iid`: the traditional interval for iid data, `τ² = p(1 − p)`.
* `outerCI_coverage_clustered`: the pre-adjusted interval for clustered data, with `τ²` the
  Delta-method variance of eq. (6) and `τ̂` any consistent estimate of it.

Not proved: that the paper's plug-in, which evaluates eq. (6) at the indicators
`1{Xᵢ ≤ X₍⌊np⌋₎}`, is consistent, and the post-adjusted interval.
-/
module

public import ExperimentLib.Papers.DengKnoblichLu.Asymptotic
public import ExperimentLib.Papers.DengKnoblichLu.Quantile
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section

open scoped Topology ENNReal
open MeasureTheory ProbabilityTheory Finset Filter

namespace ExperimentLib
namespace DengKnoblichLu

/-- The lower rank `L = ⌈M(p − h)⌉` of the outer interval. -/
noncomputable def lowerRank (M : ℕ) (p h : ℝ) : ℕ := ⌈M * (p - h)⌉₊

/-- The upper rank `U = ⌊M(p + h)⌋ + 1` of the outer interval, with the paper's `+ 1`. -/
noncomputable def upperRank (M : ℕ) (p h : ℝ) : ℕ := ⌊M * (p + h)⌋₊ + 1

/-- The event that the outer interval covers `q`. -/
def Covers {M : ℕ} (x : Fin M → ℝ) (p h q : ℝ) : Prop :=
  orderStat x (lowerRank M p h) ≤ q ∧ q < orderStat x (upperRank M p h)

/-- **The outer interval covers `q` iff `|Ȳ − p| ≤ h`**, when the ranks fall in `1..M`. -/
theorem outerCI_ranks_iff {M : ℕ} (hM : 0 < M) (x : Fin M → ℝ) (q : ℝ) {p h : ℝ} (hh : 0 ≤ h)
    (hl : 0 < p - h) (hu : p + h < 1) :
    Covers x p h q ↔ |(countLE x q : ℝ) / M - p| ≤ h := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hpos : 0 ≤ (M : ℝ) * (p + h) := mul_nonneg hM'.le (by linarith)
  have hL1 : 1 ≤ lowerRank M p h := Nat.one_le_ceil_iff.mpr (mul_pos hM' hl)
  have hLn : lowerRank M p h ≤ M := Nat.ceil_le.mpr (by nlinarith)
  have hUn : upperRank M p h ≤ M := by
    have : ⌊(M : ℝ) * (p + h)⌋₊ < M := (Nat.floor_lt hpos).mpr (by nlinarith)
    unfold upperRank
    omega
  have hU1 : 1 ≤ upperRank M p h := Nat.le_add_left 1 _
  unfold Covers
  rw [outerCI_iff x hL1 hLn hU1 hUn]
  unfold lowerRank upperRank
  rw [Nat.ceil_le, Nat.lt_succ_iff, Nat.le_floor_iff hpos, abs_le, neg_le_sub_iff_le_add,
    sub_le_iff_le_add, div_le_iff₀ hM', ← sub_le_iff_le_add, le_div_iff₀ hM']
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- **Step 5 of the pre-adjusted interval drops a `1/√n`** (Section 4.2). For `n = 10000` iid
observations, `p = 0.95`, `z = 1.96` and `σ = √(p(1 − p))`, the printed `L, U = n(p ± zσ)` are below
`5300` and above `n` itself, so the rank `U` does not exist. The display's `n(p ± zσ/√n)` stays
between `9457` and `9543`. -/
theorem printed_ranks_example :
    let n : ℝ := 10000
    let σ : ℝ := Real.sqrt (0.95 * (1 - 0.95))
    n * (0.95 - 1.96 * σ) < 5300 ∧ n < n * (0.95 + 1.96 * σ) ∧
      9457 < n * (0.95 - 1.96 * σ / Real.sqrt n) ∧
      n * (0.95 + 1.96 * σ / Real.sqrt n) < 9543 := by
  intro n σ
  have h1 : 0.2179 < σ := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2 : σ < 0.218 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hn : Real.sqrt n = 100 := by
    rw [show n = 100 ^ 2 by norm_num [n]]
    exact Real.sqrt_sq (by norm_num)
  rw [hn]
  simp only [n]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

section General

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- If `P(Aₙ) → c` and the events `Eₙ` agree with `Aₙ` off sets of vanishing probability, then
`P(Eₙ) → c`. No measurability is needed. -/
lemma tendsto_measure_of_agree {A E B : ℕ → Set Ω} {c : ℝ≥0∞}
    (hA : Tendsto (fun n => P (A n)) atTop (𝓝 c)) (hB : Tendsto (fun n => P (B n)) atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, ∀ ω ∉ B n, ω ∈ E n ↔ ω ∈ A n) :
    Tendsto (fun n => P (E n)) atTop (𝓝 c) := by
  have hup : Tendsto (fun n => P (A n) + P (B n)) atTop (𝓝 c) := by simpa using hA.add hB
  have hlo : Tendsto (fun n => P (A n) - P (B n)) atTop (𝓝 c) := by
    simpa using ENNReal.Tendsto.sub hA hB (Or.inr ENNReal.zero_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup ?_ ?_
  · filter_upwards [h] with n hn
    rw [tsub_le_iff_right]
    refine (measure_mono fun ω hω => ?_).trans (measure_union_le (E n) (B n))
    by_cases hb : ω ∈ B n
    · exact Or.inr hb
    · exact Or.inl ((hn ω hb).mpr hω)
  · filter_upwards [h] with n hn
    refine (measure_mono fun ω hω => ?_).trans (measure_union_le (A n) (B n))
    by_cases hb : ω ∈ B n
    · exact Or.inr hb
    · exact Or.inl ((hn ω hb).mp hω)

/-- If `T_K ⇒ N(0, τ²)` and `τ̂_K → τ > 0` in probability, then
`P(|T_K| ≤ z τ̂_K) → P(|N(0, 1)| ≤ z)`. -/
lemma tendsto_measure_abs_le {T τhat : ℕ → Ω → ℝ} {τ z : ℝ} (hτ : 0 < τ)
    (hT : TendstoInDistribution T atTop (fun g : ℝ => τ * g) (fun _ => P) (gaussianReal 0 1))
    (hτm : ∀ K, AEMeasurable (τhat K) P) (hτc : TendstoInMeasure P τhat atTop fun _ => τ) :
    Tendsto (fun K => P {ω | |T K ω| ≤ z * τhat K ω}) atTop
      (𝓝 (gaussianReal 0 1 (Set.Icc (-z) z))) := by
  have hg : Continuous fun p : ℝ × ℝ => |p.1| - z * p.2 := by fun_prop
  have hS := hT.continuous_comp_prodMk_of_tendstoInMeasure_const hg hτc hτm
  have hlim : (fun g : ℝ => |τ * g| - z * τ) ⁻¹' Set.Iic 0 = Set.Icc (-z) z := by
    ext g
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Icc, sub_nonpos, abs_mul, abs_of_pos hτ]
    rw [mul_comm z τ, mul_le_mul_iff_right₀ hτ, abs_le]
  have hbd : (fun g : ℝ => |τ * g| - z * τ) ⁻¹' {0} ⊆ {z, -z} := by
    intro g hg0
    simp only [Set.mem_preimage, Set.mem_singleton_iff, abs_mul, abs_of_pos hτ] at hg0
    have : |g| = z := mul_left_cancel₀ hτ.ne' (by linarith)
    rcases abs_choice g with h | h
    · left; linarith
    · right; simp only [Set.mem_singleton_iff]; linarith
  have hmeas : Measurable fun g : ℝ => |τ * g| - z * τ := by fun_prop
  have hnull :
      ((gaussianReal 0 1).map fun g : ℝ => |τ * g| - z * τ) (frontier (Set.Iic 0)) = 0 := by
    rw [frontier_Iic, Measure.map_apply hmeas (measurableSet_singleton 0)]
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    exact measure_mono_null hbd ((Set.toFinite _).measure_zero _)
  have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hS.tendsto hnull
  change Tendsto (fun K => P.map (fun ω => |T K ω| - z * τhat K ω) (Set.Iic 0)) atTop
    (𝓝 ((gaussianReal 0 1).map (fun g : ℝ => |τ * g| - z * τ) (Set.Iic 0))) at h
  rw [Measure.map_apply hmeas measurableSet_Iic, hlim] at h
  refine h.congr fun K => ?_
  rw [Measure.map_apply_of_aemeasurable (hS.forall_aemeasurable K) measurableSet_Iic]
  congr 1
  ext ω
  simp

/-- **Coverage of the outer interval, general form** (Section 4.2). `x K ω` is a sample of size
`M K ω`, nonempty with probability tending to one, whose fraction `Ȳ` of observations at or below
`q` satisfies `√K (Ȳ − p) ⇒ N(0, τ²)`. If `τ̂_K → τ > 0` in probability and `z ≥ 0`, the outer
interval with half-width `h = z τ̂_K/√K` on the rank scale covers `q` with probability tending to
`P(|N(0, 1)| ≤ z)`. -/
theorem outerCI_coverage {M : ℕ → Ω → ℕ} (x : ∀ K ω, Fin (M K ω) → ℝ) {q p τ z : ℝ}
    {τhat : ℕ → Ω → ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hτ : 0 < τ) (hz : 0 ≤ z)
    (hM : Tendsto (fun K => P {ω | M K ω = 0}) atTop (𝓝 0))
    (hT : TendstoInDistribution
      (fun (K : ℕ) ω => Real.sqrt K * ((countLE (x K ω) q : ℝ) / M K ω - p)) atTop
      (fun g : ℝ => τ * g) (fun _ => P) (gaussianReal 0 1))
    (hτm : ∀ K, AEMeasurable (τhat K) P) (hτc : TendstoInMeasure P τhat atTop fun _ => τ) :
    Tendsto (fun K : ℕ => P {ω | Covers (x K ω) p (z * τhat K ω / Real.sqrt K) q}) atTop
      (𝓝 (gaussianReal 0 1 (Set.Icc (-z) z))) := by
  have hbad : Tendsto (fun K => P ({ω | M K ω = 0} ∪
      {ω | ENNReal.ofReal (τ / 2) ≤ edist (τhat K ω) τ})) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hM.add (hτc (ENNReal.ofReal (τ / 2)) (by simpa using half_pos hτ)))
      (fun _ => zero_le) fun K => measure_union_le _ _
  refine tendsto_measure_of_agree (tendsto_measure_abs_le hτ hT hτm hτc) hbad ?_
  -- for large `K` the half-width is below `min p (1 − p)` off the bad set
  have hsmall : Tendsto (fun K : ℕ => z * (3 * τ / 2) / Real.sqrt K) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hsmall.eventually_lt_const (lt_min hp0 (sub_pos.mpr hp1)),
    eventually_gt_atTop 0] with K hK hK0 ω hω
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hω
  obtain ⟨hM0, hd⟩ := hω
  rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff (half_pos hτ), Real.dist_eq, abs_lt] at hd
  have hs : 0 < Real.sqrt K := Real.sqrt_pos.mpr (by exact_mod_cast hK0)
  have hh0 : 0 ≤ z * τhat K ω / Real.sqrt K :=
    div_nonneg (mul_nonneg hz (by linarith)) hs.le
  have hh1 : z * τhat K ω / Real.sqrt K ≤ z * (3 * τ / 2) / Real.sqrt K := by
    gcongr
    linarith
  have hmin := lt_min_iff.mp (hh1.trans_lt hK)
  change Covers _ _ _ _ ↔ |_| ≤ _
  rw [outerCI_ranks_iff (Nat.pos_of_ne_zero hM0) (x K ω) q hh0 (by linarith) (by linarith),
    abs_mul, abs_of_pos hs, le_div_iff₀ hs, mul_comm]

/-- `τ g` with `g ~ N(0, 1)` has law `N(0, τ²)`. -/
lemma hasLaw_const_mul_gaussian {τ v : ℝ} (hv : v = τ ^ 2) :
    HasLaw (fun g : ℝ => τ * g) (gaussianReal 0 v.toNNReal) (gaussianReal 0 1) := by
  have h := gaussianReal_const_mul (X := id) (HasLaw.id (μ := gaussianReal 0 1)) τ
  have e : v.toNNReal = NNReal.mk (τ ^ 2) (sq_nonneg τ) * 1 := by
    ext
    simp [hv, Real.coe_toNNReal _ (sq_nonneg τ)]
  rw [e]
  simpa using h

end General

section IID

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Asymptotic coverage of the outer interval for iid data** (Section 4.2). If
`P(X ≤ q) = p ∈ (0, 1)`, the interval with ranks `L = ⌈n(p − z σ/√n)⌉` and
`U = ⌊n(p + z σ/√n)⌋ + 1`, `σ² = p(1 − p)`, covers `q` with probability tending to
`P(|N(0, 1)| ≤ z)`. -/
theorem outerCI_coverage_iid {X : ℕ → Ω → ℝ} (hXm : ∀ k, Measurable (X k)) (hind : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) {q p z : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hz : 0 ≤ z) (hq : P.real {ω | X 0 ω ≤ q} = p) :
    Tendsto (fun n : ℕ => P {ω | Covers (fun i : Fin n => X i ω) p
      (z * Real.sqrt (p * (1 - p)) / Real.sqrt n) q}) atTop
      (𝓝 (gaussianReal 0 1 (Set.Icc (-z) z))) := by
  have hv0 : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
  set f : ℝ → ℝ := (Set.Iic q).indicator 1 with hf
  have hfm : Measurable f := measurable_one.indicator measurableSet_Iic
  set B : ℕ → Ω → ℝ := fun k ω => f (X k ω) with hB
  have hBb : ∀ k ω, ‖B k ω‖ ≤ 1 := fun k ω => by
    simp only [hB, hf, Set.indicator_apply]; split_ifs <;> simp
  have hB2 : MemLp (B 0) 2 P :=
    MemLp.of_bound (hfm.comp (hXm 0)).aestronglyMeasurable 1 (ae_of_all _ (hBb 0))
  have hBeq : B 0 = {ω | X 0 ω ≤ q}.indicator 1 := by
    ext ω; simp [hB, hf, Set.indicator_apply]
  have hms : MeasurableSet {ω | X 0 ω ≤ q} := hXm 0 measurableSet_Iic
  have hE : ∫ ω, B 0 ω ∂P = p := by rw [hBeq, integral_indicator_one hms, hq]
  have hV : Var[B 0; P] = p * (1 - p) := by
    rw [variance_eq_sub hB2, hE]
    have : B 0 ^ 2 = B 0 := by
      ext ω; simp only [Pi.pow_apply, hBeq, Set.indicator_apply]; split_ifs <;> simp
    rw [this, hE]
    ring
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub (X := B)
    (P' := gaussianReal 0 1) (Y := fun g : ℝ => Real.sqrt (p * (1 - p)) * g)
    (hasLaw_const_mul_gaussian (by rw [hV, Real.sq_sqrt hv0.le])) hB2
    (hind.comp (fun _ => f) fun _ => hfm) (fun k => (hident k).comp hfm)
  refine outerCI_coverage (M := fun n _ => n) (fun n ω (i : Fin n) => X i ω) hp0 hp1
    (Real.sqrt_pos.mpr hv0) hz ?_ ?_ (fun _ => aemeasurable_const)
    (tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (ae_of_all _ fun _ => tendsto_const_nhds))
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp [hn.ne']
  · convert hclt using 3 with n ω
    rw [inv_sqrt_mul_sub', hE]
    congr 3
    simp only [countLE, card_filter, hB, hf, Set.indicator_apply, Set.mem_Iic, Pi.one_apply]
    push_cast
    exact Fin.sum_univ_eq_sum_range (fun k => if X k ω ≤ q then (1 : ℝ) else 0) n

end IID

section Clustered

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The first `K` clusters pooled into one sample: cluster `i` contributes its `Nᵢ` observations
`Y i 0, …, Y i (Nᵢ − 1)`. -/
def pooled (N : ℕ → ℕ) (Y : ℕ → ℕ → ℝ) (K : ℕ) : Fin (∑ i : Fin K, N i) → ℝ :=
  fun t => Y (finSigmaFinEquiv.symm t).1 (finSigmaFinEquiv.symm t).2

/-- `Sᵢ = #{j < Nᵢ : Yᵢⱼ ≤ q}`, the cluster total of the indicators. -/
noncomputable def clusterCount (N : ℕ → ℕ) (Y : ℕ → ℕ → ℝ) (q : ℝ) (i : ℕ) : ℕ :=
  countLE (fun j : Fin (N i) => Y i j) q

lemma countLE_pooled (N : ℕ → ℕ) (Y : ℕ → ℕ → ℝ) (K : ℕ) (q : ℝ) :
    countLE (pooled N Y K) q = ∑ i ∈ range K, clusterCount N Y q i := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => clusterCount N Y q i) K]
  simp only [countLE, clusterCount, card_filter]
  exact (Equiv.sum_comp finSigmaFinEquiv.symm
    (fun s : (i : Fin K) × Fin (N i) => if Y s.1 s.2 ≤ q then 1 else 0)).trans
    (Fintype.sum_sigma _)

/-- **Asymptotic coverage of the pre-adjusted outer interval for clustered data** (Section 4.2).
Cluster `i` has size `Nᵢ` and `Sᵢ` observations at or below `q`; the pairs `(Nᵢ, Sᵢ)` are iid and
square integrable, and `p = E S/E N` is the population fraction at or below `q`. With `τ²/K` the
variance of eq. (6) and `τ̂ → τ` in probability, the outer interval of the pooled sample with
half-width `z τ̂/√K` covers `q` with probability tending to `P(|N(0, 1)| ≤ z)`. -/
theorem outerCI_coverage_clustered {N : ℕ → Ω → ℕ} {Y : ℕ → ℕ → Ω → ℝ} {q p τ z : ℝ}
    {τhat : ℕ → Ω → ℝ} (S : ℕ → Ω → ℕ)
    (hSdef : ∀ i ω, S i ω = clusterCount (fun i => N i ω) (fun i j => Y i j ω) q i)
    (hNm : ∀ i, Measurable (N i)) (hSm : ∀ i, Measurable (S i))
    (hN2 : MemLp (fun ω => (N 0 ω : ℝ)) 2 P) (hS2 : MemLp (fun ω => (S 0 ω : ℝ)) 2 P)
    (hindep : iIndepFun (fun i ω => ((N i ω : ℝ), (S i ω : ℝ))) P)
    (hident : ∀ i, IdentDistrib (fun ω => ((N i ω : ℝ), (S i ω : ℝ)))
      (fun ω => ((N 0 ω : ℝ), (S 0 ω : ℝ))) P P)
    (hN0 : ∫ ω, (N 0 ω : ℝ) ∂P ≠ 0)
    (hp : p = (∫ ω, (S 0 ω : ℝ) ∂P) / ∫ ω, (N 0 ω : ℝ) ∂P) (hp0 : 0 < p) (hp1 : p < 1)
    (hτ2 : τ ^ 2 = (Var[fun ω => (S 0 ω : ℝ); P]
      - 2 * p * cov[fun ω => (N 0 ω : ℝ), fun ω => (S 0 ω : ℝ); P]
      + p ^ 2 * Var[fun ω => (N 0 ω : ℝ); P]) / (∫ ω, (N 0 ω : ℝ) ∂P) ^ 2)
    (hτ : 0 < τ) (hz : 0 ≤ z)
    (hτm : ∀ K, AEMeasurable (τhat K) P) (hτc : TendstoInMeasure P τhat atTop fun _ => τ) :
    Tendsto (fun K : ℕ => P {ω | Covers (pooled (fun i => N i ω) (fun i j => Y i j ω) K) p
      (z * τhat K ω / Real.sqrt K) q}) atTop (𝓝 (gaussianReal 0 1 (Set.Icc (-z) z))) := by
  have hNm' : ∀ i, Measurable fun ω => (N i ω : ℝ) := fun i => measurable_from_top.comp (hNm i)
  have hSm' : ∀ i, Measurable fun ω => (S i ω : ℝ) := fun i => measurable_from_top.comp (hSm i)
  have hclt := cluster_clt (X := fun i ω => (N i ω : ℝ)) (Y := fun i ω => (S i ω : ℝ))
    hNm' hSm' hN2 hS2 hindep hident (P' := gaussianReal 0 1) (Z := fun g : ℝ => τ * g) hN0
    (by rw [← hp]; exact hasLaw_const_mul_gaussian hτ2.symm)
  have hsum : ∀ (K : ℕ) ω, ((∑ i : Fin K, N i ω : ℕ) : ℝ) = ∑ i ∈ range K, (N i ω : ℝ) := by
    intro K ω
    rw [Fin.sum_univ_eq_sum_range (fun i => N i ω) K]
    push_cast
    rfl
  refine outerCI_coverage (M := fun K ω => ∑ i : Fin K, N i ω)
    (fun K ω => pooled (fun i => N i ω) (fun i j => Y i j ω) K) hp0 hp1 hτ hz ?_ ?_ hτm hτc
  · -- the pooled sample is nonempty with probability tending to one
    set μN := ∫ ω, (N 0 ω : ℝ) ∂P with hμN
    have hlln : TendstoInMeasure P (smean fun i ω => (N i ω : ℝ)) atTop fun _ => μN :=
      tendstoInMeasure_of_tendsto_ae
        (fun K =>
          ((Finset.measurable_fun_sum _ fun k _ => hNm' k).div_const _).aestronglyMeasurable)
        (smean_X_ae_tendsto (Y := fun i ω => (S i ω : ℝ)) hN2 hindep hident)
    have hpos : 0 < ENNReal.ofReal |μN| := by simpa using hN0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hlln _ hpos)
      (fun _ => zero_le) fun K => measure_mono fun ω hω => ?_
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have h0 : smean (fun i ω => (N i ω : ℝ)) K ω = 0 := by
      unfold smean
      rw [← hsum, hω]
      simp
    rw [h0, edist_dist, Real.dist_eq, zero_sub, abs_neg]
  · convert hclt using 3 with K ω
    rw [← hp, ← hsum, countLE_pooled]
    simp only [hSdef]
    push_cast
    rfl

end Clustered

end DengKnoblichLu
end ExperimentLib
