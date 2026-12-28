module

public import ExperimentLib.Statistics.Asymptotics.AsymptoticallyLinear
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Moments.Variance

/-!
# Sequences evaluated at an independent random index

If `X n → a` in probability and `T t` is a random index that is independent of the sequence and
tends to infinity in probability, then `X (T t) → a` in probability. For partial sums of independent
terms, a random index `T t` with `T t / t → r` can be replaced by any deterministic index `m t` with
`m t / t → r`, at the root-`t` scale.

PaperLib has Anscombe's theorem in several forms
(`ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_stopped_sum_sub_filter`). They give the limit
law of one randomly stopped sum. For the difference of two such sums whose random indices depend on
each other, as in an A/B test, the replacement in probability proved here is what is needed.

## Main results

* `measure_randomIndex_le`: a union bound over an independent index.
* `tendstoInMeasure_randomIndex`: convergence in probability at an independent random index.
* `tendstoInMeasure_binomialIndex`: the case of a binomial index.
* `tendsto_binomial_le`: a binomial index tends to infinity in probability.
* `tendstoInMeasure_sum_randomIndex_sub`: replacing a random index by a deterministic one.

## References

* [liao2024statistical] Liao and Kroer, "Statistical Inference and A/B Testing in Fisher Markets
  and Paced Auctions" (arXiv:2406.15522), Lemmas EC.24 and EC.25.
-/

open Finset MeasureTheory ProbabilityTheory Filter Topology

@[expose] public section

namespace ExperimentLib.Statistics.Asymptotics

variable {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T] {P : Measure Ω}

/-- **A union bound over an independent index.** Let [`N` be independent of `Y`](hyp:hi) and let
[each event `A n` be determined by `Y`, up to a null set](hyp:hA). If [`P(A n) ≤ δ` for the indices
in `K`](hyp:h), then [`P(A N) ≤ P(N ∉ K) + δ`](goal). -/
theorem measure_randomIndex_le [IsProbabilityMeasure P] {Y : Ω → T} {N : Ω → ℕ}
    (hN : Measurable N) (hi : IndepFun N Y P) {A : ℕ → Set Ω}
    (hA : ∀ n, ∃ B, MeasurableSet B ∧ A n =ᵐ[P] Y ⁻¹' B) {K : Set ℕ} {δ : ENNReal}
    (h : ∀ n ∈ K, P (A n) ≤ δ) : P {ω | ω ∈ A (N ω)} ≤ P {ω | N ω ∉ K} + δ := by
  classical
  have h1 : {ω | ω ∈ A (N ω)} ⊆ {ω | N ω ∉ K} ∪ ⋃ n, if n ∈ K then N ⁻¹' {n} ∩ A n else ∅ := by
    intro ω hω
    by_cases hK : N ω ∈ K
    · refine Or.inr (Set.mem_iUnion.mpr ⟨N ω, ?_⟩)
      rw [ite_eq_left hK]
      exact ⟨rfl, hω⟩
    · exact Or.inl hK
  have h2 : ∀ n, P (if n ∈ K then N ⁻¹' {n} ∩ A n else ∅) ≤ P (N ⁻¹' {n}) * δ := fun n => by
    split_ifs with hn
    · obtain ⟨B, hB, hAB⟩ := hA n
      have e : (N ⁻¹' {n} ∩ A n : Set Ω) =ᵐ[P] (N ⁻¹' {n} ∩ Y ⁻¹' B : Set Ω) := by
        filter_upwards [hAB] with ω hω
        exact and_congr_right fun _ => hω
      rw [measure_congr e, hi.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton n) hB,
        ← measure_congr hAB]
      gcongr
      exact h n hn
    · simp
  have h3 : ∑' n, P (N ⁻¹' {n}) = 1 := by
    rw [← measure_iUnion (fun m n hmn => ?_) fun n => hN (measurableSet_singleton n)]
    · rw [← measure_univ (μ := P)]
      congr 1
      ext ω
      simp
    · exact Set.disjoint_left.mpr fun ω h1 h2 => hmn (h1.symm.trans h2)
  calc P {ω | ω ∈ A (N ω)} ≤ P {ω | N ω ∉ K} + P (⋃ n, if n ∈ K then N ⁻¹' {n} ∩ A n else ∅) :=
        (measure_mono h1).trans (measure_union_le _ _)
    _ ≤ P {ω | N ω ∉ K} + ∑' n, P (N ⁻¹' {n}) * δ := by
        gcongr
        exact (measure_iUnion_le _).trans (tsum_le_tsum h2)
    _ = P {ω | N ω ∉ K} + δ := by rw [ENNReal.tsum_mul_right, h3, one_mul]

/-- **Convergence in probability at an independent random index** (Lemma EC.25 of Liao and Kroer).
Let [`X n → a` in probability](hyp:hX), where [`X n` is a measurable function of `Y`](hyp:hF), and
let [the indices `N t` be independent of `Y`](hyp:hi) and [exceed every bound with probability
tending to one](hyp:hNt). Then [`X (N t) → a` in probability](goal). -/
theorem tendstoInMeasure_randomIndex [IsProbabilityMeasure P] {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {Y : Ω → T} {X : ℕ → Ω → E} {a : E}
    (hF : ∀ n, ∃ F : T → E, Measurable F ∧ X n =ᵐ[P] F ∘ Y)
    (hX : TendstoInMeasure P X atTop fun _ => a) {N : ℕ → Ω → ℕ} (hN : ∀ t, Measurable (N t))
    (hi : ∀ t, IndepFun (N t) Y P)
    (hNt : ∀ K : ℕ, Tendsto (fun t => P {ω | N t ω ≤ K}) atTop (𝓝 0)) :
    TendstoInMeasure P (fun t ω => X (N t ω) ω) atTop fun _ => a := by
  rw [tendstoInMeasure_iff_dist] at hX ⊢
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  have hδ2 : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
  obtain ⟨K, hK⟩ := eventually_atTop.mp (ENNReal.tendsto_nhds_zero.mp (hX ε hε) (δ / 2) hδ2)
  filter_upwards [ENNReal.tendsto_nhds_zero.mp (hNt K) (δ / 2) hδ2] with t ht
  have h1 := measure_randomIndex_le (hN t) (hi t) (A := fun n => {ω | ε ≤ dist (X n ω) a})
    (K := Set.Ici K) (δ := δ / 2) (fun n => ?_) hK
  · refine h1.trans ((add_le_add ((measure_mono fun ω hω => ?_).trans ht) le_rfl).trans_eq
      (ENNReal.add_halves δ))
    have h3 : ¬ K ≤ N t ω := hω
    exact (not_le.mp h3).le
  · obtain ⟨F, hFm, hFe⟩ := hF n
    refine ⟨F ⁻¹' {y | ε ≤ dist y a}, hFm (isClosed_le continuous_const
      (continuous_id.dist continuous_const)).measurableSet, ?_⟩
    filter_upwards [hFe] with ω hω
    change ε ≤ dist (X n ω) a ↔ ε ≤ dist (F (Y ω)) a
    rw [hω]
    rfl

/-- [A binomial index with success probability `p > 0`](hyp:hp) [exceeds every bound with
probability tending to one](goal). -/
theorem tendsto_binomial_le {p : unitInterval} (hp : 0 < (p : ℝ)) {N : ℕ → Ω → ℕ}
    (hN : ∀ t, HasLaw (N t) (binomial t p) P) (K : ℕ) :
    Tendsto (fun t => P {ω | N t ω ≤ K}) atTop (𝓝 0) := by
  have h1 : ∀ k, Tendsto (fun t => binomial t p {k}) atTop (𝓝 0) := fun k => by
    simp only [binomial_singleton]
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    have hq0 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
    have h2 := (tendsto_pow_const_mul_const_pow_of_lt_one k hq0 (by linarith)).comp
      (tendsto_sub_atTop_nat k)
    -- compare with `(t choose k) (1 - p)^(t - k)`, after shifting `t` by `k`
    rw [← tendsto_add_atTop_iff_nat k]
    have h3 : Tendsto (fun s : ℕ => ((s : ℝ) + k) ^ k * (1 - (p : ℝ)) ^ s) atTop (𝓝 0) := by
      have h4 : Tendsto (fun s : ℕ => (1 + k : ℝ) ^ k * ((s : ℝ) ^ k * (1 - (p : ℝ)) ^ s)) atTop
          (𝓝 0) := by
        simpa using (tendsto_pow_const_mul_const_pow_of_lt_one k hq0 (by linarith)).const_mul
          ((1 + k : ℝ) ^ k)
      refine squeeze_zero' (.of_forall fun s => by positivity) ?_ h4
      filter_upwards [eventually_ge_atTop 1] with s hs
      rw [← mul_assoc, ← mul_pow]
      have hs' : (1 : ℝ) ≤ s := Nat.one_le_cast.mpr hs
      gcongr
      nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    refine squeeze_zero (fun s => binomial_nonneg) (fun s => ?_) h3
    rw [Nat.add_sub_cancel]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq0 _)
    refine (mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ hp.le p.2.2)).trans ?_
    exact_mod_cast Nat.choose_le_pow (s + k) k
  have h2 : ∀ t, P {ω | N t ω ≤ K} = ∑ k ∈ range (K + 1), binomial t p {k} := fun t => by
    have e : {ω | N t ω ≤ K} = N t ⁻¹' (range (K + 1) : Set ℕ) := by
      ext ω; simp
    rw [e, ← Measure.map_apply_of_aemeasurable (hN t).aemeasurable (Finset.measurableSet _),
      (hN t).map_eq, ← sum_measure_singleton]
  simp only [h2]
  simpa using tendsto_finsetSum (range (K + 1)) fun k _ => h1 k

/-! ### Partial sums -/

section Sums

variable [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}

/-- [Chebyshev's inequality for the difference of two partial sums](goal) of [independent](hyp:hind)
[identically distributed](hyp:hid), [centered](hyp:h0), [square-integrable](hyp:hX) terms. -/
theorem measure_abs_sum_sub_sum_ge_le (hX : MemLp (X 0) 2 P) (hind : iIndepFun X P)
    (hid : ∀ k, IdentDistrib (X k) (X 0) P P) (h0 : ∫ ω, X 0 ω ∂P = 0) (m n : ℕ) {c : ℝ}
    (hc : 0 < c) : P {ω | c ≤ |∑ k ∈ range n, X k ω - ∑ k ∈ range m, X k ω|} ≤
      ENNReal.ofReal (|(n : ℝ) - m| * Var[X 0; P] / c ^ 2) := by
  wlog hmn : m ≤ n generalizing m n
  · have := this n m (le_of_not_ge hmn)
    simpa only [abs_sub_comm] using this
  have hL : ∀ k, MemLp (X k) 2 P := fun k => (hid k).symm.memLp_snd hX
  have e : ∀ ω, ∑ k ∈ range n, X k ω - ∑ k ∈ range m, X k ω = (∑ k ∈ Ico m n, X k) ω := fun ω => by
    rw [Finset.sum_apply, Finset.sum_Ico_eq_sub _ hmn]
  have h1 : MemLp (∑ k ∈ Ico m n, X k) 2 P := memLp_finsetSum' _ fun k _ => hL k
  have h2 : ∫ ω, (∑ k ∈ Ico m n, X k) ω ∂P = 0 := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun k _ => (hL k).integrable one_le_two]
    exact sum_eq_zero fun k _ => (hid k).integral_eq.trans h0
  have h3 : Var[∑ k ∈ Ico m n, X k; P] = |(n : ℝ) - m| * Var[X 0; P] := by
    rw [IndepFun.variance_sum (fun k _ => hL k) fun i _ j _ hij => hind.indepFun hij,
      sum_congr rfl fun k _ => (hid k).variance_eq, sum_const, Nat.card_Ico, nsmul_eq_mul,
      Nat.cast_sub hmn, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hmn))]
  have h4 := meas_ge_le_variance_div_sq h1 hc
  rw [h2, h3] at h4
  simpa only [e, sub_zero] using h4

/-- [Normalized partial sums are bounded in probability](goal). -/
theorem boundedInProbability_sum (hX : MemLp (X 0) 2 P) (hind : iIndepFun X P)
    (hid : ∀ k, IdentDistrib (X k) (X 0) P P) (h0 : ∫ ω, X 0 ω ∂P = 0) {m : ℕ → ℕ} {r : ℝ}
    (hm : Tendsto (fun t : ℕ => (m t : ℝ) / t) atTop (𝓝 r)) :
    BoundedInProbability P fun (t : ℕ) ω => (√(t : ℝ))⁻¹ * ∑ k ∈ range (m t), X k ω := by
  intro δ hδ
  have hV := variance_nonneg (X 0) P
  have hr1 : 0 < |r| + 1 := by positivity
  set M := √((|r| + 1) * (Var[X 0; P] + 1) / δ) with hMdef
  have hM : 0 < M := Real.sqrt_pos.mpr (by positivity)
  have hM2 : M ^ 2 = (|r| + 1) * (Var[X 0; P] + 1) / δ := Real.sq_sqrt (by positivity)
  refine ⟨M, hM, ?_⟩
  filter_upwards [hm.eventually_lt_const (by linarith [le_abs_self r] : r < |r| + 1),
    eventually_gt_atTop 0] with t h1 ht
  have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hs : 0 < √(t : ℝ) := Real.sqrt_pos.mpr ht'
  have h2 := measure_abs_sum_sub_sum_ge_le hX hind hid h0 0 (m t) (mul_pos hM hs)
  refine (measure_mono fun ω hω => ?_).trans (h2.trans (ENNReal.ofReal_le_ofReal ?_))
  · rw [Set.mem_ofPred_eq] at hω ⊢
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hs), ← div_eq_inv_mul,
      lt_div_iff₀ hs] at hω
    simpa using hω.le
  · rw [mul_pow, Real.sq_sqrt ht'.le, hM2, Nat.cast_zero, sub_zero, Nat.abs_cast,
      div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ ht'] at h1
    calc (m t : ℝ) * Var[X 0; P] ≤ ((|r| + 1) * t) * (Var[X 0; P] + 1) := by gcongr; linarith
      _ = δ * ((|r| + 1) * (Var[X 0; P] + 1) / δ * t) := by field_simp

/-- **Replacing a random index by a deterministic one.** Let [the terms be independent](hyp:hind),
[identically distributed](hyp:hid), [centered](hyp:h0), and [square integrable](hyp:hX), and let
[the random indices be independent of them](hyp:hi). If [`N t / t`](hyp:hNr) and [`m t / t`](hyp:hm)
have the same limit, then [the partial sums at `N t` and at `m t` differ by `o_P(√t)`](goal). -/
theorem tendstoInMeasure_sum_randomIndex_sub (hX : MemLp (X 0) 2 P) (hind : iIndepFun X P)
    (hid : ∀ k, IdentDistrib (X k) (X 0) P P) (h0 : ∫ ω, X 0 ω ∂P = 0) {Y : Ω → T}
    (hF : ∀ k, ∃ F : T → ℝ, Measurable F ∧ X k = F ∘ Y) {N : ℕ → Ω → ℕ}
    (hN : ∀ t, Measurable (N t)) (hi : ∀ t, IndepFun (N t) Y P) {r : ℝ}
    (hNr : TendstoInMeasure P (fun (t : ℕ) ω => (N t ω : ℝ) / t) atTop fun _ => r) {m : ℕ → ℕ}
    (hm : Tendsto (fun t : ℕ => (m t : ℝ) / t) atTop (𝓝 r)) :
    TendstoInMeasure P (fun (t : ℕ) ω => (√(t : ℝ))⁻¹ *
      (∑ k ∈ range (N t ω), X k ω - ∑ k ∈ range (m t), X k ω)) atTop fun _ => 0 := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  have hδ2 : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
  obtain ⟨d, -, hd0, hdδ⟩ := ENNReal.lt_iff_exists_real_btwn.mp hδ2
  have hd : 0 < d := ENNReal.ofReal_pos.mp hd0
  have hV := variance_nonneg (X 0) P
  set η := d * ε ^ 2 / (Var[X 0; P] + 1) with hη
  have hη0 : 0 < η := by positivity
  have h1 : TendstoInMeasure P (fun (t : ℕ) ω => (N t ω : ℝ) / t - (m t : ℝ) / t) atTop
      fun _ => 0 := by simpa using tendstoInMeasure_sub hNr (tendstoInMeasure_const hm)
  filter_upwards [ENNReal.tendsto_nhds_zero.mp (tendstoInMeasure_iff_dist.mp h1 η hη0) (δ / 2) hδ2,
    eventually_gt_atTop 0] with t h2 ht
  have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hs : 0 < √(t : ℝ) := Real.sqrt_pos.mpr ht'
  have hstep : ∀ n ω, ε ≤ dist ((√(t : ℝ))⁻¹ * (∑ k ∈ range n, X k ω - ∑ k ∈ range (m t), X k ω)) 0
      ↔ ε * √(t : ℝ) ≤ |∑ k ∈ range n, X k ω - ∑ k ∈ range (m t), X k ω| := fun n ω => by
    rw [dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hs), ← div_eq_inv_mul,
      le_div_iff₀ hs]
  have key := measure_randomIndex_le (hN t) (hi t) (δ := δ / 2)
    (A := fun n => {ω | ε ≤ dist ((√(t : ℝ))⁻¹ *
      (∑ k ∈ range n, X k ω - ∑ k ∈ range (m t), X k ω)) 0})
    (K := {n | |(n : ℝ) / t - (m t : ℝ) / t| < η}) (fun n => ?_) fun n hn => ?_
  · refine key.trans ((add_le_add ((measure_mono fun ω hω => ?_).trans h2) le_rfl).trans_eq
      (ENNReal.add_halves δ))
    rw [Set.mem_ofPred_eq, dist_zero_right, Real.norm_eq_abs]
    exact not_lt.mp hω
  · choose F hFm hFe using hF
    refine ⟨{y | ε ≤ dist ((√(t : ℝ))⁻¹ * (∑ k ∈ range n, F k y - ∑ k ∈ range (m t), F k y)) 0},
      measurableSet_le measurable_const (Measurable.dist (by fun_prop) measurable_const), ?_⟩
    refine .of_eq ?_
    ext ω
    simp only [hFe]
    rfl
  · simp only [hstep]
    refine (measure_abs_sum_sub_sum_ge_le hX hind hid h0 (m t) n (mul_pos hε hs)).trans
      ((ENNReal.ofReal_le_ofReal ?_).trans hdδ.le)
    have h3 : |(n : ℝ) - m t| < η * t := by
      have : |(n : ℝ) / t - (m t : ℝ) / t| < η := hn
      rwa [← sub_div, abs_div, abs_of_pos ht', div_lt_iff₀ ht'] at this
    rw [mul_pow, Real.sq_sqrt ht'.le, div_le_iff₀ (by positivity)]
    calc |(n : ℝ) - m t| * Var[X 0; P] ≤ (η * t) * (Var[X 0; P] + 1) := by gcongr; linarith
      _ = d * (ε ^ 2 * t) := by rw [hη]; field_simp

end Sums

/-- **Lemma EC.25 of Liao and Kroer.** Let [`X n → a` in probability](hyp:hX), and let [the
binomial index `N t` with `t` trials and success probability `p > 0`](hyp:hp,hN) be [independent of
the sequence](hyp:hi). Then [`X (N t) → a` in probability](goal). -/
theorem tendstoInMeasure_binomialIndex [IsProbabilityMeasure P] {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {X : ℕ → Ω → E} {a : E}
    (hX : TendstoInMeasure P X atTop fun _ => a)
    {p : unitInterval} (hp : 0 < (p : ℝ)) {N : ℕ → Ω → ℕ} (hNm : ∀ t, Measurable (N t))
    (hN : ∀ t, HasLaw (N t) (binomial t p) P) (hi : ∀ t, IndepFun (N t) (fun ω n => X n ω) P) :
    TendstoInMeasure P (fun t ω => X (N t ω) ω) atTop fun _ => a :=
  tendstoInMeasure_randomIndex (Y := fun ω n => X n ω)
    (fun n => ⟨fun y => y n, measurable_pi_apply n, .rfl⟩) hX hNm hi (tendsto_binomial_le hp hN)

end ExperimentLib.Statistics.Asymptotics
