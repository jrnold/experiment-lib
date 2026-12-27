module

public import ExperimentLib.Economics.Market.DualSmoothness
public import ExperimentLib.Economics.Market.SampleLimit
public import ExperimentLib.Statistics.Asymptotics.InProbability

/-!
# Averages of subgradients at estimated multipliers

The utilities `x i v i` of a sampled market are subgradients of the highest bid at the estimated
multipliers `β^γ`, with ties split in some way that depends on the sample. Their first and second
moments still converge to those of the gradient at `β`, when almost no item is tied at `β`: a
subgradient at `β^γ` equals the gradient at `β` for every item whose bid gap at `β` exceeds
`2 V ‖β^γ - β‖`, so only a vanishing share of items matters.

## Main results

* `tendstoInMeasure_nearTies`: the share of items nearly tied at `β` vanishes.
* `tendstoInMeasure_average_of_untied`: averages of quantities that agree off nearly tied items.
* `tendstoInMeasure_average_subgradient`: first moments.
* `tendstoInMeasure_average_subgradient_mul`: second moments.

## References

* [liao2024statistical] Liao and Kroer, "Statistical Inference and A/B Testing in Fisher Markets
  and Paced Auctions" (arXiv:2406.15522), Lemma EC.6.
-/

open ExperimentLib.Statistics.Asymptotics Finset MeasureTheory ProbabilityTheory Filter Topology

@[expose] public section

namespace ExperimentLib.Economics

variable {ι Θ Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Θ] [MeasurableSpace Ω]
  {μ : Measure Θ} {P : Measure Ω} {v : ι → Θ → ℝ} {V : ℝ} {β : ι → ℝ}
  {θ : ℕ → Ω → Θ}

/-- Items that [are worth something to somebody and have bid gap at most `r` at `β`](goal). -/
def nearTies (v : ι → Θ → ℝ) (β : ι → ℝ) (r : ℝ) : Set Θ :=
  {ξ | (v · ξ) ≠ 0 ∧ bidGap β (v · ξ) ≤ r}

theorem measurableSet_nearTies (hv : IsBoundedValuation v V) (β : ι → ℝ) (r : ℝ) :
    MeasurableSet (nearTies v β r) := by
  have : Measurable fun ξ => (v · ξ) := .of_eval hv.measurable
  exact (this (measurableSet_singleton _).compl).inter
    (measurableSet_le (measurable_bidGap hv β) measurable_const)

/-- When [almost no item is tied at `β`](hyp:h0), [few items are nearly tied](goal). -/
theorem exists_measureReal_nearTies_lt [IsFiniteMeasure μ] (hv : IsBoundedValuation v V)
    (h0 : ∀ᵐ ξ ∂μ, (v · ξ) ≠ 0 → 0 < bidGap β (v · ξ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, μ.real (nearTies v β r) < ε := by
  have hmono : Antitone fun n : ℕ => nearTies v β (1 / ((n : ℝ) + 1)) := fun m n hmn ξ hξ =>
    ⟨hξ.1, hξ.2.trans (Nat.one_div_le_one_div hmn)⟩
  have hI : μ (⋂ n : ℕ, nearTies v β (1 / ((n : ℝ) + 1))) = 0 := by
    refine measure_mono_null (fun ξ hξ => ?_) (ae_iff.mp h0)
    rw [Set.mem_iInter] at hξ
    rw [Set.mem_ofPred_eq]
    push Not
    exact ⟨(hξ 0).1, ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat fun n => (hξ n).2⟩
  have ht := tendsto_measure_iInter_atTop (μ := μ)
    (fun n => (measurableSet_nearTies hv β _).nullMeasurableSet) hmono ⟨0, measure_ne_top _ _⟩
  rw [hI] at ht
  have ht' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  obtain ⟨n, hn⟩ := (ht'.eventually_lt_const (by simpa using hε)).exists
  exact ⟨1 / ((n : ℝ) + 1), by positivity, hn⟩

open Classical in
/-- The [share of the first `t` items that are nearly tied at `β`](goal), up to `2 V ‖β' - β‖`. -/
noncomputable def nearTieShare (v : ι → Θ → ℝ) (V : ℝ) (β β' : ι → ℝ) {t : ℕ} (s : Fin t → Θ) :
    ℝ := (t : ℝ)⁻¹ * ∑ τ, if s τ ∈ nearTies v β (2 * V * ‖β' - β‖) then 1 else 0

omit [MeasurableSpace Θ] in
theorem nearTieShare_nonneg (β' : ι → ℝ) {t : ℕ} (s : Fin t → Θ) :
    0 ≤ nearTieShare v V β β' s :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ => by split_ifs <;> norm_num)

/-- **Nearly tied items are rare.** For [independent items](hyp:hθ), [multipliers that converge to
`β` in probability](hyp:hβ), and [almost no item tied at `β`](hyp:h0), [the share of items nearly
tied at `β` tends to zero in probability](goal). -/
theorem tendstoInMeasure_nearTies (hθ : IsIIDSample P μ θ) (hv : IsBoundedValuation v V)
    (h0 : ∀ᵐ ξ ∂μ, (v · ξ) ≠ 0 → 0 < bidGap β (v · ξ)) {β' : ℕ → Ω → ι → ℝ}
    (hβ : TendstoInMeasure P β' atTop fun _ => β) :
    TendstoInMeasure P (fun t ω => nearTieShare v V β (β' t ω) fun τ : Fin t => θ τ ω) atTop
      fun _ => 0 := by
  classical
  have := hθ.isProbabilityMeasure
  have := hθ.isProbabilityMeasure'
  have hV : 0 ≤ V := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    obtain ⟨ξ⟩ := nonempty_of_isProbabilityMeasure μ
    exact (hv.nonneg i ξ).trans (hv.le i ξ)
  rw [tendstoInMeasure_iff_dist] at hβ ⊢
  intro ε hε
  obtain ⟨r, hr, hμr⟩ := exists_measureReal_nearTies_lt hv h0 (half_pos hε)
  set g : Θ → ℝ := (nearTies v β r).indicator 1 with hg
  have hgi : Integrable g μ :=
    (integrable_const (1 : ℝ)).indicator (measurableSet_nearTies hv β r)
  have hgm : ∫ ξ, g ξ ∂μ = μ.real (nearTies v β r) :=
    integral_indicator_one (measurableSet_nearTies hv β r)
  have h1 : TendstoInMeasure P (fun (t : ℕ) ω => (t : ℝ)⁻¹ * ∑ τ : Fin t, g (θ τ ω)) atTop
      fun _ => ∫ ξ, g ξ ∂μ := by
    refine tendstoInMeasure_of_tendsto_ae (fun t => ?_) (hθ.ae_tendsto_average hgi)
    exact ((hθ.first t).measurable_average
      (measurable_one.indicator (measurableSet_nearTies hv β r))).aestronglyMeasurable
  rw [tendstoInMeasure_iff_dist] at h1
  have h2 := (h1 (ε / 2) (half_pos hε)).add (hβ (r / (2 * V + 1)) (by positivity))
  rw [add_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => bot_le)
    fun t => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  by_contra hcon
  rw [Set.mem_union, not_or, Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_le, not_le] at hcon
  obtain ⟨k1, k2⟩ := hcon
  rw [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, abs_of_nonneg (nearTieShare_nonneg _ _)] at hω
  have k3 : 2 * V * ‖β' t ω - β‖ ≤ r := by
    rw [dist_eq_norm, lt_div_iff₀ (by positivity)] at k2
    nlinarith [norm_nonneg (β' t ω - β)]
  have k4 : nearTieShare v V β (β' t ω) (fun τ : Fin t => θ τ ω) ≤
      (t : ℝ)⁻¹ * ∑ τ : Fin t, g (θ τ ω) := by
    unfold nearTieShare
    gcongr with τ _
    by_cases hm : θ τ ω ∈ nearTies v β (2 * V * ‖β' t ω - β‖)
    · have : θ τ ω ∈ nearTies v β r := ⟨hm.1, hm.2.trans k3⟩
      simp [hg, hm, this]
    · rw [ite_eq_right hm]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  rw [Real.dist_eq, hgm, abs_lt] at k1
  linarith [k1.2]

/-- A subgradient at `β'` and the gradient at `β` [differ by at most `2 V`, and only at nearly tied
items](goal). -/
theorem abs_sub_topBidGrad_le (hv : IsBoundedValuation v V) {β' g : ι → ℝ}
    {ξ : Θ} (hg : IsTopBidSubgradient β' (v · ξ) g) (i : ι) :
    open Classical in |g i - topBidGrad β (v · ξ) i| ≤
      2 * V * if ξ ∈ nearTies v β (2 * V * ‖β' - β‖) then 1 else 0 := by
  classical
  have hw := fun i => hv.nonneg i ξ
  have hV := fun i => hv.le i ξ
  refine (single_le_sum (f := fun i => |g i - topBidGrad β (v · ξ) i|)
    (fun _ _ => abs_nonneg _) (mem_univ i)).trans ?_
  by_cases h0 : (v · ξ) = 0
  · have h1 := hg.nonneg_and_sum_le (V := 0) hw fun i => (congrFun h0 i).le
    have h2 : ∀ k, g k = 0 := fun k =>
      le_antisymm ((single_le_sum (fun j _ => h1.1 j) (mem_univ k)).trans h1.2) (h1.1 k)
    have h3 : ∀ k, topBidGrad β (v · ξ) k = 0 := fun k => by
      unfold topBidGrad; split_ifs
      · exact congrFun h0 k
      · rfl
    simp only [h2, h3, sub_zero, abs_zero, sum_const_zero]
    have := (hw i).trans (hV i)
    split_ifs <;> linarith
  · refine (hg.sum_abs_sub_topBidGrad_le hw hV).trans_eq ?_
    simp [nearTies, h0]

/-- **Averages over almost untied items.** Let [items be independent draws](hyp:hθ), [almost no item
be tied at `β`](hyp:h0), and [multipliers `β^γ` converge to `β` in probability](hyp:hβ'). If [the
sampled quantity `a t ω τ` is within `C` of `h (θ τ)` for every item, and equal to it unless the
item is nearly tied](hyp:ha), then [the averages of `a` converge in probability to the mean of
`h`](goal). -/
theorem tendstoInMeasure_average_of_untied (hθ : IsIIDSample P μ θ)
    (hv : IsBoundedValuation v V) (h0 : ∀ᵐ ξ ∂μ, (v · ξ) ≠ 0 → 0 < bidGap β (v · ξ))
    {β' : ℕ → Ω → ι → ℝ} (hβ' : TendstoInMeasure P β' atTop fun _ => β) {h : Θ → ℝ}
    (hm : Measurable h) (hi : Integrable h μ) {C : ℝ} {a : (t : ℕ) → Ω → Fin t → ℝ}
    (ha : open Classical in ∀ t, ∀ᵐ ω ∂P, ∀ τ : Fin t, |a t ω τ - h (θ τ ω)| ≤
      C * if θ τ ω ∈ nearTies v β (2 * V * ‖β' t ω - β‖) then 1 else 0) :
    TendstoInMeasure P (fun (t : ℕ) ω => (t : ℝ)⁻¹ * ∑ τ, a t ω τ) atTop fun _ => ∫ ξ, h ξ ∂μ := by
  classical
  have := hθ.isProbabilityMeasure
  have h1 : TendstoInMeasure P (fun (t : ℕ) ω => (t : ℝ)⁻¹ * ∑ τ : Fin t, h (θ τ ω)) atTop
      fun _ => ∫ ξ, h ξ ∂μ := by
    refine tendstoInMeasure_of_tendsto_ae (fun t => ?_) (hθ.ae_tendsto_average hi)
    exact ((hθ.first t).measurable_average hm).aestronglyMeasurable
  refine tendstoInMeasure_of_dist_le h1
    (tendstoInMeasure_const_mul_zero (tendstoInMeasure_nearTies hθ hv h0 hβ') C) fun t => ?_
  filter_upwards [ha t] with ω hω
  rw [Real.dist_eq, ← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
  calc _ ≤ (t : ℝ)⁻¹ * ∑ τ : Fin t, C *
        if θ τ ω ∈ nearTies v β (2 * V * ‖β' t ω - β‖) then 1 else 0 := by
        gcongr
        exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun τ _ => hω τ)
    _ = _ := by rw [← mul_sum, nearTieShare]; ring

/-- **Lemma EC.6 of Liao and Kroer, first moments.** Let [items be independent draws](hyp:hθ),
[almost no item be tied at `β`](hyp:h0), [multipliers `β^γ` converge to `β` in
probability](hyp:hβ'), and [`g t ω τ` be any subgradient of the highest bid for item `τ` at
`β^γ`](hyp:hg). Then [the average of `g` converges in probability to the mean gradient at
`β`](goal). -/
theorem tendstoInMeasure_average_subgradient (hθ : IsIIDSample P μ θ)
    (hv : IsBoundedValuation v V) (h0 : ∀ᵐ ξ ∂μ, (v · ξ) ≠ 0 → 0 < bidGap β (v · ξ))
    {β' : ℕ → Ω → ι → ℝ} (hβ' : TendstoInMeasure P β' atTop fun _ => β)
    {g : (t : ℕ) → Ω → Fin t → ι → ℝ}
    (hg : ∀ t, ∀ᵐ ω ∂P, ∀ τ : Fin t, IsTopBidSubgradient (β' t ω) (v · (θ τ ω)) (g t ω τ))
    (i : ι) :
    TendstoInMeasure P (fun (t : ℕ) ω => (t : ℝ)⁻¹ * ∑ τ, g t ω τ i) atTop
      fun _ => ∫ ξ, topBidGrad β (v · ξ) i ∂μ := by
  have := hθ.isProbabilityMeasure'
  exact tendstoInMeasure_average_of_untied hθ hv h0 hβ' (measurable_topBidGrad hv β i)
    (integrable_topBidGrad hv β i) fun t => (hg t).mono fun ω hω τ =>
      abs_sub_topBidGrad_le hv (hω τ) i

/-- **Lemma EC.6 of Liao and Kroer, second moments.** Under the hypotheses of
`tendstoInMeasure_average_subgradient`, [the averages of the products `g i g k` converge in
probability to the second moments of the gradient at `β`](goal). -/
theorem tendstoInMeasure_average_subgradient_mul (hθ : IsIIDSample P μ θ)
    (hv : IsBoundedValuation v V) (h0 : ∀ᵐ ξ ∂μ, (v · ξ) ≠ 0 → 0 < bidGap β (v · ξ))
    {β' : ℕ → Ω → ι → ℝ} (hβ' : TendstoInMeasure P β' atTop fun _ => β)
    {g : (t : ℕ) → Ω → Fin t → ι → ℝ}
    (hg : ∀ t, ∀ᵐ ω ∂P, ∀ τ : Fin t, IsTopBidSubgradient (β' t ω) (v · (θ τ ω)) (g t ω τ))
    (i k : ι) :
    TendstoInMeasure P (fun (t : ℕ) ω => (t : ℝ)⁻¹ * ∑ τ, g t ω τ i * g t ω τ k) atTop
      fun _ => ∫ ξ, topBidGrad β (v · ξ) i * topBidGrad β (v · ξ) k ∂μ := by
  classical
  have := hθ.isProbabilityMeasure'
  refine tendstoInMeasure_average_of_untied hθ hv h0 hβ' (C := 4 * V ^ 2)
    (h := fun ξ => topBidGrad β (v · ξ) i * topBidGrad β (v · ξ) k)
    ((measurable_topBidGrad hv β i).mul (measurable_topBidGrad hv β k))
    ((integrable_topBidGrad hv β i).mul_bdd (c := V)
      (measurable_topBidGrad hv β k).aestronglyMeasurable
      (.of_forall fun ξ => abs_topBidGrad_le hv β k ξ)) fun t => (hg t).mono fun ω hω τ => ?_
  have a1 := abs_sub_topBidGrad_le (β := β) hv (hω τ) i
  have a2 := abs_sub_topBidGrad_le (β := β) hv (hω τ) k
  have a3 : |topBidGrad β (v · (θ τ ω)) k| ≤ V := abs_topBidGrad_le hv β k (θ τ ω)
  have a4 : |g t ω τ i| ≤ V := by
    have h1 := (hω τ).nonneg_and_sum_le (fun j => hv.nonneg j (θ τ ω)) fun j => hv.le j (θ τ ω)
    rw [abs_of_nonneg (h1.1 i)]
    exact (single_le_sum (fun j _ => h1.1 j) (mem_univ i)).trans h1.2
  have hV : 0 ≤ V := (abs_nonneg _).trans a4
  set I : ℝ := if θ τ ω ∈ nearTies v β (2 * V * ‖β' t ω - β‖) then 1 else 0
  have hI : 0 ≤ I := by unfold I; split_ifs <;> norm_num
  calc _ = |g t ω τ i * (g t ω τ k - topBidGrad β (v · (θ τ ω)) k) +
        (g t ω τ i - topBidGrad β (v · (θ τ ω)) i) * topBidGrad β (v · (θ τ ω)) k| := by
        congr 1; ring
    _ ≤ |g t ω τ i| * |g t ω τ k - topBidGrad β (v · (θ τ ω)) k| +
        |g t ω τ i - topBidGrad β (v · (θ τ ω)) i| * |topBidGrad β (v · (θ τ ω)) k| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ V * (2 * V * I) + 2 * V * I * V := by gcongr
    _ = _ := by ring

end ExperimentLib.Economics
