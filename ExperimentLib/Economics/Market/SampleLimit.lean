module

public import ExperimentLib.Economics.Market.SampleRate
public import ExperimentLib.Optimization.ApproximateMinimizers
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.StrongLaw

/-!
# Strong consistency of sampled market equilibria

Items are drawn independently from the supply `μ`. As the number of items grows, the average of the
highest bid converges to its mean at every multiplier vector at once, almost surely, because it is
Lipschitz in the multipliers. Equilibrium multipliers minimize a dual objective built from that
average, so they converge too. No smoothness is needed.

The number of items may depend on an index other than itself: the results allow any sample sizes `T
k` that tend to infinity, which covers subsequences and random sample sizes.

## Main results

* `IsIIDSample.ae_tendsto_average`: the strong law of large numbers for a sampled market.
* `IsIIDSample.ae_tendsto_meanTopBid`: convergence of the mean highest bid, for all convergent
  sequences of multipliers simultaneously.
* `tendsto_of_dualObjective_le`: approximate minimizers in a compact set converge.
* `mem_approxMin_of_tendsto`: limits of approximate minimizers are approximate minimizers.
* `IsLimitFPPE.ae_tendsto`: the multipliers and revenue of sampled pacing markets converge.

## References

* [liao2024statistical] Liao and Kroer, "Statistical Inference and A/B Testing in Fisher Markets
  and Paced Auctions" (arXiv:2406.15522), Theorems 1, 8, and EC.4.
-/

open Finset MeasureTheory ProbabilityTheory Filter Topology

@[expose] public section

namespace ExperimentLib.Economics

variable {ι Θ Ω α : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω]
  {μ : Measure Θ} {P : Measure Ω} {v : ι → Θ → ℝ} {V : ℝ} {b β : ι → ℝ} {x : ι → Θ → ℝ}
  {θ : ℕ → Ω → Θ} {l : Filter α} {T : α → ℕ}

/-- [The first `t` items of a sequence](goal). -/
def firstItems (s : ℕ → Θ) (t : ℕ) : Fin t → Θ := fun τ => s τ

/-- The first `t` items of an independent sequence are an independent sample. -/
theorem IsIIDSample.first (h : IsIIDSample P μ θ) (t : ℕ) :
    IsIIDSample P μ fun (τ : Fin t) ω => θ τ ω := h.comp Fin.val_injective

/-- [The coordinates of an infinite product are an independent sequence of items](goal). -/
theorem isIIDSample_infinitePi [IsProbabilityMeasure μ] :
    IsIIDSample (Measure.infinitePi fun _ : ℕ => μ) μ fun τ (s : ℕ → Θ) => s τ where
  measurable τ := measurable_pi_apply τ
  indep := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop), Measure.map_id']
    congr
    funext τ
    exact ((measurePreserving_eval_infinitePi (fun _ : ℕ => μ) τ).map_eq).symm
  law τ := (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) τ).map_eq

/-- [A sample on one probability space is a sample on another that maps onto it](goal). -/
theorem IsIIDSample.comp_measurePreserving {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
    (h : IsIIDSample P μ θ) {f : Ω' → Ω} (hf : MeasurePreserving f Q P) :
    IsIIDSample Q μ fun τ ω => θ τ (f ω) := by
  have := h.isProbabilityMeasure
  have : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff hf.measurable.aemeasurable).mp (by rwa [hf.map_eq])
  have hl : ∀ τ, Q.map (fun ω => θ τ (f ω)) = P.map (θ τ) := fun τ => by
    rw [← hf.map_eq, Measure.map_map (h.measurable τ) hf.measurable]; rfl
  refine ⟨fun τ => (h.measurable τ).comp hf.measurable, ?_, fun τ => (hl τ).trans (h.law τ)⟩
  have hm : ∀ τ, Measurable fun ω => θ τ (f ω) := fun τ => (h.measurable τ).comp hf.measurable
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map hm]
  simp only [hl]
  rw [← h.indep.map_fun_eq_infinitePi_map h.measurable, ← hf.map_eq,
    Measure.map_map (.of_eval h.measurable) hf.measurable]
  rfl

/-- **Strong law of large numbers.** For [independent items](hyp:h) and [an integrable
function](hyp:hg), [sample averages converge to the mean almost surely](goal). -/
theorem IsIIDSample.ae_tendsto_average (h : IsIIDSample P μ θ) {g : Θ → ℝ} (hg : Integrable g μ) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℕ => (t : ℝ)⁻¹ * ∑ τ : Fin t, g (θ τ ω)) atTop
      (𝓝 (∫ ξ, g ξ ∂μ)) := by
  have hgm : ∀ τ, AEStronglyMeasurable g (P.map (θ τ)) := fun τ => by
    rw [h.law τ]; exact hg.aestronglyMeasurable
  have hi : Integrable (fun ω => g (θ 0 ω)) P := by
    have : Integrable g (P.map (θ 0)) := by rwa [h.law 0]
    exact this.comp_aemeasurable (h.measurable 0).aemeasurable
  have hid : ∀ τ, IdentDistrib (θ τ) (θ 0) P P := fun τ =>
    ⟨(h.measurable τ).aemeasurable, (h.measurable 0).aemeasurable, by rw [h.law, h.law]⟩
  have key := strong_law_ae_real (fun τ ω => g (θ τ ω)) hi
    (fun σ τ hst => (h.indep.comp₀ (fun _ => g) (fun τ => (h.measurable τ).aemeasurable)
      fun τ => (hgm τ).aemeasurable).indepFun hst)
    fun τ => (hid τ).comp_of_aemeasurable (hgm τ).aemeasurable
  have he : ∫ ω, g (θ 0 ω) ∂P = ∫ ξ, g ξ ∂μ := by
    rw [← integral_map (h.measurable 0).aemeasurable (hgm 0), h.law 0]
  filter_upwards [key] with ω hω
  rw [he] at hω
  refine hω.congr fun t => ?_
  rw [div_eq_inv_mul, Fin.sum_univ_eq_sum_range fun τ => g (θ τ ω)]

variable [Fintype ι] [Nonempty ι]

/-- [Along the items `s`, average highest bids converge to their means, for all convergent
sequences of multipliers and all sample sizes that tend to infinity](goal). -/
def IsTypicalSequence (μ : Measure Θ) (v : ι → Θ → ℝ) (s : ℕ → Θ) : Prop :=
  ∀ z : ι → ℝ, Tendsto (fun t => meanTopBid (sampleSupply t) (sampleValue v (firstItems s t)) z)
    atTop (𝓝 (meanTopBid μ v z))

/-- [Almost every sequence of independent items is typical](goal): the strong law at a dense
sequence of multipliers and Lipschitz continuity give the limit at all multipliers. -/
theorem IsIIDSample.ae_isTypicalSequence (h : IsIIDSample P μ θ) (hv : IsBoundedValuation v V) :
    ∀ᵐ ω ∂P, IsTypicalSequence μ v (θ · ω) := by
  have := h.isProbabilityMeasure'
  let d := TopologicalSpace.denseSeq (ι → ℝ)
  have hV : 0 ≤ V := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    obtain ⟨ξ⟩ := nonempty_of_isProbabilityMeasure μ
    exact (hv.nonneg i ξ).trans (hv.le i ξ)
  filter_upwards [ae_all_iff.mpr fun n => h.ae_tendsto_average (integrable_topBid hv (d n))]
    with ω hω z
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq (ι → ℝ)).exists_dist_lt z
    (show 0 < ε / (3 * (V + 1)) by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hω n) (ε / 3) (by positivity)
  refine ⟨N + 1, fun t ht => ?_⟩
  have : NeZero t := ⟨by omega⟩
  have h1 := hN t (by omega)
  have h2 := abs_meanTopBid_sub_le (μ := sampleSupply t) (hv.sample (firstItems (θ · ω) t))
    (d n) z
  have h3 := abs_meanTopBid_sub_le (μ := μ) hv (d n) z
  rw [dist_eq_norm] at hn
  have h4 : V * ‖z - d n‖ < ε / 3 := by
    calc _ ≤ (V + 1) * ‖z - d n‖ := by gcongr; linarith
      _ < (V + 1) * (ε / (3 * (V + 1))) := by gcongr
      _ = ε / 3 := by field_simp
  rw [Real.dist_eq] at h1 ⊢
  rw [meanTopBid_sample (β := d n)] at h2
  change |_ - meanTopBid μ v (d n)| < _ at h1
  simp only [firstItems] at h2 ⊢
  rw [abs_lt] at h1 ⊢
  rw [abs_le] at h2 h3
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- For [a typical sequence](hyp:hs), [sample sizes that tend to infinity](hyp:hT), and [convergent
multipliers](hyp:hy), [the mean highest bids converge](goal). -/
theorem IsTypicalSequence.tendsto_meanTopBid [IsProbabilityMeasure μ]
    (hv : IsBoundedValuation v V) {s : ℕ → Θ} (hs : IsTypicalSequence μ v s)
    (hT : Tendsto T l atTop) {y : α → ι → ℝ} {z : ι → ℝ} (hy : Tendsto y l (𝓝 z)) :
    Tendsto (fun a => meanTopBid (sampleSupply (T a)) (sampleValue v (firstItems s (T a))) (y a)) l
      (𝓝 (meanTopBid μ v z)) := by
  have h1 := (hs z).comp hT
  have h2 : Tendsto (fun a => V * ‖y a - z‖) l (𝓝 0) := by
    have := (tendsto_iff_norm_sub_tendsto_zero.mp hy).const_mul V
    rwa [mul_zero] at this
  have h3 : Tendsto (fun a => meanTopBid (sampleSupply (T a)) (sampleValue v (firstItems s (T a)))
      (y a) - meanTopBid (sampleSupply (T a)) (sampleValue v (firstItems s (T a))) z) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [hT.eventually (eventually_gt_atTop 0)] with a ha
    have : NeZero (T a) := ⟨ha.ne'⟩
    exact abs_meanTopBid_sub_le (hv.sample _) z (y a)
  simpa using h3.add h1

/-- Under the same hypotheses, and [a positive limit](hyp:hz), [the dual objectives
converge](goal). -/
theorem IsTypicalSequence.tendsto_dualObjective [IsProbabilityMeasure μ]
    (hv : IsBoundedValuation v V) {s : ℕ → Θ} (hs : IsTypicalSequence μ v s)
    (hT : Tendsto T l atTop) {y : α → ι → ℝ} {z : ι → ℝ} (hy : Tendsto y l (𝓝 z))
    (hz : ∀ i, 0 < z i) :
    Tendsto (fun a => dualObjective (sampleSupply (T a)) (sampleValue v (firstItems s (T a))) b
      (y a)) l (𝓝 (dualObjective μ v b z)) :=
  (hs.tendsto_meanTopBid hv hT hy).sub <| tendsto_finsetSum _ fun i _ =>
    ((tendsto_pi_nhds.mp hy i).log (hz i).ne').const_mul (b i)

/-- **Approximate minimizers in a compact set converge.** Let [`K` be a compact set of positive
multipliers](hyp:hK,hK0) on which [`β` is the only minimizer of `H`](hyp:hmin). If [`y a ∈
K`](hyp:hyK) has [`H_t(y a) ≤ H_t(β) + e a`](hyp:hle) with [`e a → 0`](hyp:he), then [`y a →
β`](goal). -/
theorem IsTypicalSequence.tendsto_of_dualObjective_le [IsProbabilityMeasure μ]
    (hv : IsBoundedValuation v V) {s : ℕ → Θ} (hs : IsTypicalSequence μ v s)
    (hT : Tendsto T l atTop) {K : Set (ι → ℝ)} (hK : IsCompact K) (hK0 : ∀ z ∈ K, ∀ i, 0 < z i)
    (hβ : ∀ i, 0 < β i)
    (hmin : ∀ z ∈ K, dualObjective μ v b z ≤ dualObjective μ v b β → z = β) {y : α → ι → ℝ}
    {e : α → ℝ} (he : Tendsto e l (𝓝 0)) (hyK : ∀ᶠ a in l, y a ∈ K)
    (hle : ∀ᶠ a in l, dualObjective (sampleSupply (T a)) (sampleValue v (firstItems s (T a))) b
      (y a) ≤ dualObjective (sampleSupply (T a)) (sampleValue v (firstItems s (T a))) b β + e a) :
    Tendsto y l (𝓝 β) := by
  rw [tendsto_iff_ultrafilter]
  intro U hU
  obtain ⟨z, hz, hyz⟩ := hK.ultrafilter_le_nhds (U.map y) (le_principal_iff.mpr (hU hyK))
  have hyz' : Tendsto y U (𝓝 z) := hyz
  have h1 := hs.tendsto_dualObjective (b := b) hv (hT.mono_left hU) hyz' (hK0 z hz)
  have h2 := (hs.tendsto_dualObjective (b := b) hv (hT.mono_left hU)
    (tendsto_const_nhds (x := β)) hβ).add (he.mono_left hU)
  rw [add_zero] at h2
  rwa [hmin z hz (le_of_tendsto_of_tendsto h1 h2 (hU hle))] at hyz'

/-- **Limits of approximate minimizers.** For [positive budgets](hyp:hb), if [`y a` is an
`e a`-minimizer of `H_t` over the positive orthant](hyp:hy), [`y a → z`](hyp:hyz), and [`e a →
ε`](hyp:he), then [`z` is an `ε`-minimizer of `H`](goal). In particular `z` is positive: `H_t`
grows without bound at the boundary. -/
theorem IsTypicalSequence.mem_approxMin_of_tendsto [IsProbabilityMeasure μ] [l.NeBot]
    (hv : IsBoundedValuation v V) (hb : ∀ i, 0 < b i) {s : ℕ → Θ} (hs : IsTypicalSequence μ v s)
    (hT : Tendsto T l atTop) {y : α → ι → ℝ} {z : ι → ℝ} {e : α → ℝ} {ε : ℝ}
    (he : Tendsto e l (𝓝 ε)) (hy : ∀ᶠ a in l, y a ∈ Optimization.approxMin
      (dualObjective (sampleSupply (T a)) (sampleValue v (firstItems s (T a))) b)
      {β | ∀ i, 0 < β i} (e a)) (hyz : Tendsto y l (𝓝 z)) :
    z ∈ Optimization.approxMin (dualObjective μ v b) {β | ∀ i, 0 < β i} ε := by
  classical
  have hyi := tendsto_pi_nhds.mp hyz
  have hz : ∀ i, 0 < z i := by
    intro i
    have h0 : 0 ≤ z i := ge_of_tendsto (hyi i) (hy.mono fun a ha => (ha.1 i).le)
    refine h0.lt_of_ne' fun hzi => ?_
    -- otherwise `b i log (y i)` tends to `-∞`
    have h1 : Tendsto (fun a => b i * Real.log (y a i)) l atBot := by
      refine Tendsto.const_mul_atBot (hb i) (Real.tendsto_log_nhdsGT_zero.comp ?_)
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, hy.mono fun a ha => ha.1 i⟩
      simpa [hzi] using hyi i
    have h2 : Tendsto (fun a => ∑ j ∈ univ.erase i, b j * (y a j - 1)) l
        (𝓝 (∑ j ∈ univ.erase i, b j * (z j - 1))) :=
      tendsto_finsetSum _ fun j _ => ((hyi j).sub_const 1).const_mul (b j)
    have h3 := h1.atBot_add h2
    have h4 := (hs.tendsto_dualObjective (b := b) hv hT
      (tendsto_const_nhds (x := (1 : ι → ℝ))) fun _ => one_pos).add he
    have h5 := (h4.neg.eventually_const_lt (lt_add_one _ |> neg_lt_neg)).and
      ((h3.eventually_lt_atBot (-(dualObjective μ v b 1 + ε + 1))).and hy)
    obtain ⟨a, k1, k2, k3⟩ := h5.exists
    have k4 := k3.2 1 fun _ => one_pos
    have k5 : ∑ j, b j * Real.log (y a j) ≤
        b i * Real.log (y a i) + ∑ j ∈ univ.erase i, b j * (y a j - 1) := by
      rw [← add_sum_erase _ _ (mem_univ i)]
      gcongr with j _
      · exact (hb j).le
      · exact Real.log_le_sub_one_of_pos (k3.1 j)
    have k6 : 0 ≤ meanTopBid (sampleSupply (T a)) (sampleValue v (firstItems s (T a))) (y a) :=
      integral_nonneg fun τ => topBid_nonneg (fun i => (k3.1 i).le) fun i => hv.nonneg i _
    have k7 : dualObjective (sampleSupply (T a)) (sampleValue v (firstItems s (T a))) b (y a) =
      meanTopBid (sampleSupply (T a)) (sampleValue v (firstItems s (T a))) (y a) -
        ∑ j, b j * Real.log (y a j) := rfl
    linarith
  exact ⟨hz, fun w hw => le_of_tendsto_of_tendsto (hs.tendsto_dualObjective hv hT hyz hz)
    ((hs.tendsto_dualObjective hv hT tendsto_const_nhds hw).add he)
      (hy.mono fun a ha => ha.2 w hw)⟩

/-- **Theorem 8 of Liao and Kroer.** Let [items be independent draws](hyp:hθ), [values be
bounded](hyp:hv), [budgets be positive](hyp:hb), and [`(β, x)` be the FPPE of the
population](hyp:h). For almost every sequence of items, [along any sample sizes that tend to
infinity, the multipliers and the revenue of FPPEs of the sampled markets converge to `β` and to
the population revenue](goal). -/
theorem IsLimitFPPE.ae_tendsto (hθ : IsIIDSample P μ θ) (hv : IsBoundedValuation v V)
    (hb : ∀ i, 0 < b i) (h : IsLimitFPPE μ v b β x) :
    ∀ᵐ ω ∂P, ∀ {α : Type*} {l : Filter α} {T : α → ℕ}, Tendsto T l atTop →
      ∀ β' : α → ι → ℝ, (∀ᶠ a in l, ∃ x', IsLimitFPPE (sampleSupply (T a))
        (sampleValue v (firstItems (θ · ω) (T a))) b (β' a) x') →
      Tendsto β' l (𝓝 β) ∧
        Tendsto (fun a => meanTopBid (sampleSupply (T a))
          (sampleValue v (firstItems (θ · ω) (T a))) (β' a)) l (𝓝 (meanTopBid μ v β)) := by
  have := hθ.isProbabilityMeasure'
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min b
  have hxi : ∀ i, Integrable (fun ξ => x i ξ * v i ξ) μ := h.integrable_mul_value hv
  filter_upwards [hθ.ae_isTypicalSequence hv, ae_all_iff.mpr fun i => hθ.ae_tendsto_average (hxi i),
    ae_all_iff.mpr fun t : ℕ => (ae_all_iff.mpr fun ht : t ≠ 0 =>
      haveI : NeZero t := ⟨ht⟩
      h.sum_sq_sub_sample_le (hθ.first t) hv (hb i₀) hi₀)] with ω h1 h2 h3 α l T hT β' h'
  have k1 : Tendsto (fun t : ℕ => ∑ i, ((t : ℝ)⁻¹ * ∑ τ : Fin t, x i (θ τ ω) * v i (θ τ ω) -
      meanUtility μ v x i) ^ 2) atTop (𝓝 0) := by
    have : Tendsto (fun t : ℕ => ∑ i, ((t : ℝ)⁻¹ * ∑ τ : Fin t, x i (θ τ ω) * v i (θ τ ω) -
        meanUtility μ v x i) ^ 2) atTop (𝓝 (∑ _i : ι, (0 : ℝ) ^ 2)) :=
      tendsto_finsetSum _ fun i _ => Tendsto.pow (by
        simpa [meanUtility] using (h2 i).sub_const (meanUtility μ v x i)) 2
    simpa using this
  have k2 : Tendsto β' l (𝓝 β) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have k3 : Tendsto (fun a => √((b i₀ ^ 2)⁻¹ * ∑ i, (((T a : ℕ) : ℝ)⁻¹ *
        ∑ τ : Fin (T a), x i (θ τ ω) * v i (θ τ ω) - meanUtility μ v x i) ^ 2)) l (𝓝 0) := by
      have := ((k1.comp hT).const_mul (b i₀ ^ 2)⁻¹).sqrt
      simpa using this
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ k3
    filter_upwards [h', hT.eventually (eventually_ne_atTop 0)] with a ⟨x', ha⟩ hTa
    refine Real.le_sqrt_of_sq_le ((norm_sq_le_sum_sq _).trans ?_)
    rw [le_inv_mul_iff₀ (pow_pos (hb i₀) 2)]
    exact h3 (T a) hTa (β' a) x' ha
  exact ⟨k2, h1.tendsto_meanTopBid hv hT k2⟩

end ExperimentLib.Economics
