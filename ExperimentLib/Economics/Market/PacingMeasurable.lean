module

public import ExperimentLib.Economics.Market.DualCurvature
public import ExperimentLib.Economics.Market.LimitEquilibrium
public import ExperimentLib.Economics.Market.SampleLimit

/-!
# The equilibrium of a sampled market is a measurable function of the sample

With `t` items, the pacing multipliers are a continuous function of the `t × n` matrix of values, by
quadratic growth of the dual objective around its minimizer. They are therefore a measurable
function of the items, and any random vector that is almost surely the equilibrium of the sampled
market is almost everywhere measurable.

## Main results

* `IsLimitFPPE.sum_sq_sub_le_of_values`: the multipliers are Hölder continuous in the values.
* `exists_measurable_pacing`: a measurable map from samples to equilibrium multipliers.
* `ae_eq_pacing`: multipliers of the sampled market agree almost surely with that map.

## References

* [liao2024statistical] Liao and Kroer, "Statistical Inference and A/B Testing in Fisher Markets
  and Paced Auctions" (arXiv:2406.15522), Section 2.2.
-/

open Finset MeasureTheory ProbabilityTheory Filter Topology

@[expose] public section

namespace ExperimentLib.Economics

variable {ι Θ Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Θ] [MeasurableSpace Ω]
  {μ : Measure Θ} {P : Measure Ω} {v : ι → Θ → ℝ} {V c : ℝ} {b β β' : ι → ℝ} {θ : ℕ → Ω → Θ}

omit [MeasurableSpace Θ] in
/-- [The highest bid moves by at most the change in values](goal) when multipliers are in
`[0, 1]`. -/
theorem abs_topBid_sub_le_of_values {β w w' : ι → ℝ} (h0 : ∀ i, 0 ≤ β i) (h1 : ∀ i, β i ≤ 1) :
    |topBid β w' - topBid β w| ≤ ‖w' - w‖ := by
  have key : ∀ a a' : ι → ℝ, topBid β a' ≤ topBid β a + ‖a' - a‖ := fun a a' => by
    refine topBid_le fun i => ?_
    have k1 := le_topBid β a i
    have k2 : a' i - a i ≤ ‖a' - a‖ := (le_abs_self _).trans (norm_le_pi_norm (a' - a) i)
    have k3 : β i * (a' i - a i) ≤ ‖a' - a‖ := by
      rcases le_total 0 (a' i - a i) with hs | hs
      · exact (mul_le_of_le_one_left hs (h1 i)).trans k2
      · exact (mul_nonpos_of_nonneg_of_nonpos (h0 i) hs).trans (norm_nonneg _)
    linarith
  rw [abs_le]
  have := key w w'
  have := key w' w
  rw [norm_sub_rev] at this
  constructor <;> linarith

/-- **The multipliers are Hölder continuous in the values.** Let two markets have the same items
and [budgets of at least `c > 0`](hyp:hc,hb), and [equilibrium multipliers `β` and
`β'`](hyp:h,h'). If [their values differ by at most `r` on every item](hyp:hr), then
[`c ‖β' - β‖₂² ≤ 4 r`](goal). -/
theorem IsLimitFPPE.sum_sq_sub_le_of_values [IsProbabilityMeasure μ] {v' : ι → Θ → ℝ} {V' : ℝ}
    {x x' : ι → Θ → ℝ} (hv : IsBoundedValuation v V) (hv' : IsBoundedValuation v' V') (hc : 0 < c)
    (hb : ∀ i, c ≤ b i) (h : IsLimitFPPE μ v b β x) (h' : IsLimitFPPE μ v' b β' x') {r : ℝ}
    (hr : ∀ ξ, ‖(v' · ξ) - (v · ξ)‖ ≤ r) : c * ∑ i, (β' i - β i) ^ 2 ≤ 4 * r := by
  have hb0 : ∀ i, 0 < b i := fun i => hc.trans_le (hb i)
  have key : ∀ y : ι → ℝ, (∀ i, 0 ≤ y i) → (∀ i, y i ≤ 1) →
      |meanTopBid μ v' y - meanTopBid μ v y| ≤ r := fun y h0 h1 => by
    rw [meanTopBid, meanTopBid, ← integral_sub (integrable_topBid hv' y) (integrable_topBid hv y)]
    have k0 : ∀ᵐ ξ ∂μ, ‖topBid y (v' · ξ) - topBid y (v · ξ)‖ ≤ r := .of_forall fun ξ =>
      (abs_topBid_sub_le_of_values h0 h1).trans (hr ξ)
    simpa using norm_integral_le_of_norm_le_const k0
  have k1 := h.sum_sq_le_dualObjective_sub hv hc hb (h'.beta_pos hb0) h'.beta_le_one
  have k2 := h'.sum_sq_le_dualObjective_sub hv' hc hb (h.beta_pos hb0) h.beta_le_one
  have k3 := abs_le.mp (key β h.beta_nonneg h.beta_le_one)
  have k4 := abs_le.mp (key β' h'.beta_nonneg h'.beta_le_one)
  have k5 : ∑ i, (β i - β' i) ^ 2 = ∑ i, (β' i - β i) ^ 2 := sum_congr rfl fun i _ => by ring
  rw [k5] at k2
  simp only [dualObjective] at k1 k2
  linarith [k3.1, k3.2, k4.1, k4.2]

/-- **Measurable equilibrium multipliers.** For [bounded values](hyp:hv), [positive
budgets](hyp:hb), and `t ≥ 1` items, [some measurable function of the sample gives the multipliers
of an FPPE of the sampled market](goal). -/
theorem exists_measurable_pacing (hv : IsBoundedValuation v V) (hb : ∀ i, 0 < b i) (t : ℕ)
    [NeZero t] : ∃ B : (Fin t → Θ) → ι → ℝ, Measurable B ∧
      ∀ s, ∃ x, IsLimitFPPE (sampleSupply t) (sampleValue v s) b (B s) x := by
  classical
  set D : Set (Fin t → ι → ℝ) := {w | ∀ τ i, w τ i ∈ Set.Icc 0 V} with hDdef
  have hD : ∀ w : D, IsBoundedValuation (fun i τ => w.1 τ i) V := fun w =>
    { measurable := fun _ => Measurable.of_discrete
      nonneg := fun i τ => (w.2 τ i).1
      le := fun i τ => (w.2 τ i).2 }
  choose F X hF using fun w : D => exists_isLimitFPPE (μ := sampleSupply t) (hD w) hb
  obtain ⟨j, -, hj⟩ := exists_min_image univ b univ_nonempty
  have hc : ∀ i, b j ≤ b i := fun i => hj i (mem_univ i)
  have hcont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro w
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have h1 : Tendsto (fun w' : D => √(4 / b j * ‖w'.1 - w.1‖)) (𝓝 w) (𝓝 0) := by
      have : Continuous fun w' : D => √(4 / b j * ‖w'.1 - w.1‖) := by fun_prop
      simpa using this.tendsto w
    refine squeeze_zero (fun _ => norm_nonneg _) (fun w' => ?_) h1
    refine Real.le_sqrt_of_sq_le ?_
    have h2 := (hF w).sum_sq_sub_le_of_values (hD w) (hD w') (hb j) hc (hF w')
      (r := ‖w'.1 - w.1‖) fun τ => norm_le_pi_norm (w'.1 - w.1) τ
    rw [div_mul_eq_mul_div, le_div_iff₀' (hb j)]
    exact (mul_le_mul_of_nonneg_left (norm_sq_le_sum_sq _) (hb j).le).trans h2
  let G : (Fin t → Θ) → D := fun s => ⟨fun τ i => v i (s τ), fun τ i =>
    ⟨hv.nonneg i _, hv.le i _⟩⟩
  have hG : Measurable G := Measurable.subtype_mk <| Measurable.of_eval fun τ =>
    Measurable.of_eval fun i => (hv.measurable i).comp (measurable_pi_apply τ)
  exact ⟨F ∘ G, hcont.measurable.comp hG, fun s => ⟨X (G s), hF (G s)⟩⟩

/-- [A random vector that is almost surely the equilibrium of the sampled market](hyp:h') [agrees
almost surely with a measurable function of the sample](goal) that has the same property. -/
theorem ae_eq_pacing (hv : IsBoundedValuation v V) (hb : ∀ i, 0 < b i) {t : ℕ} [NeZero t]
    {B : (Fin t → Θ) → ι → ℝ}
    (hB : ∀ s, ∃ x, IsLimitFPPE (sampleSupply t) (sampleValue v s) b (B s) x) {β' : Ω → ι → ℝ}
    (h' : ∀ᵐ ω ∂P, ∃ x', IsLimitFPPE (sampleSupply t) (sampleValue v (firstItems (θ · ω) t)) b
      (β' ω) x') : β' =ᵐ[P] fun ω => B (firstItems (θ · ω) t) := by
  filter_upwards [h'] with ω ⟨x', h1⟩
  obtain ⟨x, h2⟩ := hB (firstItems (θ · ω) t)
  exact h2.beta_unique (hv.sample _) hb h1

theorem measurable_firstItems (hθ : IsIIDSample P μ θ) (t : ℕ) :
    AEMeasurable (fun ω => firstItems (θ · ω) t) P :=
  AEMeasurable.of_eval fun τ => (hθ.measurable τ).aemeasurable

/-- Equilibrium multipliers of the sampled market are [almost everywhere measurable](goal). -/
theorem aemeasurable_pacing (hθ : IsIIDSample P μ θ) (hv : IsBoundedValuation v V)
    (hb : ∀ i, 0 < b i) {t : ℕ} [NeZero t] {β' : Ω → ι → ℝ}
    (h' : ∀ᵐ ω ∂P, ∃ x', IsLimitFPPE (sampleSupply t) (sampleValue v (firstItems (θ · ω) t)) b
      (β' ω) x') : AEMeasurable β' P := by
  obtain ⟨B, hB, hB'⟩ := exists_measurable_pacing (b := b) hv hb t
  exact (hB.comp_aemeasurable (measurable_firstItems hθ t)).congr (ae_eq_pacing hv hb hB' h').symm

end ExperimentLib.Economics
