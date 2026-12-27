module

public import ExperimentLib.Economics.Market.Continuum.Existence
public import ExperimentLib.Economics.Market.Continuum.Quasilinear
public import ExperimentLib.Economics.Market.LimitMarket

/-!
# Equilibria by demands and by first-order conditions

`LimitMarket.lean` states the linear Fisher market and the first-price pacing market by their
first-order conditions, with the multipliers as unknowns. `Continuum/` states equilibria by the
demands of price-taking buyers. For bounded valuations the two agree, so equilibria in the sense of
`LimitMarket.lean` exist.

## Main results

* `isEquilibrium_iff_isLimitLFM`: equilibria of the linear Fisher market.
* `isQLEquilibrium_iff_isLimitFPPE`: a pacing equilibrium is an equilibrium of the market with
  quasilinear buyers.
* `exists_isLimitLFM`, `exists_isLimitFPPE`: existence.

## References

* [gao2021infinite] Gao and Kroer, "Infinite-Dimensional Fisher Markets and Tractable Fair
  Division" (arXiv:2010.03025).
* [liao2024statistical] Liao and Kroer, "Statistical Inference and A/B Testing in Fisher Markets
  and Paced Auctions" (arXiv:2406.15522), Definitions 1 and 3.
-/

open Finset MeasureTheory

@[expose] public section

namespace ExperimentLib.Economics

open Continuum

variable {ι Θ : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Θ] {μ : Measure Θ}
  {v : ι → Θ → ℝ} {V : ℝ} {b β δ : ι → ℝ} {x : ι → Θ → ℝ} {p : Θ → ℝ}

omit [MeasurableSpace Θ] in
/-- [The highest bid is the price function of the continuum market](goal). -/
theorem topBid_eq_maxPrice (v : ι → Θ → ℝ) (β : ι → ℝ) :
    (fun θ => topBid β (v · θ)) = maxPrice v β := by
  funext θ
  rw [topBid, maxPrice, sup'_univ_eq_ciSup]

omit [Fintype ι] [Nonempty ι] in
/-- [Bounded valuations with positive means are valuations of the continuum market](goal). -/
theorem IsBoundedValuation.isValuations [IsFiniteMeasure μ] (hv : IsBoundedValuation v V)
    (hpos : ∀ i, 0 < ∫ θ, v i θ ∂μ) : IsValuations μ v where
  integrable i := .of_bound (hv.measurable i).aestronglyMeasurable V <| .of_forall fun θ => by
    rw [Real.norm_of_nonneg (hv.nonneg i θ)]; exact hv.le i θ
  nonneg i := .of_forall (hv.nonneg i)
  pos := hpos

omit [Fintype ι] [Nonempty ι] in
private theorem IsBoundedValuation.integrable' [IsFiniteMeasure μ] (hv : IsBoundedValuation v V)
    (i : ι) : Integrable (v i) μ :=
  .of_bound (hv.measurable i).aestronglyMeasurable V <| .of_forall fun θ => by
    rw [Real.norm_of_nonneg (hv.nonneg i θ)]; exact hv.le i θ

theorem IsPricedAllocation.isFeasible (h : IsPricedAllocation μ v β x) : IsFeasible μ x :=
  ⟨h.aesm, h.x_nonneg, h.x_sum_le⟩

omit [Fintype ι] [Nonempty ι] in
theorem pair_eq_meanUtility (i : ι) : pair μ (v i) (x i) = meanUtility μ v x i :=
  integral_congr_ae (.of_forall fun _ => mul_comm _ _)

theorem pair_eq_meanSpend (hp : p =ᵐ[μ] fun θ => topBid β (v · θ)) (i : ι) :
    pair μ p (x i) = meanSpend μ v β x i :=
  integral_congr_ae (hp.mono fun θ h => by simp only [h, mul_comm])

/-- The price and allocation conditions follow from dual feasibility and complementary
slackness. -/
private theorem isPricedAllocation_of (hx : IsFeasible μ x) (hd : IsDualFeasible μ v p β)
    (hwin : ∀ i, ∀ᵐ θ ∂μ, x i θ ≠ 0 → p θ = β i * v i θ)
    (hsum : ∀ᵐ θ ∂μ, p θ ≠ 0 → ∑ i, x i θ = 1) (hv : ∀ i θ, 0 ≤ v i θ) :
    (p =ᵐ[μ] fun θ => topBid β (v · θ)) ∧ IsPricedAllocation μ v β x := by
  have hp : p =ᵐ[μ] fun θ => topBid β (v · θ) := by
    filter_upwards [hd.price_nonneg, ae_all_iff.2 hd.le, ae_all_iff.2 hwin, hsum] with θ h0 h1 h2 h3
    refine le_antisymm ?_ (topBid_le h1)
    rcases h0.eq_or_lt with h | h
    · rw [← h]; exact topBid_nonneg hd.nonneg fun i => hv i θ
    · obtain ⟨i, -, hi⟩ : ∃ i ∈ univ, x i θ ≠ 0 := by
        by_contra hcon
        push Not at hcon
        rw [sum_eq_zero hcon] at h3
        exact zero_ne_one (h3 h.ne')
      rw [h2 i hi]; exact le_topBid β (v · θ) i
  refine ⟨hp, hx.aesm, hx.nonneg, fun i => ?_, hx.sum_le, ?_⟩
  · filter_upwards [hp, hwin i] with θ h1 h2 h
    rw [← h2 h.ne', h1]
  · filter_upwards [hp, hsum] with θ h1 h2 h
    exact h2 (by rw [h1]; exact h.ne')

private theorem slack_eq_zero (h : IsPricedAllocation μ v β x) (i : ι) :
    pair μ (fun θ => topBid β (v · θ) - β i * v i θ) (x i) = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [h.win_bid i, h.x_nonneg i] with θ h1 h2
  rcases h2.eq_or_lt with h0 | h0
  · simp [← h0]
  · simp [h1 h0]

private theorem clears_eq_zero (hv : ∀ i θ, 0 ≤ v i θ) (hβ : ∀ i, 0 ≤ β i)
    (h : IsPricedAllocation μ v β x) :
    pair μ (fun θ => topBid β (v · θ)) (fun θ => 1 - ∑ i, x i θ) = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [h.x_sum_eq] with θ h1
  rcases (topBid_nonneg hβ fun i => hv i θ).eq_or_lt with h0 | h0
  · simp [← h0]
  · simp [h1 h0]

private theorem isDualFeasible_topBid [IsFiniteMeasure μ] (hv : IsBoundedValuation v V)
    (hβ : ∀ i, 0 ≤ β i) : IsDualFeasible μ v (fun θ => topBid β (v · θ)) β :=
  ⟨integrable_topBid hv β, .of_forall fun θ => topBid_nonneg hβ fun i => hv.nonneg i θ, hβ,
    fun i => .of_forall fun θ => le_topBid β (v · θ) i⟩

/-- **The linear Fisher market.** For [bounded valuations](hyp:hv) with [positive
means](hyp:hpos) and [positive budgets](hyp:hb), [`(x, p)` is an equilibrium by demands exactly when
`x` satisfies the first-order conditions at some multipliers `β` and `p = max_i β i v i` almost
everywhere](goal). -/
theorem isEquilibrium_iff_isLimitLFM [IsFiniteMeasure μ] (hv : IsBoundedValuation v V)
    (hpos : ∀ i, 0 < ∫ θ, v i θ ∂μ) (hb : ∀ i, 0 < b i) :
    IsEquilibrium μ v b x p ↔
      ∃ β, IsLimitLFM μ v b β x ∧ p =ᵐ[μ] fun θ => topBid β (v · θ) := by
  have hv' := hv.isValuations hpos
  constructor
  · intro h
    have hd := h.isDualFeasible hv' hb
    have hk := h.isKKT hv' hb
    obtain ⟨hp, ha⟩ := isPricedAllocation_of h.feasible hd (hk.ae_eq hv'.integrable h.feasible hd)
      (hk.ae_sum_eq h.feasible hd) hv.nonneg
    exact ⟨_, ⟨ha, fun i => div_pos (hb i) (h.pos hv' hb i), fun i => by
      rw [← pair_eq_meanSpend hp, h.cost_eq hv' hb]⟩, hp⟩
  · rintro ⟨β, h, hp⟩
    have ha := h.toIsPricedAllocation
    have hβ := fun i => (h.beta_pos i).le
    have hk : IsKKT μ v b x (fun θ => topBid β (v · θ)) β :=
      ⟨clears_eq_zero hv.nonneg hβ ha, fun i => by
        rw [pair_eq_meanUtility, h.utility_eq_div i], slack_eq_zero ha⟩
    have he := hk.isEquilibrium hv'.integrable ha.isFeasible (isDualFeasible_topBid hv hβ)
      h.beta_pos
    have hc : ∀ y : Θ → ℝ, pair μ p y = pair μ (fun θ => topBid β (v · θ)) y := fun y =>
      integral_congr_ae (hp.mono fun θ h => by simp only [h])
    exact ⟨he.price_int.congr hp.symm, by filter_upwards [he.price_nonneg, hp] with θ h1 h2 using
      h2 ▸ h1, he.feasible, fun i => by
        have := he.mem_demand i
        simp only [demand, Set.mem_ofPred_eq, hc] at this ⊢
        exact this, (hc _).trans he.clears⟩

/-- **The pacing market.** For [bounded valuations](hyp:hv) and [positive budgets](hyp:hb), [`(x,
p)` is an equilibrium of the market with quasilinear buyers exactly when `(β, x)` is a first-price
pacing equilibrium for some `β` and `p = max_i β i v i` almost everywhere](goal). -/
theorem isQLEquilibrium_iff_isLimitFPPE [IsFiniteMeasure μ] (hv : IsBoundedValuation v V)
    (hb : ∀ i, 0 < b i) :
    IsQLEquilibrium μ v b x p ↔
      ∃ β, IsLimitFPPE μ v b β x ∧ p =ᵐ[μ] fun θ => topBid β (v · θ) := by
  have hvi := fun i => hv.integrable' (μ := μ) i
  constructor
  · intro h
    obtain ⟨δ, β, hδ, hd, hβ1, hβ, hk⟩ := h.exists_isQLKKT hvi hb
    have hs := pair_sub_mul hvi hd.price_int h.feasible β
    have hwin : ∀ i, ∀ᵐ θ ∂μ, x i θ ≠ 0 → p θ = β i * v i θ := fun i => by
      have h0 := (integral_eq_zero_iff_of_nonneg_ae
        (by filter_upwards [hd.le i, h.feasible.nonneg i] with θ h h'
            using mul_nonneg (sub_nonneg.2 h) h')
        ((h.feasible.isBundle i).integrable_mul
          (hd.price_int.sub ((hvi i).const_mul (β i))))).1 (hk.slack i)
      filter_upwards [h0] with θ h hne
      exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right hne)
    have hsum : ∀ᵐ θ ∂μ, p θ ≠ 0 → ∑ i, x i θ = 1 := by
      have h0 := (integral_eq_zero_iff_of_nonneg_ae
        (by filter_upwards [hd.price_nonneg, h.feasible.sum_le] with θ h h' using
          mul_nonneg h (sub_nonneg.2 h'))
        (h.feasible.isBundle_leftover.integrable_mul hd.price_int)).1 hk.clears
      filter_upwards [h0] with θ h1 hp
      linarith [(mul_eq_zero.1 h1).resolve_left hp]
    obtain ⟨hp, ha⟩ := isPricedAllocation_of h.feasible hd hwin hsum hv.nonneg
    have hspend : ∀ i, meanSpend μ v β x i = b i - δ i := fun i => by
      have h1 := hs i
      rw [hk.slack i, pair_eq_meanSpend hp] at h1
      have h2 : β i * (pair μ (v i) (x i) + δ i) = b i := by
        rw [hk.utility i, mul_div_cancel₀ _ (hβ i).ne']
      linarith [hk.unspent i]
    exact ⟨β, ⟨ha, hd.nonneg, hβ1, fun i => by rw [hspend]; linarith [hδ i], fun i hi => by
      rw [hspend] at hi
      linarith [(mul_eq_zero.1 (hk.unspent i)).resolve_left (by linarith : 0 < δ i).ne']⟩, hp⟩
  · rintro ⟨β, h, hp⟩
    have ha := h.toIsPricedAllocation
    have hk : IsQLKKT μ v b x (meanLeftover μ v b β x) (fun θ => topBid β (v · θ)) β :=
      ⟨clears_eq_zero hv.nonneg h.beta_nonneg ha, fun i => by
        rw [pair_eq_meanUtility, h.utility_eq_div hb i], fun i => by
          by_cases hi : meanSpend μ v β x i < b i
          · rw [h.beta_eq_one i hi, sub_self, mul_zero]
          · rw [meanLeftover, le_antisymm (h.spend_le i) (not_lt.mp hi), sub_self, zero_mul],
        slack_eq_zero ha⟩
    have he := hk.isQLEquilibrium hvi ha.isFeasible (fun i => sub_nonneg.2 (h.spend_le i))
      (isDualFeasible_topBid hv h.beta_nonneg) h.beta_le_one (h.beta_pos hb)
    have hc : ∀ y : Θ → ℝ, pair μ p y = pair μ (fun θ => topBid β (v · θ)) y := fun y =>
      integral_congr_ae (hp.mono fun θ h => by simp only [h])
    have hc' : ∀ (i : ι) (y : Θ → ℝ), pair μ (fun θ => v i θ - p θ) y =
        pair μ (fun θ => v i θ - topBid β (v · θ)) y := fun i y =>
      integral_congr_ae (hp.mono fun θ h => by simp only [h])
    exact ⟨he.price_int.congr hp.symm, by filter_upwards [he.price_nonneg, hp] with θ h1 h2 using
      h2 ▸ h1, he.feasible, fun i => by
        have := he.mem_demand i
        simp only [qlDemand, Set.mem_ofPred_eq, hc, hc'] at this ⊢
        exact this, (hc _).trans he.clears⟩

/-- [A linear Fisher market with bounded valuations of positive mean has an equilibrium](goal). -/
theorem exists_isLimitLFM [IsFiniteMeasure μ] (hv : IsBoundedValuation v V)
    (hpos : ∀ i, 0 < ∫ θ, v i θ ∂μ) (hb : ∀ i, 0 < b i) : ∃ β x, IsLimitLFM μ v b β x := by
  obtain ⟨x, p, h⟩ := exists_isEquilibrium (hv.isValuations hpos) hb
  obtain ⟨β, hβ, -⟩ := (isEquilibrium_iff_isLimitLFM hv hpos hb).mp h
  exact ⟨β, x, hβ⟩

/-- [A pacing market with bounded valuations has a first-price pacing equilibrium](goal). -/
theorem exists_isLimitFPPE [IsFiniteMeasure μ] (hv : IsBoundedValuation v V)
    (hb : ∀ i, 0 < b i) : ∃ β x, IsLimitFPPE μ v b β x := by
  have hvi := fun i => hv.integrable' (μ := μ) i
  have hv0 := fun i => (ae_of_all μ (hv.nonneg i))
  obtain ⟨x, δ, hx⟩ := exists_isQLPrimalOptimal hvi hb
  have h := (isQLEquilibrium_iff_isQLOptimal hvi hv0 hb).mpr
    ⟨δ, _, hx, hx.isQLDualOptimal hvi hv0 hb⟩
  obtain ⟨β, hβ, -⟩ := (isQLEquilibrium_iff_isLimitFPPE hv hb).mp h
  exact ⟨β, x, hβ⟩

end ExperimentLib.Economics
