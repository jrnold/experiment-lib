module

public import ExperimentLib.Economics.Market.DualSmoothness
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# Liao and Kroer (2024): counterexamples on the smoothness of the dual objective

* Theorem 15: ties between losing bidders do not break differentiability, so its third condition is
  strictly stronger than the first two (finding 7).
* Theorem 16(i): a finite mean inverse bid gap at one point does not make the dual objective `C²`
  there, not even `C¹` (finding 8).
* Lemma EC.1, first bullet: multipliers can move by `bidGap / V` and change the winner (finding 9).

It also proves Example EC.1: with finitely many value profiles and no ties the bid gap is bounded
below.

## Main results

* `tieBelowTop_counterexample`, `worthlessItem_counterexample`, `gapInverse_counterexample`,
`winnerChange_counterexample`. * `exists_le_bidGap_of_finite_values`: Example EC.1.

## References

* [liao2024statistical] Liao and Kroer, "Statistical Inference and A/B Testing in Fisher Markets
  and Paced Auctions" (arXiv:2406.15522).
-/

open Finset MeasureTheory Filter Topology

@[expose] public section

namespace ExperimentLib.LiaoKroerInference

open ExperimentLib.Economics

/-! ### Theorem 15: ties below the top bid -/

/-- The values `(2, 1, 1)` on the only item. -/
noncomputable def tieValue : Fin 3 → Unit → ℝ := fun i _ => ![2, 1, 1] i

theorem tieValue_bounded : IsBoundedValuation tieValue 2 where
  measurable _ := measurable_const
  nonneg i _ := by fin_cases i <;> norm_num [tieValue]
  le i _ := by fin_cases i <;> norm_num [tieValue]

theorem tieValue_topBid : topBid (1 : Fin 3 → ℝ) (tieValue · ()) = 2 := by
  refine (topBid_eq_of_forall_lt (j := 0) fun k hk => ?_).trans (by simp [tieValue])
  fin_cases k <;> first | exact absurd rfl hk | norm_num [tieValue]

/-- **Theorem 15(iii) is not equivalent to (i) and (ii).** Three buyers value the only item at
`(2, 1, 1)`, and `β = (1, 1, 1)`. [The dual objective is differentiable at `β` for every budget
vector and the bid gap is positive, but buyers 2 and 3 bid the same on every item](goal). -/
theorem tieBelowTop_counterexample (b : Fin 3 → ℝ) :
    DifferentiableAt ℝ (dualObjective (Measure.dirac ()) tieValue b) 1 ∧
      (∀ᵐ θ ∂(Measure.dirac ()), 0 < bidGap (1 : Fin 3 → ℝ) (tieValue · θ)) ∧
      ¬ ∀ᵐ θ ∂(Measure.dirac ()), ∀ i k : Fin 3, i ≠ k →
        (1 : Fin 3 → ℝ) i * tieValue i θ ≠ (1 : Fin 3 → ℝ) k * tieValue k θ := by
  have hgap : ∀ θ, 0 < bidGap (1 : Fin 3 → ℝ) (tieValue · θ) := fun _ => by
    refine zero_lt_one.trans_le (le_bidGap (j := 0) (by norm_num [tieValue]) fun k hk => ?_)
    fin_cases k <;> first | exact absurd rfl hk | norm_num [tieValue]
  refine ⟨?_, ae_of_all _ hgap, fun h => ?_⟩
  · rw [differentiableAt_dualObjective_iff fun _ => by simp]
    exact (hasFDerivAt_meanTopBid tieValue_bounded
      (ae_of_all _ fun θ => Or.inl (hgap θ))).differentiableAt
  · rw [ae_dirac_eq] at h
    exact h 1 2 (by decide) (by simp [tieValue])

/-- **Theorem 15(i) does not imply (ii) when some items are worthless.** One item is worth `0` to
both buyers. [The dual objective is differentiable at every positive `β`, and the bid gap is
`0`](goal). -/
theorem worthlessItem_counterexample (b β : Fin 2 → ℝ) (hβ : ∀ i, 0 < β i) :
    DifferentiableAt ℝ (dualObjective (Measure.dirac ()) (fun (_ : Fin 2) (_ : Unit) => 0) b) β ∧
      ¬ ∀ᵐ θ ∂(Measure.dirac ()), 0 < bidGap β ((fun (_ : Fin 2) (_ : Unit) => (0 : ℝ)) · θ) := by
  have hv : IsBoundedValuation (fun (_ : Fin 2) (_ : Unit) => (0 : ℝ)) 0 :=
    ⟨fun _ => measurable_const, fun _ _ => le_rfl, fun _ _ => le_rfl⟩
  refine ⟨(differentiableAt_dualObjective_iff hβ).mpr
    (hasFDerivAt_meanTopBid hv (ae_of_all _ fun _ => Or.inr rfl)).differentiableAt, fun h => ?_⟩
  rw [ae_dirac_eq] at h
  have h1 : bidGap β (fun _ : Fin 2 => (0 : ℝ)) ≤ topBid β fun _ => 0 :=
    bidGap_le_topBid (fun i => (hβ i).le) fun _ => le_rfl
  have h2 : topBid β (fun _ : Fin 2 => (0 : ℝ)) ≤ 0 := topBid_le fun i => by simp
  exact absurd (h.trans_le (h1.trans h2)) (lt_irrefl _)

/-! ### Theorem 16(i): a finite inverse gap at one point -/

/-- Item `k` has probability `2^{-(k+1)}`. -/
noncomputable def geomSupply : Measure ℕ :=
  Measure.sum fun k => ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) • Measure.dirac k

/-- Buyer 0 values item `k` at `1 + 1 / (k + 1)`, buyer 1 at `1`. -/
noncomputable def gapValue : Fin 2 → ℕ → ℝ := fun i k => ![1 + 1 / ((k : ℝ) + 1), 1] i

instance : IsProbabilityMeasure geomSupply where
  measure_univ := by
    have hs : HasSum (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) 1 := by
      have := hasSum_geometric_two.mul_left (1 / 2 : ℝ)
      norm_num at this
      convert this using 2 with k
      rw [pow_succ]; ring
    rw [geomSupply, Measure.sum_apply _ MeasurableSet.univ]
    simp only [_root_.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs.summable, hs.tsum_eq,
      ENNReal.ofReal_one]

theorem gapValue_bounded : IsBoundedValuation gapValue 2 where
  measurable _ := Measurable.of_discrete
  nonneg i k := by fin_cases i <;> simp [gapValue]; positivity
  le i k := by
    have : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    fin_cases i
    · simp only [gapValue, Fin.zero_eta, Matrix.cons_val_zero]; linarith
    · norm_num [gapValue]

theorem inv_succ_le_bidGap (k : ℕ) :
    1 / ((k : ℝ) + 1) ≤ bidGap (1 : Fin 2 → ℝ) (gapValue · k) := by
  refine le_bidGap (j := 0) (by simp [gapValue]) fun i hi => ?_
  fin_cases i
  · exact absurd rfl hi
  · simp [gapValue]

/-- **Theorem 16(i) fails as printed.** Buyer 1 values every item at `1`; buyer 0 values item `k` at
`1 + 1/(k+1)`, and item `k` has probability `2^{-(k+1)}`. At `β = (1, 1)` [the inverse bid gap has a
finite mean, but there is no neighborhood of `β` on which the dual objective is differentiable, so
it is not even `C¹` at `β`](goal). -/
theorem gapInverse_counterexample (b : Fin 2 → ℝ) :
    ∫⁻ k, (ENNReal.ofReal (bidGap (1 : Fin 2 → ℝ) (gapValue · k)))⁻¹ ∂geomSupply ≠ ⊤ ∧
      (¬ ∀ᶠ β in 𝓝 (1 : Fin 2 → ℝ), DifferentiableAt ℝ (dualObjective geomSupply gapValue b) β) ∧
      ¬ ContDiffAt ℝ 1 (dualObjective geomSupply gapValue b) 1 := by
  have hnot : ¬ ∀ᶠ β in 𝓝 (1 : Fin 2 → ℝ),
      DifferentiableAt ℝ (dualObjective geomSupply gapValue b) β := by
    intro h
    -- at `(1, 1 + 1/(k+1))` item `k` is tied
    have ht : Tendsto (fun k : ℕ => (![1, 1 + 1 / ((k : ℝ) + 1)] : Fin 2 → ℝ)) atTop (𝓝 1) := by
      rw [tendsto_pi_nhds]
      intro i
      fin_cases i
      · simp
      · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
    obtain ⟨k, hk⟩ := (ht.eventually h).exists
    have hpos : (0 : ℝ) < 1 + 1 / ((k : ℝ) + 1) := by positivity
    have hβ : ∀ i, 0 < (![1, 1 + 1 / ((k : ℝ) + 1)] : Fin 2 → ℝ) i := fun i => by
      fin_cases i
      · simp
      · simpa using hpos
    rw [differentiableAt_dualObjective_iff hβ] at hk
    have h1 := ae_not_tie_of_differentiableAt gapValue_bounded hk (i := 0) (k := 1) (by decide)
    have htop : topBid (![1, 1 + 1 / ((k : ℝ) + 1)] : Fin 2 → ℝ) (gapValue · k) =
        1 + 1 / ((k : ℝ) + 1) := by
      refine le_antisymm (topBid_le fun i => ?_) ?_
      · fin_cases i <;> simp [gapValue]
      · simpa [gapValue] using
          le_topBid (![1, 1 + 1 / ((k : ℝ) + 1)] : Fin 2 → ℝ) (gapValue · k) 0
    rw [geomSupply, Measure.ae_sum_iff] at h1
    have h2 := h1 k
    rw [Measure.ae_ennreal_smul_measure_iff (by
      rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity), ae_dirac_eq] at h2
    refine h2 (by rw [htop]; exact hpos) ⟨?_, ?_⟩ <;> rw [htop] <;> simp [gapValue]
  refine ⟨?_, hnot, fun h => hnot ?_⟩
  · rw [geomSupply, lintegral_sum_measure]
    have hs : Summable fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * ((k : ℝ) + 1) := by
      have := (summable_nat_add_iff 1).mpr (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1
        (r := 1 / 2) (by norm_num))
      refine this.congr fun k => ?_
      push_cast; ring
    refine ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (tsum_le_tsum fun k => ?_)
    rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul,
      ENNReal.ofReal_mul (by positivity)]
    gcongr
    rw [ENNReal.inv_le_iff_inv_le, ← ENNReal.ofReal_inv_of_pos (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    simpa using inv_succ_le_bidGap k
  · exact (h.eventually (by simp)).mono fun β h => h.differentiableAt (by simp)

/-! ### Lemma EC.1, first bullet -/

/-- **The radius `bidGap / V` in Lemma EC.1 is too large.** Two buyers value an item at `1`. From
`β = (2, 1)` to `β' = (1, 2)` [the distance equals the gap divided by the largest value, both
gradients exist and are the only subgradients there, and they differ](goal). -/
theorem winnerChange_counterexample :
    ‖(![1, 2] : Fin 2 → ℝ) - ![2, 1]‖ ≤ bidGap (![2, 1] : Fin 2 → ℝ) 1 / 1 ∧
      IsTopBidSubgradient (![2, 1] : Fin 2 → ℝ) 1 ![1, 0] ∧
      IsTopBidSubgradient (![1, 2] : Fin 2 → ℝ) 1 ![0, 1] ∧
      (∀ g, IsTopBidSubgradient (![2, 1] : Fin 2 → ℝ) 1 g → g = ![1, 0]) ∧
      (∀ g, IsTopBidSubgradient (![1, 2] : Fin 2 → ℝ) 1 g → g = ![0, 1]) ∧
      (![1, 0] : Fin 2 → ℝ) ≠ ![0, 1] := by
  have hw : ∀ i, 0 ≤ (1 : Fin 2 → ℝ) i := fun _ => zero_le_one
  have hV : ∀ i, (1 : Fin 2 → ℝ) i ≤ 1 := fun _ => le_rfl
  have h1 : 1 ≤ bidGap (![2, 1] : Fin 2 → ℝ) 1 := by
    refine le_bidGap (j := 0) (by norm_num) fun k hk => ?_
    fin_cases k <;> first | exact absurd rfl hk | norm_num
  have h2 : 1 ≤ bidGap (![1, 2] : Fin 2 → ℝ) 1 := by
    refine le_bidGap (j := 1) (by norm_num) fun k hk => ?_
    fin_cases k <;> first | exact absurd rfl hk | norm_num
  have e1 : topBidGrad (![2, 1] : Fin 2 → ℝ) 1 = ![1, 0] := by
    rw [topBidGrad_eq_single (j := 0) fun k hk => by
      fin_cases k <;> first | exact absurd rfl hk | norm_num]
    funext i; fin_cases i <;> simp
  have e2 : topBidGrad (![1, 2] : Fin 2 → ℝ) 1 = ![0, 1] := by
    rw [topBidGrad_eq_single (j := 1) fun k hk => by
      fin_cases k <;> first | exact absurd rfl hk | norm_num]
    funext i; fin_cases i <;> simp
  refine ⟨?_, ?_, ?_, fun g hg => ?_, fun g hg => ?_, fun h => ?_⟩
  · rw [div_one]
    refine le_trans ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_) h1
    fin_cases i <;> norm_num
  · rw [← e1]
    exact isTopBidSubgradient_topBidGrad (fun i => by fin_cases i <;> norm_num) hw (by linarith)
  · rw [← e2]
    exact isTopBidSubgradient_topBidGrad (fun i => by fin_cases i <;> norm_num) hw (by linarith)
  · rw [← e1]; exact hg.eq_topBidGrad hw hV (by simpa using zero_lt_one.trans_le h1)
  · rw [← e2]; exact hg.eq_topBidGrad hw hV (by simpa using zero_lt_one.trans_le h2)
  · simpa using congrFun h 0

/-! ### Example EC.1 -/

/-- **Example EC.1.** If [the values take finitely many profiles](hyp:hS) and [almost no item has a
tie at `β`](hyp:h0), then [the bid gap is bounded below by a positive constant, and the inverse gap
has a finite mean](goal). -/
theorem exists_le_bidGap_of_finite_values {ι Θ : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Θ] {μ : Measure Θ} [IsFiniteMeasure μ] {v : ι → Θ → ℝ} {β : ι → ℝ}
    {S : Set (ι → ℝ)} (hS : S.Finite) (hv : ∀ᵐ θ ∂μ, (v · θ) ∈ S)
    (h0 : ∀ᵐ θ ∂μ, 0 < bidGap β (v · θ)) :
    ∃ ε > 0, (∀ᵐ θ ∂μ, ε ≤ bidGap β (v · θ)) ∧
      ∫⁻ θ, (ENNReal.ofReal (bidGap β (v · θ)))⁻¹ ∂μ ≠ ⊤ := by
  obtain ⟨ε, hε, h⟩ : ∃ ε > 0, ∀ w ∈ S, 0 < bidGap β w → ε ≤ bidGap β w := by
    have hT : (S ∩ {w | 0 < bidGap β w}).Finite := hS.inter_of_left _
    rcases (S ∩ {w | 0 < bidGap β w}).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun w hw hp => absurd (he ▸ ⟨hw, hp⟩ : w ∈ (∅ : Set (ι → ℝ))) (by simp)⟩
    · obtain ⟨w, hw, hmin⟩ := hT.exists_minimalFor (bidGap β) _ hne
      refine ⟨bidGap β w, hw.2, fun u hu hp => ?_⟩
      exact (le_total (bidGap β w) (bidGap β u)).elim id fun h => hmin ⟨hu, hp⟩ h
  have hbd : ∀ᵐ θ ∂μ, ε ≤ bidGap β (v · θ) := by
    filter_upwards [hv, h0] with θ h1 h2 using h _ h1 h2
  refine ⟨ε, hε, hbd, ne_top_of_le_ne_top (b := ∫⁻ _, (ENNReal.ofReal ε)⁻¹ ∂μ) ?_
    (lintegral_mono_ae (hbd.mono fun θ hθ => ?_))⟩
  · rw [lintegral_const]
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by simpa using hε)) (measure_ne_top _ _)
  · exact ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hθ)

end ExperimentLib.LiaoKroerInference
