module

public import ExperimentLib.Economics.Market.DualSmoothness
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# Liao and Kroer (2024): counterexamples on the smoothness of the dual objective

* Theorem 15: ties between losing bidders do not break differentiability, so its third condition is
  strictly stronger than the first two (finding 7).
* Theorem 16(i): a finite mean inverse bid gap at one point does not make the dual objective `C²`
  there, not even `C¹` (finding 8).
* Lemma EC.1, first bullet: multipliers can move by `bidGap / V` and change the winner (finding 9).

The paper's supplies have no atoms, so every item space here is a product with, or a power of, the
unit interval under Lebesgue measure.

It also proves Example EC.1: with finitely many value profiles and no ties the bid gap is bounded
below.

## Main results

* `tieBelowTop_counterexample`, `worthlessItem_counterexample`, `gapInverse_counterexample`,
  `winnerChange_counterexample`.
* `exists_le_bidGap_of_finite_values`: Example EC.1.

## References

* [liao2024statistical] Liao and Kroer, "Statistical Inference and A/B Testing in Fisher Markets
  and Paced Auctions" (arXiv:2406.15522).
-/

open Finset MeasureTheory Filter Topology unitInterval

@[expose] public section

namespace ExperimentLib.LiaoKroerInference

open ExperimentLib.Economics

/-! ### Theorem 15: ties below the top bid -/

/-- The values `(2, 1, 1)` on every item of the unit interval. -/
noncomputable def tieValue : Fin 3 → I → ℝ := fun i _ => ![2, 1, 1] i

theorem tieValue_bounded : IsBoundedValuation tieValue 2 where
  measurable _ := measurable_const
  nonneg i _ := by fin_cases i <;> norm_num [tieValue]
  le i _ := by fin_cases i <;> norm_num [tieValue]

/-- **Theorem 15(iii) is not equivalent to (i) and (ii).** Three buyers value every item of `[0,
1]`, with Lebesgue measure as the supply, at `(2, 1, 1)`, and `β = (1, 1, 1)`. [The dual objective
is differentiable at `β` for every budget vector and the bid gap is positive, but buyers 2 and 3 bid
the same on every item](goal). -/
theorem tieBelowTop_counterexample (b : Fin 3 → ℝ) :
    DifferentiableAt ℝ (dualObjective volume tieValue b) 1 ∧
      (∀ θ, 0 < bidGap (1 : Fin 3 → ℝ) (tieValue · θ)) ∧
      ∀ θ, ∃ i k : Fin 3, i ≠ k ∧
        (1 : Fin 3 → ℝ) i * tieValue i θ = (1 : Fin 3 → ℝ) k * tieValue k θ := by
  have hgap : ∀ θ, 0 < bidGap (1 : Fin 3 → ℝ) (tieValue · θ) := fun _ => by
    refine zero_lt_one.trans_le (le_bidGap (j := 0) (by norm_num [tieValue]) fun k hk => ?_)
    fin_cases k <;> first | exact absurd rfl hk | norm_num [tieValue]
  refine ⟨?_, hgap, fun θ => ⟨1, 2, by decide, by simp [tieValue]⟩⟩
  rw [differentiableAt_dualObjective_iff fun _ => by simp]
  exact (hasFDerivAt_meanTopBid tieValue_bounded
    (ae_of_all _ fun θ => Or.inl (hgap θ))).differentiableAt

/-- The items `(1/2, 1]` are worth `(2, 1)` and the items `[0, 1/2]` are worth nothing to either
buyer. -/
noncomputable def halfValue : Fin 2 → I → ℝ := fun i θ => if (1 / 2 : ℝ) < θ then ![2, 1] i else 0

theorem measurableSet_half : MeasurableSet {θ : I | (1 / 2 : ℝ) < θ} :=
  measurableSet_lt measurable_const measurable_subtypeVal

theorem halfValue_bounded : IsBoundedValuation halfValue 2 where
  measurable _ := Measurable.ite measurableSet_half measurable_const measurable_const
  nonneg i θ := by unfold halfValue; split_ifs <;> fin_cases i <;> norm_num
  le i θ := by unfold halfValue; split_ifs <;> fin_cases i <;> norm_num

/-- **Theorem 15(i) does not imply (ii) when some items are worthless.** Items are uniform on `[0,
1]`; those above `1/2` are worth `(2, 1)` and the others are worth nothing to either buyer. [Both
buyers have a positive mean value, the dual objective is differentiable at `β = (1, 1)` for every
budget vector, and the bid gap is `0` on a set of items of measure `1/2`](goal). -/
theorem worthlessItem_counterexample (b : Fin 2 → ℝ) :
    (∀ i, 0 < ∫ θ, halfValue i θ) ∧
      DifferentiableAt ℝ (dualObjective volume halfValue b) 1 ∧
      volume {θ | bidGap (1 : Fin 2 → ℝ) (halfValue · θ) = 0} = ENNReal.ofReal (1 / 2) := by
  have hgap : ∀ θ : I, (1 / 2 : ℝ) < θ → 0 < bidGap (1 : Fin 2 → ℝ) (halfValue · θ) := fun θ h => by
    refine zero_lt_one.trans_le (le_bidGap (j := 0) (by norm_num [halfValue, h]) fun k hk => ?_)
    fin_cases k <;> first | exact absurd rfl hk | norm_num [halfValue, h]
  have hzero : ∀ θ : I, ¬ (1 / 2 : ℝ) < θ → (halfValue · θ) = 0 := fun θ h => by
    funext i; simp only [halfValue, ite_eq_right h, Pi.zero_apply]
  have hgap0 : bidGap (1 : Fin 2 → ℝ) 0 = 0 := by
    refine le_antisymm ?_ ?_
    · exact (bidGap_le_topBid (fun _ => zero_le_one) fun _ => le_rfl).trans
        (topBid_le fun i => by simp)
    · exact le_bidGap (j := 0) (by simp) fun k _ => by simp
  let half : I := ⟨1 / 2, by norm_num, by norm_num⟩
  refine ⟨fun i => ?_, ?_, ?_⟩
  · have e : halfValue i = (Set.Ioi half).indicator fun _ => (![2, 1] : Fin 2 → ℝ) i := by
      funext θ
      simp only [halfValue, Set.indicator_apply]
      rfl
    rw [e, integral_indicator_const _ measurableSet_Ioi, measureReal_def, volume_Ioi]
    fin_cases i <;> norm_num [half]
  · rw [differentiableAt_dualObjective_iff fun _ => by simp]
    refine (hasFDerivAt_meanTopBid halfValue_bounded (ae_of_all _ fun θ => ?_)).differentiableAt
    by_cases h : (1 / 2 : ℝ) < θ
    · exact Or.inl (hgap θ h)
    · exact Or.inr (hzero θ h)
  · have e : {θ | bidGap (1 : Fin 2 → ℝ) (halfValue · θ) = 0} = Set.Iic half := by
      ext θ
      change bidGap _ _ = 0 ↔ (θ : ℝ) ≤ 1 / 2
      constructor
      · exact fun h => not_lt.mp fun h2 => (hgap θ h2).ne' h
      · intro h
        rw [hzero θ (not_lt.mpr h), hgap0]
    rw [e, volume_Iic]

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

/-- The market of `gapInverse_counterexample` before each atom is spread out: [the inverse bid gap
has a finite mean at `(1, 1)`, and the dual objective is not `C¹` there](goal). -/
theorem gapInverse_counterexample_atoms (b : Fin 2 → ℝ) :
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

/-- The supply `geomSupply` with each atom spread over a copy of the unit interval. -/
noncomputable abbrev spreadSupply : Measure (ℕ × I) := geomSupply.prod volume

/-- [The spread supply has no atoms](goal). -/
instance : NullSingletonClass spreadSupply where
  measure_singleton x := by
    rw [← Set.singleton_prod_singleton, Measure.prod_prod, measure_singleton x.2, mul_zero]

/-- **Theorem 16(i) fails as printed.** An item is a pair `(k, u)`, where `k` has probability
`2^{-(k+1)}` and `u` is uniform on `[0, 1]`, so the supply has no atoms. Buyer 1 values every item
at `1`, and buyer 0 values item `(k, u)` at `1 + 1/(k+1)`. At `β = (1, 1)` [the inverse bid gap has
a finite mean, but there is no neighborhood of `β` on which the dual objective is differentiable, so
it is not even `C¹` at `β`](goal). -/
theorem gapInverse_counterexample (b : Fin 2 → ℝ) :
    let v : Fin 2 → ℕ × I → ℝ := fun i θ => gapValue i θ.1
    ∫⁻ θ, (ENNReal.ofReal (bidGap (1 : Fin 2 → ℝ) (v · θ)))⁻¹ ∂spreadSupply ≠ ⊤ ∧
      (¬ ∀ᶠ β in 𝓝 (1 : Fin 2 → ℝ), DifferentiableAt ℝ (dualObjective spreadSupply v b) β) ∧
      ¬ ContDiffAt ℝ 1 (dualObjective spreadSupply v b) 1 := by
  intro v
  have e : dualObjective spreadSupply v b = dualObjective geomSupply gapValue b := by
    funext β
    have h := integral_fun_fst (μ := geomSupply) (ν := (volume : Measure I))
      fun k => topBid β (gapValue · k)
    rw [probReal_univ, one_smul] at h
    simp only [dualObjective, meanTopBid]
    rw [← h]
  obtain ⟨h1, h2, h3⟩ := gapInverse_counterexample_atoms b
  rw [e]
  refine ⟨?_, h2, h3⟩
  rwa [← (measurePreserving_fst (μ := geomSupply) (ν := (volume : Measure I))).lintegral_comp
    (Measurable.of_discrete (f := fun k =>
      (ENNReal.ofReal (bidGap (1 : Fin 2 → ℝ) (gapValue · k)))⁻¹))] at h1

/-! ### Lemma EC.1, first bullet -/

/-- The two coordinates of an item of the unit square, as the values of two buyers. -/
def squareValue : Fin 2 → I × I → ℝ := fun i θ => ![(θ.1 : ℝ), θ.2] i

theorem squareValue_bounded : IsBoundedValuation squareValue 1 where
  measurable i := by
    fin_cases i
    · exact measurable_subtypeVal.comp measurable_fst
    · exact measurable_subtypeVal.comp measurable_snd
  nonneg i θ := by
    fin_cases i
    · exact θ.1.2.1
    · exact θ.2.2.1
  le i θ := by
    fin_cases i
    · exact θ.1.2.2
    · exact θ.2.2.2

/-- [Under the uniform supply on the square, the dual objective is differentiable at every positive
`β`](goal), because ties have probability zero. -/
theorem differentiableAt_dualObjective_square (b : Fin 2 → ℝ) {β : Fin 2 → ℝ} (hβ : ∀ i, 0 < β i) :
    DifferentiableAt ℝ (dualObjective (volume : Measure (I × I)) squareValue b) β := by
  rw [differentiableAt_dualObjective_iff hβ]
  refine (hasFDerivAt_meanTopBid squareValue_bounded ?_).differentiableAt
  have hnull : (volume : Measure (I × I)) {θ | β 0 * θ.1 = β 1 * θ.2} = 0 := by
    rw [Measure.volume_eq_prod, Measure.measure_prod_null (measurableSet_eq_fun (by fun_prop)
      (by fun_prop))]
    refine .of_forall fun x => Set.Subsingleton.measure_zero (fun y hy z hz => ?_) _
    have h : β 1 * (y : ℝ) = β 1 * z := Eq.trans (Eq.symm hy) hz
    exact Subtype.ext (mul_left_cancel₀ (hβ 1).ne' h)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with θ hθ
  have hne : β 0 * (θ.1 : ℝ) ≠ β 1 * θ.2 := hθ
  have h1 : 0 ≤ β 0 * (θ.1 : ℝ) := mul_nonneg (hβ 0).le θ.1.2.1
  have h2 : 0 ≤ β 1 * (θ.2 : ℝ) := mul_nonneg (hβ 1).le θ.2.2.1
  left
  rcases hne.lt_or_gt with h | h
  · refine (sub_pos.mpr h).trans_le (le_bidGap (j := 1) ?_ fun k hk => ?_)
    · simp only [squareValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith
    · fin_cases k
      · simp [squareValue]
      · exact absurd rfl hk
  · refine (sub_pos.mpr h).trans_le (le_bidGap (j := 0) ?_ fun k hk => ?_)
    · simp only [squareValue, Matrix.cons_val_zero]; linarith
    · fin_cases k
      · exact absurd rfl hk
      · simp [squareValue]

/-- **The radius `bidGap / V` in Lemma EC.1 is too large.** Items are uniform on the unit square,
and their coordinates are the values of two buyers, so the values are at most `V = 1`. [The dual
objective is differentiable at every positive multiplier vector](goal:1), as the lemma requires of
`β` and `β'`. For `β = (2, 1)` and `β' = (1, 2)` there is [a set of items of positive
probability](goal:2) on which [the distance from `β` to `β'` is at most the gap divided by
`V`](goal:3), yet [buyer 0 wins at `β` and buyer 1 at `β'`: each bid function has a single
subgradient there, and the two differ](goal:4). -/
theorem winnerChange_counterexample :
    (∀ (b β : Fin 2 → ℝ), (∀ i, 0 < β i) →
      DifferentiableAt ℝ (dualObjective (volume : Measure (I × I)) squareValue b) β) ∧
    ∃ S : Set (I × I), 0 < volume S ∧ ∀ θ ∈ S,
      ‖(![1, 2] : Fin 2 → ℝ) - ![2, 1]‖ ≤ bidGap (![2, 1] : Fin 2 → ℝ) (squareValue · θ) / 1 ∧
      ∃ g g' : Fin 2 → ℝ, g ≠ g' ∧
        (∀ y, IsTopBidSubgradient (![2, 1] : Fin 2 → ℝ) (squareValue · θ) y ↔ y = g) ∧
        ∀ y, IsTopBidSubgradient (![1, 2] : Fin 2 → ℝ) (squareValue · θ) y ↔ y = g' := by
  refine ⟨fun b β => differentiableAt_dualObjective_square b, ?_⟩
  let p : I := ⟨9 / 10, by norm_num, by norm_num⟩
  let q : I := ⟨6 / 10, by norm_num, by norm_num⟩
  let r : I := ⟨8 / 10, by norm_num, by norm_num⟩
  refine ⟨Set.Ioi p ×ˢ Set.Ioo q r, ?_, ?_⟩
  · rw [Measure.volume_eq_prod, Measure.prod_prod, volume_Ioi, volume_Ioo]
    exact ENNReal.mul_pos (by norm_num [p]) (by norm_num [q, r])
  rintro θ ⟨h1, h2, h3⟩
  replace h1 : (9 / 10 : ℝ) < θ.1 := h1
  replace h2 : (6 / 10 : ℝ) < θ.2 := h2
  replace h3 : (θ.2 : ℝ) < 8 / 10 := h3
  have h4 : (θ.1 : ℝ) ≤ 1 := θ.1.2.2
  have hw := fun i => squareValue_bounded.nonneg i θ
  have hV := fun i => squareValue_bounded.le i θ
  have k1 : 1 ≤ bidGap (![2, 1] : Fin 2 → ℝ) (squareValue · θ) := by
    refine le_bidGap (j := 0) (by simp [squareValue]; linarith) fun k hk => ?_
    fin_cases k
    · exact absurd rfl hk
    · simp [squareValue]; linarith
  have k2 : 0 < bidGap (![1, 2] : Fin 2 → ℝ) (squareValue · θ) := by
    refine (by norm_num : (0 : ℝ) < 1 / 10).trans_le
      (le_bidGap (j := 1) (by simp [squareValue]; linarith) fun k hk => ?_)
    fin_cases k
    · simp [squareValue]; linarith
    · exact absurd rfl hk
  have e1 : topBidGrad (![2, 1] : Fin 2 → ℝ) (squareValue · θ) 1 = 0 := by
    rw [topBidGrad_eq_single (j := 0) fun k hk => by
      fin_cases k
      · exact absurd rfl hk
      · simp [squareValue]; linarith]
    simp
  have e2 : topBidGrad (![1, 2] : Fin 2 → ℝ) (squareValue · θ) 1 = θ.2 := by
    rw [topBidGrad_eq_single (j := 1) fun k hk => by
      fin_cases k
      · simp [squareValue]; linarith
      · exact absurd rfl hk]
    simp [squareValue]
  refine ⟨?_, topBidGrad (![2, 1] : Fin 2 → ℝ) (squareValue · θ),
    topBidGrad (![1, 2] : Fin 2 → ℝ) (squareValue · θ), fun h => ?_,
    fun y => ⟨fun hy => ?_, fun hy => ?_⟩,
    fun y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
  · rw [div_one]
    refine le_trans ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_) k1
    fin_cases i <;> norm_num
  rotate_left
  · exact hy.eq_topBidGrad hw hV (by simpa using zero_lt_one.trans_le k1)
  · rw [hy]
    exact isTopBidSubgradient_topBidGrad (fun i => by fin_cases i <;> norm_num) hw (by linarith)
  · exact hy.eq_topBidGrad hw hV (by simpa using k2)
  · rw [hy]
    exact isTopBidSubgradient_topBidGrad (fun i => by fin_cases i <;> norm_num) hw k2
  · have h5 := congrFun h 1
    rw [e1, e2] at h5
    linarith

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
