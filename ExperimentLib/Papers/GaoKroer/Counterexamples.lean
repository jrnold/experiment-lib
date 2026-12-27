module

public import ExperimentLib.Papers.GaoKroer.Interval

/-!
# Counterexamples to statements of Gao and Kroer

## Main results

* `pareto_not_equilibrium`: a Pareto optimal allocation that no budgets support (Lemma 6).

Buyers are numbered from 1 in the text, as in the paper; the Lean indices start at 0.

## References

* [gao2021infinite]
-/

open MeasureTheory Finset Filter ExperimentLib.Economics.Continuum

@[expose] public section

namespace ExperimentLib.GaoKroer

/-! ### Lemma 6: a Pareto optimal allocation without supporting budgets -/

/-- [Values `4 (1 - 2θ)₊` and `1`](goal). -/
noncomputable def vPareto : Fin 2 → ℝ → ℝ :=
  ![(Set.Iic (1 / 2)).indicator fun θ => -8 * θ + 4, fun _ => 1]

/-- [Buyer 1 gets the left half and buyer 2 the right half](goal). -/
noncomputable def xPareto : Fin 2 → ℝ → ℝ :=
  ![(Set.Iic (1 / 2)).indicator 1, (Set.Ioi (1 / 2)).indicator 1]

theorem vPareto_zero_of_le {θ : ℝ} (h : θ ≤ 1 / 2) : vPareto 0 θ = -8 * θ + 4 :=
  Set.indicator_of_mem (s := Set.Iic (1 / 2 : ℝ)) h fun θ => -8 * θ + 4

theorem xPareto_zero_of_le {θ : ℝ} (h : θ ≤ 1 / 2) : xPareto 0 θ = 1 :=
  Set.indicator_of_mem (s := Set.Iic (1 / 2 : ℝ)) h _

theorem xPareto_one_of_le {θ : ℝ} (h : θ ≤ 1 / 2) : xPareto 1 θ = 0 :=
  Set.indicator_of_notMem (s := Set.Ioi (1 / 2 : ℝ)) (not_lt.2 h) _

theorem xPareto_one_of_lt {θ : ℝ} (h : 1 / 2 < θ) : xPareto 1 θ = 1 :=
  Set.indicator_of_mem (s := Set.Ioi (1 / 2 : ℝ)) h _

theorem setIntegral_left_vPareto :
    ∫ θ in Set.Iic (1 / 2), (-8 * θ + 4) ∂interval 0 1 = 1 := by
  rw [interval, Measure.restrict_restrict measurableSet_Iic,
    show Set.Iic (1 / 2 : ℝ) ∩ Set.Icc 0 1 = Set.Icc 0 (1 / 2) by
      ext θ; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
      constructor <;> intro h <;> refine ⟨?_, ?_⟩ <;> grind,
    setIntegral_linear (by norm_num)]
  norm_num

theorem isValuations_vPareto : IsValuations (interval 0 1) vPareto ∧
    ∀ i, ∫ θ, vPareto i θ ∂interval 0 1 = 1 := by
  have h0 : ∫ θ, vPareto 0 θ ∂interval 0 1 = 1 :=
    (integral_indicator measurableSet_Iic).trans setIntegral_left_vPareto
  have h1 : ∫ θ, vPareto 1 θ ∂interval 0 1 = 1 := by simp [vPareto, interval]
  have h : ∀ i, ∫ θ, vPareto i θ ∂interval 0 1 = 1 := Fin.forall_fin_two.2 ⟨h0, h1⟩
  refine ⟨⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩, fun i => ?_⟩, h⟩
  · exact (integrable_linear _ _ _ _).indicator measurableSet_Iic
  · exact integrable_const _
  · refine .of_forall fun θ => ?_
    by_cases h : θ ≤ 1 / 2
    · rw [vPareto_zero_of_le h]; linarith
    · exact (Set.indicator_of_notMem (s := Set.Iic (1 / 2 : ℝ)) h fun θ => -8 * θ + 4).ge
  · exact .of_forall fun θ => zero_le_one
  · rw [h i]; exact one_pos

theorem pair_xPareto : pair (interval 0 1) (vPareto 0) (xPareto 0) = 1 ∧
    pair (interval 0 1) (vPareto 1) (xPareto 1) = 1 / 2 := by
  constructor
  · refine (pair_indicator measurableSet_Iic.nullMeasurableSet).trans
      (Eq.trans (integral_congr_ae ?_) setIntegral_left_vPareto)
    filter_upwards [ae_restrict_mem measurableSet_Iic] with θ hθ
    exact vPareto_zero_of_le hθ
  · refine (pair_indicator measurableSet_Ioi.nullMeasurableSet).trans ?_
    rw [interval, Measure.restrict_restrict measurableSet_Ioi,
      show Set.Ioi (1 / 2 : ℝ) ∩ Set.Icc 0 1 = Set.Ioc (1 / 2) 1 by
        ext θ; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
        constructor <;> intro h <;> refine ⟨?_, ?_⟩ <;> grind]
    simp [vPareto]
    norm_num

theorem isPure_xPareto : IsPure (interval 0 1) xPareto := by
  refine ⟨![Set.Iic (1 / 2), Set.Ioi (1 / 2)],
    Fin.forall_fin_two.2 ⟨measurableSet_Iic, measurableSet_Ioi⟩, fun i j hij => ?_,
    Fin.forall_fin_two.2 ⟨EventuallyEq.rfl, EventuallyEq.rfl⟩⟩
  have hd : Disjoint (Set.Iic (1 / 2 : ℝ)) (Set.Ioi (1 / 2)) := by
    rw [Set.disjoint_left]
    intro θ h h'
    exact absurd h (not_le.2 h')
  fin_cases i <;> fin_cases j <;> simp only [Function.onFun] <;>
    first | exact absurd rfl hij | exact hd.aedisjoint | exact hd.symm.aedisjoint

theorem isParetoOptimal_xPareto : IsParetoOptimal (interval 0 1) vPareto xPareto := by
  obtain ⟨hv, h1⟩ := isValuations_vPareto
  obtain ⟨e0, e1⟩ := pair_xPareto
  refine ⟨isPure_xPareto.isFeasible, fun ⟨y, hy, hle, i, hlt⟩ => ?_⟩
  have hy0 : pair (interval 0 1) (vPareto 0) (y 0) = 1 := by
    refine le_antisymm ?_ (e0.symm.le.trans (hle 0))
    refine (pair_mono_right (hy.isBundle 0) (isBundle_const zero_le_one) (hv.integrable 0)
      (hv.nonneg 0) (hy.le_one 0)).trans ?_
    rw [pair_const, h1, one_mul]
  have hz : pair (interval 0 1) (vPareto 0) (fun θ => 1 - y 0 θ) = 0 := by
    have hi := (hy.isBundle 0).integrable_mul (hv.integrable 0)
    simp only [pair, mul_sub, mul_one]
    rw [integral_sub (hv.integrable 0) hi, h1]
    exact sub_eq_zero.2 hy0.symm
  have hz' := (integral_eq_zero_iff_of_nonneg_ae
    (by filter_upwards [hv.nonneg 0, hy.le_one 0] with θ h h' using
      mul_nonneg h (sub_nonneg.2 h'))
    (((hv.integrable 0).sub ((hy.isBundle 0).integrable_mul (hv.integrable 0))).congr
      (.of_forall fun θ => by simp only [Pi.sub_apply]; ring))).1 hz
  have hne : ∀ᵐ θ ∂interval 0 1, θ ≠ 1 / 2 :=
    ae_restrict_of_ae (by simp [ae_iff, measure_singleton])
  have hy1 : pair (interval 0 1) (vPareto 1) (y 1) ≤ 1 / 2 := by
    rw [← e1]
    refine pair_mono_right (hy.isBundle 1) (isPure_xPareto.isFeasible.isBundle 1)
      (hv.integrable 1) (hv.nonneg 1) ?_
    filter_upwards [hz', hy.sum_le, hne, hy.le_one 1] with θ h2 h3 h4 h5
    by_cases hθ : θ ≤ 1 / 2
    · have hlt : 0 < -8 * θ + 4 := by linarith [lt_of_le_of_ne hθ h4]
      have h6 : y 0 θ = 1 := by
        simp only [vPareto_zero_of_le hθ, Pi.zero_apply, mul_eq_zero, hlt.ne', false_or] at h2
        linarith
      rw [Fin.sum_univ_two] at h3
      rw [xPareto_one_of_le hθ]
      linarith
    · rwa [xPareto_one_of_lt (not_le.1 hθ)]
  have hno : ∀ i, ¬ pair (interval 0 1) (vPareto i) (xPareto i) <
      pair (interval 0 1) (vPareto i) (y i) :=
    Fin.forall_fin_two.2 ⟨by rw [e0, hy0]; exact lt_irrefl _, by rw [e1]; exact not_lt.2 hy1⟩
  exact hno i hlt

/-- **Lemma 6 is false as stated.** [On `[0, 1]` with normalized values `4 (1 - 2θ)₊` and `1`,
giving each buyer one half is pure and Pareto optimal, but no nonnegative budgets and prices make it
an equilibrium allocation](goal). -/
theorem pareto_not_equilibrium : ∃ v x : Fin 2 → ℝ → ℝ,
    IsValuations (interval 0 1) v ∧ (∀ i, ∫ θ, v i θ ∂interval 0 1 = 1) ∧
      IsPure (interval 0 1) x ∧ IsParetoOptimal (interval 0 1) v x ∧
      ¬ ∃ (B : Fin 2 → ℝ) (p : ℝ → ℝ), (∀ i, 0 ≤ B i) ∧ IsEquilibrium (interval 0 1) v B x p := by
  obtain ⟨hv, h1⟩ := isValuations_vPareto
  obtain ⟨e0, e1⟩ := pair_xPareto
  refine ⟨vPareto, xPareto, hv, h1, isPure_xPareto, isParetoOptimal_xPareto, ?_⟩
  rintro ⟨B, p, hB, h⟩
  have a0 := ae_eq_of_mem_demand (hv.integrable 0) h.price_int h.price_nonneg (hB 0)
    (h.mem_demand 0) (by rw [e0]; exact one_pos)
  have a1 := mul_le_of_mem_demand (hv.integrable 1) h.price_int h.price_nonneg (hB 1)
    (h.mem_demand 1)
  rw [e0] at a0
  rw [e1] at a1
  have hB1 : B 1 = 0 := by
    by_contra hne
    have hpos : 0 < B 1 := lt_of_le_of_ne (hB 1) (Ne.symm hne)
    have hq : 0 < B 1 / (8 * (B 0 + 1)) := div_pos hpos (by linarith [hB 0])
    obtain ⟨θ, ⟨hθ1, hθ2⟩, h2, h3⟩ := exists_mem_Ioo_of_ae (l := 0) (h := 1)
      (a := max 0 (1 / 2 - B 1 / (8 * (B 0 + 1)))) (b := 1 / 2)
      (max_lt (by norm_num) (by linarith)) (le_max_left _ _) (by norm_num) (a0.and a1)
    have hθ : 1 / 2 - B 1 / (8 * (B 0 + 1)) < θ := (le_max_right _ _).trans_lt hθ1
    have h4 := h2 (by rw [xPareto_zero_of_le hθ2.le]; exact one_ne_zero)
    rw [one_mul, vPareto_zero_of_le hθ2.le] at h4
    rw [h4, show vPareto 1 θ = 1 from rfl, mul_one] at h3
    have h5 : (1 / 2 - θ) * (8 * (B 0 + 1)) < B 1 := by
      rw [← lt_div_iff₀ (by linarith [hB 0])]
      linarith
    nlinarith [hB 0]
  have hc := cost_eq_of_mem_demand (hv.integrable 1) h.price_int h.price_nonneg (hB 1)
    (h.mem_demand 1) (by rw [e1]; norm_num)
  have := pair_eq_zero_of_mem_demand (hv.nonneg 1) (hB 1) (h.mem_demand 1) (h.mem_demand 1).1
    (hc.trans hB1)
  rw [e1] at this
  norm_num at this

end ExperimentLib.GaoKroer
