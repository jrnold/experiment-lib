module

public import ExperimentLib.Papers.GaoKroer.Linear
public import ExperimentLib.Papers.GaoKroer.StochasticDualAveraging
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProductMeasure

/-!
# A market that meets the hypotheses of Theorem 9

Two buyers with budgets `1/2` value items in `[0, 1]` at `v₁ θ = 1` and `v₂ θ = 2 θ`, and the items
are independent and uniform.

## Main results

* `exists_sdaSetting`: the setting of Theorem 9 holds in this market.
* `integral_sq_dist_witness`: both bounds of Theorem 9, applied to it.

## References

* [gao2021infinite]
-/

open MeasureTheory ProbabilityTheory ExperimentLib.Economics.Continuum

@[expose] public section

namespace ExperimentLib.GaoKroer

instance : IsProbabilityMeasure (interval 0 1) := ⟨by simp [interval]⟩

/-- Two buyers with values `1` and `2 θ`. -/
noncomputable def twoValues : Fin 2 → ℝ → ℝ := lin ![0, 2] ![1, 0]

/-- The items: independent and uniform on `[0, 1]`. -/
noncomputable def itemLaw : Measure (ℕ → ℝ) := Measure.infinitePi fun _ => interval 0 1

instance : IsProbabilityMeasure itemLaw := by unfold itemLaw; infer_instance

/-- [The setting of Theorem 9 holds in the two-buyer market, with items independent and uniform and
the start `(1, 1)`](goal). -/
theorem exists_sdaSetting : ∃ (β : ℕ → (ℕ → ℝ) → Fin 2 → ℝ) (p : ℝ → ℝ) (βs : Fin 2 → ℝ),
    SDASetting itemLaw (interval 0 1) twoValues (fun _ => 1 / 2) (fun t ω => ω t) β p βs := by
  have hm (i) : Measurable (twoValues i) := by
    unfold twoValues lin; fun_prop
  have h1 (i) : ∫ θ, twoValues i θ ∂interval 0 1 = 1 := by
    have := setIntegral_lin (![0, 2]) (![1, 0]) i (zero_le_one (α := ℝ))
    refine this.trans ?_
    fin_cases i <;> norm_num [lam]
  have h0 (i) : ∀ᵐ θ ∂interval 0 1, 0 ≤ twoValues i θ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
    fin_cases i <;> simp [twoValues, lin, hθ.1]
  have h2 (i) : MemLp (twoValues i) 2 (interval 0 1) := by
    refine MemLp.of_bound (hm i).aestronglyMeasurable 2 ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
    rw [Real.norm_eq_abs, abs_le]
    obtain ⟨h3, h4⟩ := hθ
    fin_cases i <;> simp only [twoValues, lin, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;> constructor <;> linarith
  have hv : IsValuations (interval 0 1) twoValues :=
    ⟨fun i => (h2 i).integrable one_le_two, h0, fun i => by rw [h1]; exact one_pos⟩
  have hB : ∀ _ : Fin 2, (0 : ℝ) < 1 / 2 := fun _ => by norm_num
  obtain ⟨x, hx⟩ := exists_isPrimalOptimal hv hB
  have hd := hx.isDualOptimal hv hB
  exact ⟨fun t ω => (sdaState twoValues (fun _ => 1 / 2) (fun _ => 1) ω t).2, _, _, hB,
    by norm_num, hm, h0, h2, h1, fun t => measurePreserving_eval_infinitePi _ t,
    iIndepFun_infinitePi (X := fun _ θ => θ) fun _ => measurable_id, ⟨_, fun _ => rfl⟩,
    fun ω => isSDA_sdaState hB (fun _ => by norm_num) (fun _ => by norm_num) ω, hd⟩

/-- **Theorem 9 has an instance.** [Both bounds, for every `t ≥ 1`, in the two-buyer
market](goal). -/
theorem integral_sq_dist_witness : ∃ (β : ℕ → (ℕ → ℝ) → Fin 2 → ℝ) (p : ℝ → ℝ) (βs : Fin 2 → ℝ),
    SDASetting itemLaw (interval 0 1) twoValues (fun _ => 1 / 2) (fun t ω => ω t) β p βs ∧
    ∀ t : ℕ, 1 ≤ t →
      ∫ ω, sqDist (β (t - 1) ω) βs ∂itemLaw ≤ (6 + Real.log t) / t *
        (secondMoment (interval 0 1) twoValues / modulus (fun _ : Fin 2 => 1 / 2) ^ 2) ∧
      ∫ ω, sqDist (fun i => 1 / (t : ℝ) * ∑ r ∈ Finset.range t, β r ω i) βs ∂itemLaw ≤
        (6 * (1 + Real.log t) + 1 / 2 * Real.log t ^ 2) / t *
        (secondMoment (interval 0 1) twoValues / modulus (fun _ : Fin 2 => 1 / 2) ^ 2) := by
  obtain ⟨β, p, βs, h⟩ := exists_sdaSetting
  exact ⟨β, p, βs, h, fun t ht => ⟨integral_sq_dist_le h ht, integral_sq_dist_average_le h ht⟩⟩

end ExperimentLib.GaoKroer
