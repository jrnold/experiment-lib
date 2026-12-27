module

public import ExperimentLib.Economics.Market.Continuum.Duality
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# The subgradient of `∫ max_i β_i v_i` (Lemma 8)

## Main definitions

* `winner r`: the smallest index at which the vector `r` attains its maximum.
* `subgrad v β θ`: the vector with `v i θ` at the winner `i` of `β_i v_i(θ)`, and zero elsewhere.

## Main results

* `add_sum_subgrad_le`, `add_sum_integral_subgrad_le`: the subgradient inequalities at one item and
  for the integral.

## References

* [gao2021infinite]
-/

open MeasureTheory Finset ExperimentLib.Economics.Continuum

@[expose] public section

namespace ExperimentLib.GaoKroer

variable {n : ℕ} [NeZero n]

theorem exists_isMax (r : Fin n → ℝ) : (univ.filter fun i => ∀ j, r j ≤ r i).Nonempty := by
  obtain ⟨i, -, hi⟩ := exists_max_image univ r ⟨0, mem_univ 0⟩
  exact ⟨i, by simpa using hi⟩

/-- [The smallest index at which `r` attains its maximum](goal). -/
noncomputable def winner (r : Fin n → ℝ) : Fin n :=
  (univ.filter fun i => ∀ j, r j ≤ r i).min' (exists_isMax r)

theorem le_winner (r : Fin n → ℝ) (j : Fin n) : r j ≤ r (winner r) :=
  (mem_filter.1 (min'_mem _ (exists_isMax r))).2 j

theorem winner_eq_iff (r : Fin n → ℝ) (i : Fin n) :
    winner r = i ↔ (∀ j, r j ≤ r i) ∧ ∀ k, (∀ j, r j ≤ r k) → i ≤ k := by
  constructor
  · rintro rfl
    exact ⟨le_winner r, fun k hk => min'_le _ _ (by simpa using hk)⟩
  · rintro ⟨h1, h2⟩
    exact le_antisymm (min'_le _ _ (by simpa using h1)) (h2 _ (le_winner r))

theorem measurable_winner : Measurable (winner (n := n)) := by
  refine measurable_to_countable' fun i => ?_
  have : winner ⁻¹' {i} = {r : Fin n → ℝ | (∀ j, r j ≤ r i) ∧
      ∀ k, (∀ j, r j ≤ r k) → i ≤ k} := by
    ext r; simpa using winner_eq_iff r i
  rw [this]
  have hm (k : Fin n) : MeasurableSet {r : Fin n → ℝ | ∀ j, r j ≤ r k} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j =>
      measurableSet_le (measurable_pi_apply j) (measurable_pi_apply k)
  rw [Set.ofPred_and]
  refine (hm i).inter ?_
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun k => ?_
  by_cases h : i ≤ k
  · simp [h]
  · simp only [h, imp_false]
    exact (hm k).compl

variable {Θ : Type*}

/-- [The subgradient](goal) `v_{i*}(θ) e_{i*}`, where `i*` is the smallest maximizer of
`β_i v_i(θ)`. -/
noncomputable def subgrad (v : Fin n → Θ → ℝ) (β : Fin n → ℝ) (θ : Θ) (i : Fin n) : ℝ :=
  if winner (fun j => β j * v j θ) = i then v i θ else 0

theorem maxPrice_eq_winner (v : Fin n → Θ → ℝ) (β : Fin n → ℝ) (θ : Θ) :
    maxPrice v β θ = β (winner fun j => β j * v j θ) * v (winner fun j => β j * v j θ) θ :=
  le_antisymm (maxPrice_le fun i => le_winner (fun j => β j * v j θ) i) (le_maxPrice v β _ θ)

theorem sum_subgrad_mul (v : Fin n → Θ → ℝ) (β y : Fin n → ℝ) (θ : Θ) :
    ∑ i, subgrad v β θ i * y i =
      v (winner fun j => β j * v j θ) θ * y (winner fun j => β j * v j θ) := by
  simp [subgrad, ite_mul]

/-- **Lemma 8, one item.** [`subgrad v β θ` is a subgradient of `β ↦ max_i β_i v_i(θ)`](goal). -/
theorem add_sum_subgrad_le (v : Fin n → Θ → ℝ) (β β' : Fin n → ℝ) (θ : Θ) :
    maxPrice v β θ + ∑ i, subgrad v β θ i * (β' i - β i) ≤ maxPrice v β' θ := by
  rw [sum_subgrad_mul, maxPrice_eq_winner]
  have := le_maxPrice v β' (winner fun j => β j * v j θ) θ
  linarith

variable [MeasurableSpace Θ] {μ : Measure Θ} {v : Fin n → Θ → ℝ}

theorem integrable_subgrad (hv : ∀ i, Integrable (v i) μ) (β : Fin n → ℝ) (i : Fin n) :
    Integrable (fun θ => subgrad v β θ i) μ := by
  have hm : AEMeasurable (fun θ => winner fun j => β j * v j θ) μ :=
    measurable_winner.comp_aemeasurable
      (AEMeasurable.of_eval fun j => (hv j).aemeasurable.const_mul _)
  have : (fun θ => subgrad v β θ i) =
      ((fun θ => winner fun j => β j * v j θ) ⁻¹' {i}).indicator (v i) := by
    ext θ
    by_cases h : (winner fun j => β j * v j θ) = i <;> simp [subgrad, h]
  rw [this]
  exact (hv i).indicator₀ (hm.nullMeasurableSet_preimage (measurableSet_singleton i))

/-- **Lemma 8.** [`∫ subgrad v β` is a subgradient of `β ↦ ∫ max_i β_i v_i`](goal). -/
theorem add_sum_integral_subgrad_le (hv : ∀ i, Integrable (v i) μ) (β β' : Fin n → ℝ) :
    ∫ θ, maxPrice v β θ ∂μ + ∑ i, (∫ θ, subgrad v β θ i ∂μ) * (β' i - β i) ≤
      ∫ θ, maxPrice v β' θ ∂μ := by
  have hi (i) : Integrable (fun θ => subgrad v β θ i * (β' i - β i)) μ :=
    (integrable_subgrad hv β i).mul_const _
  simp only [← integral_mul_const]
  rw [← integral_finsetSum _ fun i _ => hi i,
    ← integral_add (integrable_maxPrice hv) (integrable_finsetSum _ fun i _ => hi i)]
  exact integral_mono ((integrable_maxPrice hv).add (integrable_finsetSum _ fun i _ => hi i))
    (integrable_maxPrice hv) fun θ => add_sum_subgrad_le v β β' θ

end ExperimentLib.GaoKroer
