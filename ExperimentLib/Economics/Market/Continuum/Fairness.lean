module

public import ExperimentLib.Economics.Market.Continuum.Duality

/-!
# Efficiency, fairness, and pure equilibria on a measure space of items

## Main definitions

* `IsParetoOptimal`, `IsEnvyFree`, `IsProportional`: efficiency and budget-weighted fairness.
* `pureAlloc`: the allocation that gives buyer `i` the set `A i`.

## Main results

* `IsEquilibrium.isParetoOptimal`, `IsEquilibrium.isEnvyFree`, `IsEquilibrium.isProportional`.
* `IsEquilibrium.bounds`: bounds on utilities and multipliers of a normalized market.
* `exists_isEquilibrium_pureAlloc_iff`: a test for pure equilibrium allocations.
* `IsPrimalOptimal.pureAlloc_prices`: the prices that support a pure solution.

## References

* Gao and Kroer, "Infinite-Dimensional Fisher Markets and Tractable Fair Division" (2021)
  [gao2021infinite].
-/

open MeasureTheory Finset Filter

@[expose] public section

namespace ExperimentLib.Economics.Continuum

variable {Θ ι : Type*} [MeasurableSpace Θ] [Fintype ι] {μ : Measure Θ}
  {v x y : ι → Θ → ℝ} {B β : ι → ℝ} {p : Θ → ℝ}

/-- [Pareto optimality](goal): feasible, and no feasible allocation is at least as good for every
buyer and better for one. -/
def IsParetoOptimal (μ : Measure Θ) (v x : ι → Θ → ℝ) : Prop :=
  IsFeasible μ x ∧ ¬ ∃ y, IsFeasible μ y ∧ (∀ i, pair μ (v i) (x i) ≤ pair μ (v i) (y i)) ∧
    ∃ i, pair μ (v i) (x i) < pair μ (v i) (y i)

/-- [Budget-weighted envy-freeness](goal): `⟨v i, x j⟩ / B j ≤ ⟨v i, x i⟩ / B i`. -/
def IsEnvyFree (μ : Measure Θ) (v : ι → Θ → ℝ) (B : ι → ℝ) (x : ι → Θ → ℝ) : Prop :=
  ∀ i j, pair μ (v i) (x j) / B j ≤ pair μ (v i) (x i) / B i

/-- [Proportionality](goal): each buyer gets at least the value of the share `B i / ∑ B` of
everything. -/
def IsProportional (μ : Measure Θ) (v : ι → Θ → ℝ) (B : ι → ℝ) (x : ι → Θ → ℝ) : Prop :=
  ∀ i, B i / (∑ j, B j) * ∫ θ, v i θ ∂μ ≤ pair μ (v i) (x i)

/-- [Total prices equal total budgets](goal). -/
theorem IsEquilibrium.integral_price (h : IsEquilibrium μ v B x p) (hv : IsValuations μ v)
    (hB : ∀ i, 0 < B i) : ∫ θ, p θ ∂μ = ∑ i, B i := by
  have h0 : pair μ p (fun θ => 1 - ∑ i, x i θ) = 0 := h.clears
  rw [pair_leftover h.price_int h.feasible, sum_congr rfl fun i _ => h.cost_eq hv hB i] at h0
  linarith

/-- [An equilibrium allocation is Pareto optimal](goal). -/
theorem IsEquilibrium.isParetoOptimal (h : IsEquilibrium μ v B x p) (hv : IsValuations μ v)
    (hB : ∀ i, 0 < B i) : IsParetoOptimal μ v x := by
  refine ⟨h.feasible, fun ⟨y, hy, hle, i, hlt⟩ => ?_⟩
  have hu := h.pos hv hB
  have hd := h.isDualFeasible hv hB
  have h1 (j) : multiplier μ v B x j * pair μ (v j) (y j) ≤ pair μ p (y j) := by
    rw [← pair_const_mul_left]
    exact pair_mono_left (hy.isBundle j) ((hv.integrable j).const_mul _) h.price_int (hd.le j)
  have h2 : ∑ j, B j < ∑ j, multiplier μ v B x j * pair μ (v j) (y j) := by
    have e (j) : B j = multiplier μ v B x j * pair μ (v j) (x j) :=
      (div_mul_cancel₀ _ (hu j).ne').symm
    have hm (j) : 0 < multiplier μ v B x j := div_pos (hB j) (hu j)
    rw [sum_congr rfl fun j _ => e j]
    exact sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hle j) (hm j).le)
      ⟨i, mem_univ i, mul_lt_mul_of_pos_left hlt (hm i)⟩
  have h3 := pair_leftover h.price_int hy
  have h4 := pair_nonneg h.price_nonneg hy.isBundle_leftover.nonneg
  have h5 := h.integral_price hv hB
  linarith [sum_le_sum fun j (_ : j ∈ univ) => h1 j]

/-- [An equilibrium allocation is envy-free](goal). -/
theorem IsEquilibrium.isEnvyFree (h : IsEquilibrium μ v B x p) (hv : IsValuations μ v)
    (hB : ∀ i, 0 < B i) : IsEnvyFree μ v B x := by
  intro i j
  have hc : 0 < B i / B j := div_pos (hB i) (hB j)
  have := (h.mem_demand i).2.2 _ ((h.feasible.isBundle j).const_mul hc.le)
    (by rw [pair_const_mul, h.cost_eq hv hB, div_mul_cancel₀ _ (hB j).ne'])
  rw [pair_const_mul] at this
  rw [div_le_div_iff₀ (hB j) (hB i)]
  rw [div_mul_eq_mul_div, div_le_iff₀ (hB j)] at this
  linarith

/-- [An equilibrium allocation is proportional](goal). -/
theorem IsEquilibrium.isProportional (h : IsEquilibrium μ v B x p) (hv : IsValuations μ v)
    (hB : ∀ i, 0 < B i) : IsProportional μ v B x := by
  intro i
  have hS : 0 < ∑ j, B j := sum_pos (fun j _ => hB j) ⟨i, mem_univ i⟩
  have := (h.mem_demand i).2.2 _ (isBundle_const (div_pos (hB i) hS).le)
    (by rw [pair_const, h.integral_price hv hB, div_mul_cancel₀ _ hS.ne'])
  rwa [pair_const] at this

/-- **Bounds in a normalized market.** With [budgets](hyp:hB1) and [values](hyp:hv1) that sum to
one, [prices total one, and utilities and multipliers lie between `B i` and one](goal). -/
theorem IsEquilibrium.bounds (h : IsEquilibrium μ v B x p) (hv : IsValuations μ v)
    (hB : ∀ i, 0 < B i) (hB1 : ∑ i, B i = 1) (hv1 : ∀ i, ∫ θ, v i θ ∂μ = 1) :
    ∫ θ, p θ ∂μ = 1 ∧ ∀ i, B i ≤ pair μ (v i) (x i) ∧ pair μ (v i) (x i) ≤ 1 ∧
      B i ≤ multiplier μ v B x i ∧ multiplier μ v B x i ≤ 1 := by
  refine ⟨(h.integral_price hv hB).trans hB1, fun i => ?_⟩
  have h1 : B i ≤ pair μ (v i) (x i) := by simpa [hB1, hv1] using h.isProportional hv hB i
  have h2 : pair μ (v i) (x i) ≤ 1 := by
    refine (pair_mono_right (h.feasible.isBundle i) (isBundle_const zero_le_one)
      (hv.integrable i) (hv.nonneg i) (h.feasible.le_one i)).trans ?_
    rw [pair_const, hv1, one_mul]
  have hu := h.pos hv hB i
  exact ⟨h1, h2, by rw [multiplier, le_div_iff₀ hu]; nlinarith [hB i],
    by rwa [multiplier, div_le_one hu]⟩

/-! ### Pure allocations -/

variable {A : ι → Set Θ}

/-- [The allocation that gives buyer `i` the set `A i`](goal). -/
noncomputable def pureAlloc (A : ι → Set Θ) (i : ι) : Θ → ℝ := (A i).indicator 1

omit [Fintype ι] in
theorem isPure_pureAlloc (hA : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (Function.onFun (AEDisjoint μ) A)) : IsPure μ (pureAlloc A) :=
  ⟨A, hA, hd, fun _ => EventuallyEq.rfl⟩

omit [Fintype ι] in
theorem pair_pureAlloc {w : Θ → ℝ} (hA : ∀ i, MeasurableSet (A i)) (i : ι) :
    pair μ w (pureAlloc A i) = ∫ θ in A i, w θ ∂μ :=
  pair_indicator (hA i).nullMeasurableSet

/-- The unsold items of a pure allocation. -/
theorem leftover_pureAlloc (hd : Pairwise (Function.onFun (AEDisjoint μ) A)) :
    (fun θ => 1 - ∑ i, pureAlloc A i θ) =ᵐ[μ] (⋃ i, A i)ᶜ.indicator 1 := by
  have : ∀ᵐ θ ∂μ, ∀ i j, i ≠ j → ¬(θ ∈ A i ∧ θ ∈ A j) := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    by_cases hij : i = j
    · simp [hij]
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hd hij)] with θ h _ using h
  filter_upwards [this] with θ h
  by_cases hi : ∃ i, θ ∈ A i
  · obtain ⟨i, hi⟩ := hi
    have h1 : ∑ i, pureAlloc A i θ = pureAlloc A i θ := sum_eq_single i
      (fun j _ hj => Set.indicator_of_notMem (fun hj' => h j i hj ⟨hj', hi⟩) _) (by simp)
    rw [h1, Set.indicator_of_notMem (by simpa using ⟨i, hi⟩)]
    simp [pureAlloc, hi]
  · push Not at hi
    rw [Set.indicator_of_mem (by simpa using hi)]
    simp [pureAlloc, Set.indicator_of_notMem (hi _)]

/-- **Test for a pure equilibrium.** For measurable, almost disjoint sets `A i`, [`A` is an
equilibrium allocation exactly when every buyer has positive value for `A i` and, with
`β i = B i / v i (A i)` and `p = max_i β i v i`, prices are `β i v i` on `A i` and zero on
leftovers. Then `p` are equilibrium prices](goal). -/
theorem exists_isEquilibrium_pureAlloc_iff [Nonempty ι] (hv : IsValuations μ v)
    (hB : ∀ i, 0 < B i) (hA : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (Function.onFun (AEDisjoint μ) A)) :
    let β : ι → ℝ := fun i => B i / ∫ θ in A i, v i θ ∂μ
    ((∃ p, IsEquilibrium μ v B (pureAlloc A) p) ↔ (∀ i, 0 < ∫ θ in A i, v i θ ∂μ) ∧
      (∀ i, ∀ᵐ θ ∂μ, θ ∈ A i → maxPrice v β θ = β i * v i θ) ∧
        ∫ θ in (⋃ i, A i)ᶜ, maxPrice v β θ ∂μ = 0) ∧
    ((∃ p, IsEquilibrium μ v B (pureAlloc A) p) →
      IsEquilibrium μ v B (pureAlloc A) (maxPrice v β)) := by
  intro β
  have hβ : β = multiplier μ v B (pureAlloc A) := funext fun i => by
    rw [multiplier, pair_pureAlloc hA]
  have hU : NullMeasurableSet (⋃ i, A i)ᶜ μ := (MeasurableSet.iUnion hA).compl.nullMeasurableSet
  have hx := (isPure_pureAlloc hA hd).isFeasible
  have h1 : (∃ p, IsEquilibrium μ v B (pureAlloc A) p) → (∀ i, 0 < ∫ θ in A i, v i θ ∂μ) ∧
      (∀ i, ∀ᵐ θ ∂μ, θ ∈ A i → maxPrice v β θ = β i * v i θ) ∧
        ∫ θ in (⋃ i, A i)ᶜ, maxPrice v β θ ∂μ = 0 := by
    rintro ⟨p, h⟩
    have hp := h.price_eq hv hB
    rw [← hβ] at hp
    refine ⟨fun i => pair_pureAlloc (μ := μ) (w := v i) hA i ▸ h.pos hv hB i, fun i => ?_, ?_⟩
    · filter_upwards [hp, (h.isKKT hv hB).ae_eq hv.integrable hx (h.isDualFeasible hv hB) i]
        with θ h1 h2 hθ
      rw [← h1, h2 (by simp [pureAlloc, hθ]), hβ]
    · rw [← pair_indicator hU, ← pair_congr (leftover_pureAlloc hd), ← h.clears]
      exact integral_congr_ae (by filter_upwards [hp] with θ h; rw [h])
  have h2 : ((∀ i, 0 < ∫ θ in A i, v i θ ∂μ) ∧
      (∀ i, ∀ᵐ θ ∂μ, θ ∈ A i → maxPrice v β θ = β i * v i θ) ∧
        ∫ θ in (⋃ i, A i)ᶜ, maxPrice v β θ ∂μ = 0) →
      IsEquilibrium μ v B (pureAlloc A) (maxPrice v β) := by
    rintro ⟨hpos, hwin, h0⟩
    have hβ0 (i) : 0 < β i := div_pos (hB i) (hpos i)
    refine IsKKT.isEquilibrium (β := β) ⟨?_, fun i => ?_, fun i => ?_⟩ hv.integrable hx
      (isDualFeasible_maxPrice hv.integrable hv.nonneg fun i => (hβ0 i).le) hβ0
    · rw [pair_congr (leftover_pureAlloc hd), pair_indicator hU, h0]
    · rw [pair_pureAlloc hA, div_div_cancel₀ (hB i).ne']
    · refine integral_eq_zero_of_ae ?_
      filter_upwards [hwin i] with θ h
      by_cases hθ : θ ∈ A i
      · simp [h hθ]
      · simp [pureAlloc, hθ]
  exact ⟨⟨h1, fun h => ⟨_, h2 h⟩⟩, fun h => h2 (h1 h)⟩

theorem setIntegral_price_eq (S : Set Θ) (hv : ∀ i, Integrable (v i) μ)
    (hA : ∀ i, MeasurableSet (A i)) (h : ∀ᵐ θ ∂μ, p θ = ∑ i, β i * (v i θ * pureAlloc A i θ)) :
    ∫ θ in S, p θ ∂μ = ∑ i, β i * ∫ θ in S ∩ A i, v i θ ∂μ := by
  have e (i) : (fun θ => v i θ * pureAlloc A i θ) = (A i).indicator (v i) := by
    ext θ
    by_cases hθ : θ ∈ A i <;> simp [pureAlloc, hθ]
  rw [integral_congr_ae (ae_restrict_of_ae h), integral_finsetSum _ fun i _ => by
    refine Integrable.const_mul ?_ _
    rw [e]
    exact ((hv i).indicator (hA i)).integrableOn]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, e, setIntegral_indicator (hA i)]

/-- **Prices that support a pure solution.** For [a pure solution of the Eisenberg–Gale
program](hyp:h), with `β i = B i / v i (A i)` and `p = max_i β i v i`, [buyer `i` has the largest
`β i v i` on `A i`; `p(S) = ∑ β i v i (S ∩ A i)`; and `(p, β)` solves the dual and satisfies the KKT
conditions](goal). -/
theorem IsPrimalOptimal.pureAlloc_prices [Nonempty ι] (h : IsPrimalOptimal μ v B (pureAlloc A))
    (hv : IsValuations μ v) (hB : ∀ i, 0 < B i) (hA : ∀ i, MeasurableSet (A i)) :
    let β : ι → ℝ := fun i => B i / ∫ θ in A i, v i θ ∂μ
    (∀ i j, ∀ᵐ θ ∂μ, θ ∈ A i → β j * v j θ ≤ β i * v i θ) ∧
      (∀ S, MeasurableSet S →
        ∫ θ in S, maxPrice v β θ ∂μ = ∑ i, β i * ∫ θ in S ∩ A i, v i θ ∂μ) ∧
      IsDualOptimal μ v B (maxPrice v β) β ∧ IsKKT μ v B (pureAlloc A) (maxPrice v β) β := by
  intro β
  have hβ : multiplier μ v B (pureAlloc A) = β := funext fun i => by
    rw [multiplier, pair_pureAlloc hA]
  have hk := h.isKKT hv hB
  have hd := h.isDualOptimal hv hB
  rw [hβ] at hk hd
  refine ⟨fun i j => ?_, fun S _ => ?_, hd, hk⟩
  · filter_upwards [hk.ae_eq hv.integrable h.feasible hd.feasible i] with θ h' hθ
    rw [← h' (by simp [pureAlloc, hθ])]
    exact le_maxPrice v β j θ
  · exact setIntegral_price_eq S hv.integrable hA
      (hk.price_eq_sum hv.integrable h.feasible hd.feasible)

/-- **Fair division.** At [a pure equilibrium with equal budgets `1/n`](hyp:h), [the division is
Pareto optimal and envy-free; every share costs `1/n`; no set costing at most `1/n` is worth more to
buyer `i` than `A i`; and `p(S) = (1/n) ∑ v i (S ∩ A i) / v i (A i)`](goal). -/
theorem IsEquilibrium.fair_division [Nonempty ι] (hv : IsValuations μ v)
    (hA : ∀ i, MeasurableSet (A i))
    (h : IsEquilibrium μ v (fun _ => 1 / (Fintype.card ι : ℝ)) (pureAlloc A) p) :
    IsParetoOptimal μ v (pureAlloc A) ∧
      (∀ i j, ∫ θ in A j, v i θ ∂μ ≤ ∫ θ in A i, v i θ ∂μ) ∧
      (∀ i, ∫ θ in A i, p θ ∂μ = 1 / Fintype.card ι) ∧
      (∀ i S, MeasurableSet S → ∫ θ in S, p θ ∂μ ≤ 1 / Fintype.card ι →
        ∫ θ in S, v i θ ∂μ ≤ ∫ θ in A i, v i θ ∂μ) ∧
      ∀ S, MeasurableSet S → ∫ θ in S, p θ ∂μ = 1 / Fintype.card ι *
        ∑ i, (∫ θ in S ∩ A i, v i θ ∂μ) / ∫ θ in A i, v i θ ∂μ := by
  have hn : 0 < 1 / (Fintype.card ι : ℝ) := by
    have : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
    positivity
  have hB : ∀ _ : ι, 0 < 1 / (Fintype.card ι : ℝ) := fun _ => hn
  refine ⟨h.isParetoOptimal hv hB, fun i j => ?_, fun i => ?_, fun i S hS hc => ?_,
    fun S _ => ?_⟩
  · have := h.isEnvyFree hv hB i j
    rwa [pair_pureAlloc hA, pair_pureAlloc hA, div_le_div_iff_of_pos_right hn] at this
  · rw [← pair_pureAlloc hA, h.cost_eq hv hB]
  · have := (h.mem_demand i).2.2 _ (isBundle_indicator hS.nullMeasurableSet)
      (by rwa [pair_indicator hS.nullMeasurableSet])
    rwa [pair_indicator hS.nullMeasurableSet, pair_pureAlloc hA] at this
  · rw [setIntegral_price_eq S hv.integrable hA
      ((h.isKKT hv hB).price_eq_sum hv.integrable h.feasible (h.isDualFeasible hv hB)), mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [multiplier, pair_pureAlloc hA]
    ring

end ExperimentLib.Economics.Continuum
