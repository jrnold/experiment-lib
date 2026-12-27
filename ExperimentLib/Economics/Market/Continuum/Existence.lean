module

public import ExperimentLib.Economics.Market.Continuum.Fairness
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import PaperLib.MeasureTheory.Integral.LyapunovConvexity
public import PaperLib.Probability.Decision.WeakCompactness

/-!
# Existence of equilibria on a measure space of items

The utility vectors of feasible allocations form a compact convex set, for any finite measure on the
items. With an atomless measure, pure allocations attain all of them. So the Eisenberg–Gale program
and its dual have solutions, and an equilibrium exists.

Compactness comes from PaperLib's weak sequential compactness of `[0, 1]`-valued functions, and
purity from its form of the Lindenstrauss–Lyapunov theorem.

## Main definitions

* `pureUtilitySet`: the utility vectors of pure allocations.
* `reducedDual`: the dual objective with prices `max_i β i v i`.

## Main results

* `isCompact_utilitySet`, `pureUtilitySet_eq`: the utility set, and purification.
* `exists_isPrimalOptimal`, `exists_isPrimalOptimal_pure`: solutions of the Eisenberg–Gale program.
* `exists_dual_unique`, `existsUnique_reducedDual`: solutions of the dual, with unique multipliers.
* `exists_isEquilibrium`, `IsEquilibrium.utility_unique`.

## References

* Gao and Kroer, "Infinite-Dimensional Fisher Markets and Tractable Fair Division" (2021)
  [gao2021infinite].
-/

open MeasureTheory Finset Filter Topology ProbabilityTheory

@[expose] public section

namespace ExperimentLib.Economics.Continuum

variable {Θ ι : Type*} [MeasurableSpace Θ] [Fintype ι] {μ : Measure Θ}
  {v x : ι → Θ → ℝ} {B β : ι → ℝ} {p : Θ → ℝ}

/-- [The utility vectors of pure allocations](goal). -/
def pureUtilitySet (μ : Measure Θ) (v : ι → Θ → ℝ) : Set (ι → ℝ) :=
  {u | ∃ A : ι → Set Θ, (∀ i, MeasurableSet (A i)) ∧
    Pairwise (Function.onFun (AEDisjoint μ) A) ∧ ∀ i, u i = ∫ θ in A i, v i θ ∂μ}

/-- A feasible allocation agrees almost everywhere with a measurable one that [meets the constraints
everywhere](goal). -/
theorem IsFeasible.exists_measurable (hx : IsFeasible μ x) : ∃ y : ι → Θ → ℝ,
    (∀ i, Measurable (y i)) ∧ (∀ i θ, 0 ≤ y i θ) ∧ (∀ θ, ∑ i, y i θ ≤ 1) ∧
      ∀ i, x i =ᵐ[μ] y i := by
  classical
  set z : ι → Θ → ℝ := fun i => (hx.aesm i).mk (x i) with hz
  have hzm (i) : Measurable (z i) := (hx.aesm i).stronglyMeasurable_mk.measurable
  set G : Set Θ := (⋂ i, {θ | 0 ≤ z i θ}) ∩ {θ | ∑ i, z i θ ≤ 1} with hG
  have hGm : MeasurableSet G :=
    (MeasurableSet.iInter fun i => measurableSet_le measurable_const (hzm i)).inter
      (measurableSet_le (Finset.measurable_fun_sum _ fun i _ => hzm i) measurable_const)
  have hG0 {θ} (h : θ ∈ G) (i) : 0 ≤ z i θ := Set.mem_iInter.1 h.1 i
  refine ⟨fun i => G.indicator (z i), fun i => (hzm i).indicator hGm, fun i θ =>
    Set.indicator_apply_nonneg fun h => hG0 h i, fun θ => ?_, fun i => ?_⟩
  · by_cases h : θ ∈ G
    · simp only [Set.indicator_of_mem h]; exact h.2
    · simp [Set.indicator_of_notMem h]
  · filter_upwards [ae_all_iff.2 fun i => (hx.aesm i).ae_eq_mk, ae_all_iff.2 hx.nonneg,
      hx.sum_le] with θ h1 h2 h3
    have : θ ∈ G := ⟨Set.mem_iInter.2 fun i => (h1 i ▸ h2 i : 0 ≤ (hx.aesm i).mk (x i) θ), by
      simp only [h1] at h3; exact h3⟩
    rw [Set.indicator_of_mem this]
    exact h1 i

/-! ### Compactness -/

/-- Sequences of allocations [have a common weakly convergent subsequence](goal). -/
theorem exists_common_subseq [SigmaFinite μ] {y : ℕ → ι → Θ → ℝ}
    (hy : ∀ n i, IsRandomizedTest (y n i)) : ∃ (σ : ℕ → ℕ) (z : ι → Θ → ℝ), StrictMono σ ∧
      ∀ i, IsRandomizedTest (z i) ∧ ∀ w, Integrable w μ →
        Tendsto (fun k => ∫ θ, y (σ k) i θ * w θ ∂μ) atTop (𝓝 (∫ θ, z i θ * w θ ∂μ)) := by
  classical
  have key : ∀ s : Finset ι, ∃ (σ : ℕ → ℕ) (z : ι → Θ → ℝ), StrictMono σ ∧
      ∀ i ∈ s, IsRandomizedTest (z i) ∧ ∀ w, Integrable w μ →
        Tendsto (fun k => ∫ θ, y (σ k) i θ * w θ ∂μ) atTop (𝓝 (∫ θ, z i θ * w θ ∂μ)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨id, fun _ _ => 0, strictMono_id, by simp⟩
    | insert j s hj ih =>
      obtain ⟨σ, z, hσ, hz⟩ := ih
      obtain ⟨τ, zj, hτ, hzj, hlim⟩ :=
        exists_subseq_isRandomizedTest_tendsto_integral_mul μ fun n => hy (σ n) j
      refine ⟨σ ∘ τ, Function.update z j zj, hσ.comp hτ, fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [Function.update_self]
        exact ⟨hzj, fun w hw => hlim hw⟩
      · have hij : i ≠ j := fun h => hj (h ▸ hi)
        rw [Function.update_of_ne hij]
        exact ⟨(hz i hi).1, fun w hw => ((hz i hi).2 w hw).comp hτ.tendsto_atTop⟩
  obtain ⟨σ, z, hσ, hz⟩ := key univ
  exact ⟨σ, z, hσ, fun i => hz i (mem_univ i)⟩

/-- **The utility set is compact**, for [integrable values](hyp:hv) and any finite measure. -/
theorem isCompact_utilitySet [IsFiniteMeasure μ] (hv : ∀ i, Integrable (v i) μ) :
    IsCompact (utilitySet μ v) := by
  rw [isCompact_iff_isSeqCompact]
  intro u hu
  have hu' (n) : ∃ y : ι → Θ → ℝ, (∀ i, IsRandomizedTest (y i)) ∧ (∀ θ, ∑ i, y i θ ≤ 1) ∧
      ∀ i, u n i = ∫ θ, y i θ * v i θ ∂μ := by
    obtain ⟨x, hx, he⟩ := hu n
    obtain ⟨y, hm, h0, h1, hxy⟩ := hx.exists_measurable
    refine ⟨y, fun i => isRandomizedTest_iff.2 ⟨hm i, fun θ => ⟨h0 i θ, ?_⟩⟩, h1, fun i => ?_⟩
    · exact (single_le_sum (f := fun j => y j θ) (fun j _ => h0 j θ) (mem_univ i)).trans (h1 θ)
    · rw [he, pair_congr (hxy i)]
      simp only [pair, mul_comm]
  choose y hy hy1 hyu using hu'
  obtain ⟨σ, z, hσ, hz⟩ := exists_common_subseq (μ := μ) hy
  have hz1 (i) := isRandomizedTest_iff.1 (hz i).1
  have hy' (n i) := isRandomizedTest_iff.1 (hy n i)
  have hzi (i) : Integrable (z i) μ := Integrable.of_bound
    (hz1 i).1.aestronglyMeasurable 1 (.of_forall fun θ => by
      rw [Real.norm_of_nonneg ((hz1 i).2 θ).1]; exact ((hz1 i).2 θ).2)
  have hyi (n i) : Integrable (y n i) μ := Integrable.of_bound
    (hy' n i).1.aestronglyMeasurable 1 (.of_forall fun θ => by
      rw [Real.norm_of_nonneg ((hy' n i).2 θ).1]; exact ((hy' n i).2 θ).2)
  have hfeas : IsFeasible μ z := by
    refine ⟨fun i => (hzi i).aestronglyMeasurable, fun i => .of_forall fun θ => ((hz1 i).2 θ).1,
      ae_le_of_forall_setIntegral_le (integrable_finsetSum _ fun i _ => hzi i)
        (integrable_const _) fun S hS _ => ?_⟩
    have hind (f : Θ → ℝ) : ∫ θ, f θ * S.indicator 1 θ ∂μ = ∫ θ in S, f θ ∂μ := by
      rw [← integral_indicator hS]
      exact integral_congr_ae (.of_forall fun θ => by by_cases h : θ ∈ S <;> simp [h])
    have hlim : Tendsto (fun k => ∑ i, ∫ θ in S, y (σ k) i θ ∂μ) atTop
        (𝓝 (∑ i, ∫ θ in S, z i θ ∂μ)) := by
      refine tendsto_finsetSum _ fun i _ => ?_
      simp only [← hind]
      exact (hz i).2 _ ((integrable_const (1 : ℝ)).indicator hS)
    rw [integral_finsetSum _ fun i _ => (hzi i).integrableOn]
    refine le_of_tendsto' hlim fun k => ?_
    rw [← integral_finsetSum _ fun i _ => (hyi _ i).integrableOn]
    exact integral_mono (integrable_finsetSum _ fun i _ => (hyi _ i).integrableOn)
      (integrable_const _) fun θ => hy1 _ θ
  refine ⟨fun i => pair μ (v i) (z i), ⟨z, hfeas, fun i => rfl⟩, σ, hσ, ?_⟩
  rw [tendsto_pi_nhds]
  intro i
  have := (hz i).2 _ (hv i)
  simp only [Function.comp, hyu, pair]
  simpa only [mul_comm (v i _)] using this

/-! ### Purification -/

/-- **Purification.** On an atomless finite measure space, [pure allocations attain every feasible
utility vector](goal). -/
theorem pureUtilitySet_eq [IsFiniteMeasure μ] [IsAtomless μ] (hv : ∀ i, Integrable (v i) μ) :
    utilitySet μ v = pureUtilitySet μ v := by
  classical
  apply Set.Subset.antisymm
  · rintro u ⟨x, hx, he⟩
    obtain ⟨y, hm, h0, h1, hxy⟩ := hx.exists_measurable
    set e := Fintype.equivFin ι with hedef
    set n := Fintype.card ι
    -- one index per buyer, and the last one for leftovers
    set V : Fin (n + 1) → Θ → ι → ℝ := fun j => Fin.lastCases (motive := fun _ => Θ → ι → ℝ)
      (fun _ => 0) (fun j θ => Pi.single (e.symm j) (v (e.symm j) θ)) j with hV
    set L : Θ → Fin (n + 1) → ℝ := fun θ j => Fin.lastCases (motive := fun _ => ℝ)
      (1 - ∑ i, y i θ) (fun j => y (e.symm j) θ) j with hL
    have hVi (j) : Integrable (V j) μ := by
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simp only [hV, Fin.lastCases_last]
        exact integrable_zero _ _ _
      · simp only [hV, Fin.lastCases_castSucc]
        refine Integrable.of_eval fun i => ?_
        by_cases h : i = e.symm j
        · subst h; simpa using hv _
        · simp [Pi.single_eq_of_ne h]
    have hLm : Measurable L := by
      refine Measurable.of_eval fun j => ?_
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simp only [hL, Fin.lastCases_last]
        exact measurable_const.sub (Finset.measurable_fun_sum _ fun i _ => hm i)
      · simp only [hL, Fin.lastCases_castSucc]
        exact hm _
    obtain ⟨s, hs, hsi, hse⟩ := exists_measurable_simplex_partition_integral_eq μ V hVi hLm
      (fun θ j => by
        refine Fin.lastCases ?_ (fun j => ?_) j
        · simp only [hL, Fin.lastCases_last]; exact sub_nonneg.2 (h1 θ)
        · simp only [hL, Fin.lastCases_castSucc]; exact h0 _ θ)
      (fun θ => by
        rw [Fin.sum_univ_castSucc]
        simp only [hL, Fin.lastCases_last, Fin.lastCases_castSucc]
        rw [Equiv.sum_comp e.symm fun i => y i θ]
        ring)
    refine ⟨fun i => s ⁻¹' {(e i).castSucc}, fun i => hs (measurableSet_singleton _),
      fun i j hij => ?_, fun i => ?_⟩
    · refine (Set.disjoint_left.2 fun θ h h' => hij ?_).aedisjoint
      exact e.injective (Fin.castSucc_injective _ (Eq.trans (Eq.symm h) h'))
    · have hR : Integrable (fun θ => ∑ j, L θ j • V j θ) μ := by
        refine integrable_finsetSum _ fun j _ => ?_
        refine (hVi j).bdd_smul (φ := fun θ => L θ j) 1
          ((measurable_pi_apply j).comp hLm).aestronglyMeasurable (.of_forall fun θ => ?_)
        refine Fin.lastCases ?_ (fun j => ?_) j
        · simp only [hL, Fin.lastCases_last]
          have := sum_nonneg fun i (_ : i ∈ univ) => h0 i θ
          rw [Real.norm_of_nonneg (sub_nonneg.2 (h1 θ))]
          linarith
        · simp only [hL, Fin.lastCases_castSucc]
          rw [Real.norm_of_nonneg (h0 _ θ)]
          exact (single_le_sum (f := fun j => y j θ) (fun j _ => h0 j θ)
            (mem_univ _)).trans (h1 θ)
      have h2 := congrFun hse i
      rw [eval_integral fun i => hsi.eval i, eval_integral fun i => hR.eval i] at h2
      rw [he, pair_congr (hxy i), pair, ← integral_indicator (hs (measurableSet_singleton _))]
      calc ∫ θ, v i θ * y i θ ∂μ = ∫ θ, (∑ j, L θ j • V j θ) i ∂μ := by
            refine integral_congr_ae (.of_forall fun θ => ?_)
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            rw [Fin.sum_univ_castSucc]
            simp only [hL, hV, Fin.lastCases_last, Fin.lastCases_castSucc, Pi.zero_apply, mul_zero,
              add_zero]
            rw [sum_eq_single (e i)]
            · simp [mul_comm]
            · intro j _ hj
              rw [Pi.single_eq_of_ne, mul_zero]
              intro h
              exact hj (by rw [h, Equiv.apply_symm_apply])
            · simp
        _ = ∫ θ, V (s θ) θ i ∂μ := h2.symm
        _ = _ := by
            refine integral_congr_ae (.of_forall fun θ => ?_)
            change V (s θ) θ i = _
            by_cases h : s θ = (e i).castSucc
            · rw [Set.indicator_of_mem (show θ ∈ s ⁻¹' {(e i).castSucc} from h), h]
              simp [hV]
            · rw [Set.indicator_of_notMem (show θ ∉ s ⁻¹' {(e i).castSucc} from h)]
              revert h
              generalize s θ = q
              refine Fin.lastCases ?_ (fun j => ?_) q
              · intro _; simp [hV]
              · intro h
                simp only [hV, Fin.lastCases_castSucc]
                refine Pi.single_eq_of_ne (fun h' => h ?_) _
                rw [h', Equiv.apply_symm_apply]
  · rintro u ⟨A, hA, hd, he⟩
    exact ⟨pureAlloc A, (isPure_pureAlloc hA hd).isFeasible, fun i => by
      rw [pair_pureAlloc hA, he]⟩

/-! ### Solutions of the programs -/

/-- **The Eisenberg–Gale program has a solution**, for any finite measure. -/
theorem exists_isPrimalOptimal [IsFiniteMeasure μ] (hv : IsValuations μ v) (hB : ∀ i, 0 < B i) :
    ∃ x, IsPrimalOptimal μ v B x := by
  have hcont : Continuous fun u : ι → ℝ => ∏ i, u i ^ B i :=
    continuous_finsetProd _ fun i _ => (continuous_apply i).rpow_const fun _ => Or.inr (hB i).le
  set c : ι → ℝ := fun _ => 1 / (Fintype.card ι + 1 : ℝ) with hc
  have hc0 : 0 < 1 / (Fintype.card ι + 1 : ℝ) := by positivity
  have hfe : IsFeasible μ fun i _ => c i := isFeasible_const (fun _ => hc0.le) (by
    simp only [hc, sum_const, card_univ, nsmul_eq_mul]
    rw [mul_one_div, div_le_one (by positivity)]
    linarith)
  have hce (i) : pair μ (v i) (fun _ => c i) = c i * ∫ θ, v i θ ∂μ := pair_const _
  obtain ⟨u, ⟨x, hx, hu⟩, hmax⟩ := (isCompact_utilitySet hv.integrable).exists_isMaxOn
    ⟨_, _, hfe, fun i => rfl⟩ hcont.continuousOn
  obtain rfl : u = fun i => pair μ (v i) (x i) := funext hu
  have hprod : 0 < ∏ i, pair μ (v i) (x i) ^ B i :=
    (prod_pos fun i _ => Real.rpow_pos_of_pos (by
      rw [hce]; exact mul_pos hc0 (hv.pos i)) (B i)).trans_le (hmax ⟨_, hfe, fun i => rfl⟩)
  have hpos (i) : 0 < pair μ (v i) (x i) := by
    refine lt_of_le_of_ne (pair_nonneg (hv.nonneg i) (hx.nonneg i)) fun h0 => hprod.ne' ?_
    exact prod_eq_zero (mem_univ i) (by rw [← h0, Real.zero_rpow (hB i).ne'])
  refine ⟨x, hx, hpos, fun y hy hypos => ?_⟩
  have := Real.log_le_log (prod_pos fun i _ => Real.rpow_pos_of_pos (hypos i) (B i))
    (hmax ⟨y, hy, fun i => rfl⟩)
  rwa [Real.log_prod fun i _ => (Real.rpow_pos_of_pos (hypos i) _).ne',
    Real.log_prod fun i _ => (Real.rpow_pos_of_pos (hpos i) _).ne',
    sum_congr rfl fun i _ => Real.log_rpow (hypos i) (B i),
    sum_congr rfl fun i _ => Real.log_rpow (hpos i) (B i)] at this

/-- An allocation with the utilities of a solution is a solution. -/
theorem IsPrimalOptimal.of_pair_eq (h : IsPrimalOptimal μ v B x) {y : ι → Θ → ℝ}
    (hy : IsFeasible μ y) (he : ∀ i, pair μ (v i) (y i) = pair μ (v i) (x i)) :
    IsPrimalOptimal μ v B y := by
  refine ⟨hy, fun i => he i ▸ h.pos i, fun z hz hz' => (h.max z hz hz').trans (le_of_eq ?_)⟩
  simp only [primalObj, he]

/-- **The Eisenberg–Gale program has a pure solution** on an atomless finite measure space. -/
theorem exists_isPrimalOptimal_pure [IsFiniteMeasure μ] [IsAtomless μ] (hv : IsValuations μ v)
    (hB : ∀ i, 0 < B i) : ∃ x, IsPrimalOptimal μ v B x ∧ IsPure μ x := by
  obtain ⟨x, hx⟩ := exists_isPrimalOptimal hv hB
  have hu : (fun i => pair μ (v i) (x i)) ∈ pureUtilitySet μ v :=
    pureUtilitySet_eq hv.integrable ▸ ⟨x, hx.feasible, fun i => rfl⟩
  obtain ⟨A, hA, hd, he⟩ := hu
  exact ⟨pureAlloc A, hx.of_pair_eq (isPure_pureAlloc hA hd).isFeasible fun i => by
    rw [pair_pureAlloc hA]; exact (he i).symm, isPure_pureAlloc hA hd⟩

/-- **The dual has a solution**, [with unique multipliers `β > 0` and almost everywhere unique
prices `max_i β i v i`](goal). -/
theorem exists_dual_unique [Nonempty ι] [IsFiniteMeasure μ] (hv : IsValuations μ v)
    (hB : ∀ i, 0 < B i) : ∃ β : ι → ℝ, (∀ i, 0 < β i) ∧ IsDualOptimal μ v B (maxPrice v β) β ∧
      ∀ p' β', IsDualOptimal μ v B p' β' → β' = β ∧ p' =ᵐ[μ] maxPrice v β := by
  obtain ⟨x, hx⟩ := exists_isPrimalOptimal hv hB
  have hd := hx.isDualOptimal hv hB
  refine ⟨_, hd.pos, hd, fun p' β' h => ?_⟩
  obtain ⟨rfl, hp⟩ := hx.dual_unique h hv hB
  exact ⟨rfl, hp⟩

/-- [The dual objective as a function of the multipliers alone](goal),
`∫ max_i β i v i - ∑ B i log β i`. -/
noncomputable def reducedDual (μ : Measure Θ) (v : ι → Θ → ℝ) (B β : ι → ℝ) : ℝ :=
  dualObj μ B (maxPrice v β) β

/-- [The reduced dual has exactly one minimizer over positive multipliers](goal). -/
theorem existsUnique_reducedDual [Nonempty ι] [IsFiniteMeasure μ] (hv : IsValuations μ v)
    (hB : ∀ i, 0 < B i) : ∃! β : ι → ℝ, (∀ i, 0 < β i) ∧
      ∀ β' : ι → ℝ, (∀ i, 0 < β' i) → reducedDual μ v B β ≤ reducedDual μ v B β' := by
  obtain ⟨β, hβ, hd, huniq⟩ := exists_dual_unique hv hB
  have hf {β' : ι → ℝ} (h : ∀ i, 0 < β' i) :=
    isDualFeasible_maxPrice hv.integrable hv.nonneg fun i => (h i).le
  refine ⟨β, ⟨hβ, fun β' h => hd.min _ _ (hf h) h⟩, fun β' ⟨h, hmin⟩ => ?_⟩
  exact (huniq _ _ ⟨hf h, h, fun p'' β'' h1 h2 =>
    (hmin β hβ).trans (hd.min p'' β'' h1 h2)⟩).1

/-- **An equilibrium exists**, for any finite measure. -/
theorem exists_isEquilibrium [Nonempty ι] [IsFiniteMeasure μ] (hv : IsValuations μ v)
    (hB : ∀ i, 0 < B i) : ∃ x p, IsEquilibrium μ v B x p := by
  obtain ⟨x, hx⟩ := exists_isPrimalOptimal hv hB
  exact ⟨x, _, (isEquilibrium_iff_isOptimal hv hB).2 ⟨hx, _, hx.isDualOptimal hv hB⟩⟩

/-- [All equilibria give the same utilities](goal). -/
theorem IsEquilibrium.utility_unique [Nonempty ι] {x' : ι → Θ → ℝ} {p' : Θ → ℝ}
    (h : IsEquilibrium μ v B x p) (h' : IsEquilibrium μ v B x' p') (hv : IsValuations μ v)
    (hB : ∀ i, 0 < B i) (i : ι) : pair μ (v i) (x i) = pair μ (v i) (x' i) := by
  obtain ⟨hP, β, hd⟩ := (isEquilibrium_iff_isOptimal hv hB).1 h
  have hP' := ((isEquilibrium_iff_isOptimal hv hB).1 h').1
  rw [(hP.isKKT_of_isDualOptimal hd hv hB).utility, (hP'.isKKT_of_isDualOptimal hd hv hB).utility]

/-- **Atoms rule out pure solutions.** [With one item and two buyers, the Eisenberg–Gale program has
a solution but no pure one](goal). -/
theorem exists_no_pure_solution : ∃ (μ : Measure Unit) (_ : IsFiniteMeasure μ)
    (v : Fin 2 → Unit → ℝ) (B : Fin 2 → ℝ), IsValuations μ v ∧ (∀ i, 0 < B i) ∧
      (∃ x, IsPrimalOptimal μ v B x) ∧ ¬ ∃ x, IsPrimalOptimal μ v B x ∧ IsPure μ x := by
  have hv : IsValuations (Measure.dirac ()) (fun (_ : Fin 2) (_ : Unit) => (1 : ℝ)) :=
    ⟨fun _ => integrable_const _, fun _ => .of_forall fun _ => zero_le_one, fun _ => by simp⟩
  refine ⟨Measure.dirac (), inferInstance, _, fun _ => 1, hv, fun _ => one_pos,
    exists_isPrimalOptimal hv fun _ => one_pos, ?_⟩
  rintro ⟨x, hx, A, hA, hd, he⟩
  have hmem (i) : () ∈ A i := by
    by_contra h
    have := hx.pos i
    rw [pair_congr (he i)] at this
    simp [pair, h] at this
  have := hd (show (0 : Fin 2) ≠ 1 by decide)
  simp [Function.onFun, AEDisjoint, hmem] at this

end ExperimentLib.Economics.Continuum
