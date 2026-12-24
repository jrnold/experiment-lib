module

public import ExperimentLib.Papers.DengLuChen.Examples
public import ExperimentLib.Papers.DengLuChen.IteratedLog
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Satisfiability witnesses

Deng, Lu & Chen (arXiv:1602.05549v1): each theorem applied to a concrete model, with every
hypothesis discharged.

* **Normal data** (`Simulation`): the design of the paper's Section 3.2 simulation, one-sided. The
  observations are independent `N(0, 1)` under `H₀` and `N(1/5, 1)` under `H₁`, and the test stops
  the first time `BF_t ≥ 9`, or at `N = 100`.
* **Two flips**: the coin of `Examples.lean`, where the events `{BF_τ = K}` have positive
  probability, so that the identities for single values of the Bayes factor are not trivial.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

open ExperimentLib.Statistics.Sequential (IsIIDNormal)

namespace ExperimentLib
namespace DengLuChen
namespace WitnessApplied

/-! ### Normal data, stopping the first time `BF_t ≥ 9` or at `N = 100` -/

namespace Simulation

/-- The observations: the coordinates of `ℕ → ℝ`. -/
abbrev X : ℕ → (ℕ → ℝ) → ℝ := fun i x => x i

/-- The information in the first `n` observations. -/
abbrev F : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)) :=
  obsFiltration X (isIIDNormal_model 0).meas

/-- The Bayes factor of `N(1/5, 1)` against `N(0, 1)`. -/
noncomputable abbrev B : ℕ → (ℕ → ℝ) → ℝ := normalBF (1 / 5) X

/-- The stopping rule: the first `t ≥ 1` with `BF_t ≥ 9`, or `100`. -/
noncomputable abbrev τ : (ℕ → ℝ) → WithTop ℕ :=
  fun ω => min (firstTime (fun t => {ω | 1 ≤ t ∧ 9 ≤ B t ω}) ω) ((100 : ℕ) : WithTop ℕ)

/-- Equation (3) on the model: `B` is the Bayes factor of the observed path. -/
theorem isBayesFactor : IsBayesFactor F (normalModel 0) (normalModel (1 / 5)) B :=
  isBayesFactor_normal (isIIDNormal_model 0) (isIIDNormal_model (1 / 5))

theorem isStoppingTime : MeasureTheory.IsStoppingTime F τ :=
  (isStoppingTime_firstTime (fun t => (MeasurableSet.const (1 ≤ t)).inter
    (isBayesFactor.measurable t measurableSet_Ici)) 100).2

theorem finite {μ : Measure (ℕ → ℝ)} : ∀ᵐ ω ∂μ, τ ω ≠ ⊤ :=
  ae_of_all _ fun _ => ((min_le_right _ _).trans_lt (WithTop.coe_lt_top 100)).ne

/-- Theorem 1 (and the Important Remark) on the model, for every function `f` of the data seen at
`τ`. -/
theorem integral_stopped {f : (ℕ → ℝ) → ℝ} (hf : Measurable[isStoppingTime.measurableSpace] f) :
    ∫ ω, f ω ∂normalModel (1 / 5) = ∫ ω, f ω * stoppedValue B τ ω ∂normalModel 0 :=
  isBayesFactor.integral_stopped isStoppingTime finite finite hf

/-- The change of measure on the model, for the event that the test stops with `BF_τ ≥ 9`. -/
theorem change_of_measure :
    normalModel (1 / 5) ({ω | 9 ≤ stoppedValue B τ ω} ∩ {ω | τ ω ≠ ⊤})
      = ∫⁻ ω in {ω | 9 ≤ stoppedValue B τ ω} ∩ {ω | τ ω ≠ ⊤},
          ENNReal.ofReal (stoppedValue B τ ω) ∂normalModel 0 :=
  isBayesFactor.change_of_measure isStoppingTime
    (isBayesFactor.measurable_stopped isStoppingTime measurableSet_Ici)

/-- Theorem 1 on the model, with prior odds 1:1. -/
theorem posterior :
    (jointLaw (1 / 2) (normalModel 0) (normalModel (1 / 5)))[hyp true |
        MeasurableSpace.comap (fun x : Bool × (ℕ → ℝ) => postOddsAt (1 / 2) B τ x.2) inferInstance]
      =ᵐ[jointLaw (1 / 2) (normalModel 0) (normalModel (1 / 5))]
        fun x => postOddsAt (1 / 2) B τ x.2 / (1 + postOddsAt (1 / 2) B τ x.2) :=
  (isBayesFactor.posterior_eq isStoppingTime finite finite (by norm_num) (by norm_num)).1

/-- Equation (2) on the model, with prior odds 1:1. -/
theorem posterior_odds :
    ∀ᵐ x ∂jointLaw (1 / 2) (normalModel 0) (normalModel (1 / 5)),
      (jointLaw (1 / 2) (normalModel 0) (normalModel (1 / 5)))[hyp true |
          MeasurableSpace.comap (fun x : Bool × (ℕ → ℝ) => postOddsAt (1 / 2) B τ x.2)
            inferInstance] x
        / (jointLaw (1 / 2) (normalModel 0) (normalModel (1 / 5)))[hyp false |
          MeasurableSpace.comap (fun x : Bool × (ℕ → ℝ) => postOddsAt (1 / 2) B τ x.2)
            inferInstance] x
        = postOddsAt (1 / 2) B τ x.2 :=
  isBayesFactor.posterior_odds_eq isStoppingTime finite finite (by norm_num) (by norm_num)

/-- Equation (1) on the model after 100 observations, with prior odds 1:1. -/
theorem bayes_rule :
    ∀ᵐ x ∂jointLaw (1 / 2) (normalModel 0) (normalModel (1 / 5)),
      (jointLaw (1 / 2) (normalModel 0) (normalModel (1 / 5)))[hyp true | (F 100).comap Prod.snd] x
        / (jointLaw (1 / 2) (normalModel 0) (normalModel (1 / 5)))[hyp false |
            (F 100).comap Prod.snd] x
        = 1 / 2 / (1 - 1 / 2) * B 100 x.2 :=
  isBayesFactor.bayes_rule 100 (by norm_num) (by norm_num)

/-- Section 3.2 on the model: rejecting at posterior odds 9 keeps the false discovery rate at most
`1/(1 + 9)`. -/
theorem fdr :
    (jointLaw (1 / 2) (normalModel 0) (normalModel (1 / 5))).real
        {x | x.1 = false ∧ τ x.2 ≠ ⊤ ∧ 9 ≤ postOddsAt (1 / 2) B τ x.2}
      / (jointLaw (1 / 2) (normalModel 0) (normalModel (1 / 5))).real
        {x | τ x.2 ≠ ⊤ ∧ 9 ≤ postOddsAt (1 / 2) B τ x.2} ≤ 1 / (1 + 9) :=
  isBayesFactor.fdr_le isStoppingTime (by norm_num) (by norm_num) (by norm_num)

/-- The Bayes factor as a ratio of densities, for a single observation seen at every time. -/
theorem density {ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ))}
    (hℱ : ∀ t, ℱ t = MeasurableSpace.comap (X 0) inferInstance) :
    IsBayesFactor ℱ (normalModel 0) (normalModel (1 / 5))
      (fun _ ω => gaussianPDFReal (1 / 5) 1 (X 0 ω) / gaussianPDFReal 0 1 (X 0 ω)) :=
  isBayesFactor_density (D := fun _ => X 0) (fun _ => measurable_pi_apply 0) hℱ
    (ν := fun _ => volume) (p := fun _ => gaussianPDFReal 0 1)
    (q := fun _ => gaussianPDFReal (1 / 5) 1) (fun _ => measurable_gaussianPDFReal _ _)
    (fun _ => measurable_gaussianPDFReal _ _) (fun _ => gaussianPDFReal_nonneg _ _)
    (fun _ => gaussianPDFReal_nonneg _ _)
    (fun _ => ae_of_all _ fun x h => absurd h (gaussianPDFReal_pos 0 1 x one_ne_zero).ne')
    (fun _ => by rw [(isIIDNormal_model 0).law 0, gaussianReal_of_var_ne_zero _ one_ne_zero]; rfl)
    (fun _ => by
      rw [(isIIDNormal_model (1 / 5)).law 0, gaussianReal_of_var_ne_zero _ one_ne_zero]; rfl)

end Simulation

/-! ### Two flips -/

namespace Flips

/-- The information in the flips seen by time `t`. -/
def F : Filtration ℕ (inferInstance : MeasurableSpace Coin.Ω2) where
  seq t := MeasurableSpace.comap (Coin.obs t) ⊤
  mono' s t hst := by
    set g : Option Bool × Option Bool → Option Bool × Option Bool :=
      fun p => if s = 0 then (none, none) else if s = 1 then (p.1, none) else p
    have e : Coin.obs s = g ∘ Coin.obs t := by
      funext ω
      simp only [Coin.obs, g, Function.comp_apply]
      split_ifs <;> first | rfl | omega
    change MeasurableSpace.comap (Coin.obs s) ⊤ ≤ MeasurableSpace.comap (Coin.obs t) ⊤
    rw [e, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono le_top
  le' _ := fun _ _ => MeasurableSet.of_discrete

/-- `H₀`: two fair flips. -/
noncomputable abbrev P₀ : Measure Coin.Ω2 := weightMeasure Coin.μ₀

/-- `H₁`: two independent flips with heads probability `3/4`. -/
noncomputable abbrev P₁ : Measure Coin.Ω2 := weightMeasure Coin.μ₁

/-- The Bayes factor of the flips seen by time `t`. -/
noncomputable abbrev B : ℕ → Coin.Ω2 → ℝ := bf Coin.obs Coin.μ₀ Coin.μ₁

/-- Stop after the first flip if it is heads, otherwise after the second. -/
abbrev τ : Coin.Ω2 → WithTop ℕ := fun ω => (Coin.stop ω : WithTop ℕ)

theorem μ₁_nonneg (ω : Coin.Ω2) : 0 ≤ Coin.μ₁ ω := by
  obtain ⟨a, b⟩ := ω
  cases a <;> cases b <;> norm_num [Coin.μ₁, Coin.q]

theorem isBayesFactor : IsBayesFactor F P₀ P₁ B :=
  isBayesFactor_finite (fun _ => rfl) Coin.μ₀_nonneg μ₁_nonneg Coin.ac

theorem isStoppingTime : MeasureTheory.IsStoppingTime F τ :=
  isStoppingTime_of_path (fun _ => rfl) Coin.stop_isStoppingTime

theorem finite {μ : Measure Coin.Ω2} : ∀ᵐ ω ∂μ, τ ω ≠ ⊤ :=
  ae_of_all _ fun _ => WithTop.natCast_ne_top _

theorem first_heads : P₀.real {ω | ω.1 = true} = 1 / 2 := by
  rw [weightMeasure_real Coin.μ₀_nonneg]
  simp only [Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool]
  norm_num [Coin.μ₀]

theorem stopped_eq : {ω | stoppedValue B τ ω = 3 / 2} = {ω | ω.1 = true} := by
  ext ω
  have : stoppedValue B τ ω = bfStop Coin.obs Coin.μ₀ Coin.μ₁ Coin.stop ω := stoppedValue_of_eq rfl
  simp only [Set.mem_ofPred_eq, this, Coin.bfStop_stop]
  obtain ⟨a, b⟩ := ω
  cases a <;> cases b <;> norm_num

theorem first_eq : {ω | B 1 ω = 3 / 2} = {ω | ω.1 = true} := by
  ext ω
  simp only [Set.mem_ofPred_eq, Coin.bf_one]
  obtain ⟨a, b⟩ := ω
  cases a <;> norm_num

theorem time_eq : {ω | B 1 ω = 3 / 2 ∧ τ ω = (1 : ℕ)} = {ω | ω.1 = true} := by
  ext ω
  have : τ ω = (1 : ℕ) ↔ ω.1 = true := by
    obtain ⟨a, b⟩ := ω
    cases a <;> simp [τ, Coin.stop]
  have h1 : B 1 ω = 3 / 2 ↔ ω.1 = true := Set.ext_iff.1 first_eq ω
  simp only [Set.mem_ofPred_eq, this, h1, and_self]

/-- Equation (5) on two flips: `P(BF_τ = 3/2 | H₀) = 1/2`, and the ratio is `3/2`. -/
theorem atom : P₀.real {ω | stoppedValue B τ ω = 3 / 2} = 1 / 2 ∧
    P₁.real {ω | stoppedValue B τ ω = 3 / 2} / P₀.real {ω | stoppedValue B τ ω = 3 / 2}
      = 3 / 2 := by
  have h0 : P₀.real {ω | stoppedValue B τ ω = 3 / 2} = 1 / 2 := by rw [stopped_eq, first_heads]
  exact ⟨h0, (isBayesFactor.atom_eq isStoppingTime finite finite (3 / 2)).2 (by
    rw [h0]; norm_num)⟩

/-- Equation (6) on two flips at `t = 1`: `P(BF_1 = 3/2 | H₀) = 1/2` and
`P(BF_1 = 3/2 | H₁) = 3/2 · 1/2`. -/
theorem atom_fixed : P₀.real {ω | B 1 ω = 3 / 2} = 1 / 2 ∧
    P₁.real {ω | B 1 ω = 3 / 2} = 3 / 2 * (1 / 2) := by
  have h0 : P₀.real {ω | B 1 ω = 3 / 2} = 1 / 2 := by rw [first_eq, first_heads]
  exact ⟨h0, by rw [isBayesFactor.atom_fixed_eq 1 (3 / 2), h0]⟩

/-- Equation (7) on two flips at `t = 1`. -/
theorem atom_time : P₀.real {ω | B 1 ω = 3 / 2 ∧ τ ω = (1 : ℕ)} = 1 / 2 ∧
    P₁.real {ω | B 1 ω = 3 / 2 ∧ τ ω = (1 : ℕ)} = 3 / 2 * (1 / 2) := by
  have h0 : P₀.real {ω | B 1 ω = 3 / 2 ∧ τ ω = (1 : ℕ)} = 1 / 2 := by rw [time_eq, first_heads]
  exact ⟨h0, by rw [isBayesFactor.atom_time_eq isStoppingTime 1 (3 / 2), h0]⟩

/-- Equation (8) on two flips at `t = 1`. -/
theorem atom_ratio : P₁.real {ω | stoppedValue B τ ω = 3 / 2 ∧ τ ω = (1 : ℕ)}
    / P₀.real {ω | stoppedValue B τ ω = 3 / 2 ∧ τ ω = (1 : ℕ)} = 3 / 2 := by
  refine isBayesFactor.atom_time_ratio isStoppingTime 1 (3 / 2) ?_
  have e : {ω | stoppedValue B τ ω = 3 / 2 ∧ τ ω = (1 : ℕ)}
      = {ω | B 1 ω = 3 / 2 ∧ τ ω = (1 : ℕ)} := by
    ext ω
    exact and_congr_left fun ht => by rw [stoppedValue_of_eq ht]
  rw [e, atom_time.1]
  norm_num

/-- Example 1 on two flips: stop the first time a flip has been seen and the first flip is heads,
capped at `2`. This is a stopping time, and it is the rule `Coin.stop`, which takes the value `1`
after heads and `2` after tails. -/
theorem firstTime_model :
    MeasureTheory.IsStoppingTime F
        (fun ω => min (firstTime (fun t => {ω : Coin.Ω2 | 1 ≤ t ∧ ω.1 = true}) ω)
          ((2 : ℕ) : WithTop ℕ)) ∧
      ∀ ω : Coin.Ω2, min (firstTime (fun t => {ω : Coin.Ω2 | 1 ≤ t ∧ ω.1 = true}) ω)
        ((2 : ℕ) : WithTop ℕ) = if ω.1 then ((1 : ℕ) : WithTop ℕ) else ((2 : ℕ) : WithTop ℕ) := by
  refine ⟨(isStoppingTime_firstTime (fun t => ?_) 2).2, fun ω => ?_⟩
  · refine ⟨{p | 1 ≤ t ∧ p.1 = some true}, trivial, ?_⟩
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Coin.obs]
    refine and_congr_right fun ht => ?_
    have : t ≠ 0 := by omega
    split_ifs <;> first | omega | simp
  · obtain ⟨a, b⟩ := ω
    cases a
    · have h : firstTime (fun t => {ω : Coin.Ω2 | 1 ≤ t ∧ ω.1 = true}) (false, b) = ⊤ := by
        by_contra hne
        obtain ⟨t, ht⟩ := firstTime_ne_top_iff.1 hne
        exact absurd ht.2 (by simp)
      simp [h]
    · have h : firstTime (fun t => {ω : Coin.Ω2 | 1 ≤ t ∧ ω.1 = true}) (true, b) = (1 : ℕ) :=
        firstTime_eq_iff.2 ⟨⟨le_rfl, rfl⟩, fun s hs hmem => absurd hmem.1 (by omega)⟩
      rw [h, ite_eq_left rfl]
      exact min_eq_left (by exact_mod_cast one_le_two)

end Flips

/-! ### The composite alternative, the boundary, and replications -/

/-- Equation (4) applies: the prior is `N(0, 1)` and there are `N = 100` observations. -/
theorem composite_model :
    ((gaussianReal 0 1).prod (normalModel 0)).map
      (fun ω : ℝ × (ℕ → ℝ) => (∑ i ∈ Finset.range 100, (ω.1 + ω.2 i)) / (100 : ℕ))
      = gaussianReal 0 (1 + 1 / (100 : ℕ)) := by
  have hm : ∀ i, Measurable fun ω : ℝ × (ℕ → ℝ) => ω.2 i := fun i =>
    (measurable_pi_apply i).comp measurable_snd
  have hsnd : ((gaussianReal 0 1).prod (normalModel 0)).map Prod.snd = normalModel 0 := by
    simp [Measure.map_snd_prod]
  have hlaw : ∀ i, ((gaussianReal 0 1).prod (normalModel 0)).map
      (fun ω : ℝ × (ℕ → ℝ) => ω.2 i) = gaussianReal 0 1 := fun i => by
    have : (fun ω : ℝ × (ℕ → ℝ) => ω.2 i) = (fun x : ℕ → ℝ => x i) ∘ Prod.snd := rfl
    rw [this, ← Measure.map_map (measurable_pi_apply i) measurable_snd, hsnd]
    exact (isIIDNormal_model 0).law i
  refine (composite_bayes_factor (M := Prod.fst) (ε := fun i (ω : ℝ × (ℕ → ℝ)) => ω.2 i)
    (s2 := 1) measurable_fst (by simp [Measure.map_fst_prod]) ?_ hm hlaw ?_ (N := 100)
    (by norm_num)).1
  · rw [iIndepFun_iff_map_fun_eq_infinitePi_map hm]
    simp only [hlaw]
    exact hsnd
  · exact indepFun_prod measurable_id measurable_id

/-- The order of the composite boundary, with prior variance 1 and threshold 9. -/
theorem boundary_order_model :
    Filter.Tendsto (fun n : ℕ => √((1 + n * (1 : ℝ)) / (n * 1)
      * (2 * Real.log 9 + Real.log (1 + n * 1))) / √(Real.log n)) Filter.atTop (nhds 1) :=
  bfComp_boundary_order one_pos

/-- "For any `C`" fails at `C = 2` for independent `N(0, 1)` observations, which exist. -/
theorem lil_model :
    ∀ᵐ ω ∂normalModel 0, ¬ ∃ᶠ n : ℕ in Filter.atTop,
      2 * √(Real.log (Real.log n)) < √n * |xbar (fun i (x : ℕ → ℝ) => x i) n ω| :=
  lil_finitely_often (isIIDNormal_model 0) (by
    rw [Real.sqrt_lt' two_pos]; norm_num)

/-- The lower bound on a Bayes boundary applies: under `H₁` the mean is `1` or `−1` with
probability `1/2` each, the threshold is `K = 9`, and the boundary is `√n/2 + log 18/√n`. -/
theorem bayes_boundary_model :
    ∃ᶠ n : ℕ in Filter.atTop, 1 * √(Real.log (Real.log n))
      < 1 / 2 * √n + Real.log (2 * 9) / (1 * √n) := by
  have h := (isBayesFactor_normal (isIIDNormal_model 0) (isIIDNormal_model 1)).average
    (isBayesFactor_normal (isIIDNormal_model 0) (isIIDNormal_model (-1)))
  have : IsProbabilityMeasure (ENNReal.ofReal (1 / 2) • normalModel 1
      + ENNReal.ofReal (1 / 2) • normalModel (-1)) := by
    constructor
    simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  exact bayes_boundary_ge (isIIDNormal_model 0) h (K := 9) (by norm_num)
    (b := fun n => 1 / 2 * √n + Real.log (2 * 9) / (1 * √n))
    (fun n ω hn => two_point_boundary one_pos (by norm_num) n ω hn)
    (by rw [Real.lt_sqrt zero_le_one]; norm_num)

/-- The product rule on two replications, each one observation, `N(0, 1)` or `N(1, 1)`. -/
theorem replications_model :
    Measure.pi (fun _ : Fin 2 => gaussianReal 1 1)
      = (Measure.pi fun _ : Fin 2 => gaussianReal 0 1).withDensity
          fun x => ENNReal.ofReal (∏ i, Real.exp (1 * x i - 1 ^ 2 / 2)) :=
  replications_mul (L := fun _ x => Real.exp (1 * x - 1 ^ 2 / 2)) (fun _ => by fun_prop)
    (fun _ _ => (Real.exp_pos _).le) fun _ => gaussianReal_eq_withDensity_std 1

end WitnessApplied
end DengLuChen
end ExperimentLib
