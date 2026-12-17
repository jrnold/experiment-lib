module

public import ExperimentLib.Papers.DoudchenkoEtAl.Setting
public import ExperimentLib.Probability.FairCoin
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Propositions 1 and 2 are false under their stated assumptions

Two outcome units on one fixed network (`W` constant), each with its own diversion unit treated
by an independent fair coin, so unit `i` has exposure `E_i ∈ {0, 1}`. Each unit's potential
outcomes depend only on the *other* unit's exposure. Unit by unit, `Y_i(·)` is independent of
`E_i` given `W`, so Assumptions 0, 1, and 2 hold as stated in [doudchenko2020]; but the proofs of
Propositions 1 and 2 need `Y_i(e)` independent of every unit's exposure.

* Proposition 1 (naive mean). With `Y_i(e) = E_j` (`j ≠ i`), `E[Y_i(e) | W] = 1/2 = μ(e)`, yet the
  naive mean at `e = 1`, averaged over the assignments where it is defined, is `1/3`:
  `E[mean; J(1) ≠ ∅] = 1/4 ≠ 3/8 = μ(1) Pr(J(1) ≠ ∅)`.
* Proposition 2 (naive regression). With `Y_i(e) = e + E_j - 1/2`, `E[Y_i(e) | W] = e`
  (`α = 0`, `β = 1`, so `Δ = 1`), yet the OLS slope of `Y` on `E` is `0` wherever it is defined:
  `E[slope; defined] = 0 ≠ 1/2 = Δ Pr(defined)`.

Lean's `x / 0 = 0` makes the naive mean and the slope `0` where they are undefined, so their
integrals are the expectations restricted to the event where they are defined.

## Main results

* `prop_1_counterexample`, `prop_2_counterexample`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory ExperimentLib.Probability

namespace ExperimentLib.DoudchenkoEtAl.Naive

/-- An assignment of the two diversion units. -/
abbrev Pair := Bool × Bool

/-- Two independent fair coins. -/
noncomputable def law : Measure Pair := fairCoin.prod fairCoin

instance : IsProbabilityMeasure law := by unfold law; infer_instance

/-- `true ↦ 1`, `false ↦ 0`. -/
def b2r (b : Bool) : ℝ := if b then 1 else 0

/-- Unit `i`'s own coin. -/
def coord (i : Fin 2) (ω : Pair) : Bool := if i = 0 then ω.1 else ω.2

/-- The other unit's coin. -/
def other (i : Fin 2) (ω : Pair) : Bool := if i = 0 then ω.2 else ω.1

/-- Unit `i`'s exposure `E_i`. -/
def expo (i : Fin 2) (ω : Pair) : ℝ := b2r (coord i ω)

/-- The network: one fixed graph. -/
def net (_ : Pair) : Unit := ()

theorem measurable_net : Measurable net := measurable_const

theorem integral_law (f : Pair → ℝ) :
    ∫ ω, f ω ∂law = (f (true, true) + f (true, false) + f (false, true) + f (false, false))
      / 4 := by
  unfold law
  rw [integral_prod _ Integrable.of_finite]
  simp only [integral_fairCoin]
  ring

/-- A function of one unit's coin is independent of a function of the other's. -/
theorem indep_coord_other {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ] (i : Fin 2)
    (F : Bool → β) (G : Bool → γ) :
    Indep (MeasurableSpace.comap (fun ω ↦ F (coord i ω)) inferInstance)
      (MeasurableSpace.comap (fun ω ↦ G (other i ω)) inferInstance) law := by
  unfold law
  fin_cases i
  · simpa [coord, other] using (IndepFun_iff_Indep _ _ _).mp
      (indepFun_prod (μ := fairCoin) (ν := fairCoin) (measurable_of_finite F)
        (measurable_of_finite G))
  · simpa [coord, other] using (IndepFun_iff_Indep _ _ _).mp
      (indepFun_prod (μ := fairCoin) (ν := fairCoin) (measurable_of_finite G)
        (measurable_of_finite F)).symm

/-- Given the (constant) network, independence is conditional independence. -/
theorem condIndep_net {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ] (i : Fin 2)
    (F : Bool → β) (G : Bool → γ) :
    CondIndep (netSigma net) (MeasurableSpace.comap (fun ω ↦ F (coord i ω)) inferInstance)
      (MeasurableSpace.comap (fun ω ↦ G (other i ω)) inferInstance) measurable_net.comap_le
      law :=
  condIndep_comap_const_of_indep () (measurable_of_finite _).comap_le
    (measurable_of_finite _).comap_le (indep_coord_other i F G)

/-- Assumption 0 holds: the assignment is independent of the (constant) network. -/
theorem fixedNetworkWeights : FixedNetworkWeights (fun ω : Pair ↦ ω) net law :=
  indepFun_const_right _ ()

theorem condExp_net (f : Pair → ℝ) : law[f | netSigma net] = fun _ ↦ ∫ ω, f ω ∂law := by
  have hn : netSigma net = (⊥ : MeasurableSpace Pair) :=
    show MeasurableSpace.comap (fun _ : Pair ↦ ()) _ = ⊥ from MeasurableSpace.comap_const ()
  rw [hn, condExp_bot]

/-! ### Proposition 1 -/

/-- Proposition 1's outcomes: `Y_i(e) = E_j`, `j ≠ i`. -/
def pot₁ (i : Fin 2) (_e : ℝ) (ω : Pair) : ℝ := b2r (other i ω)

/-- `D_i(e) = 1{E_i = e}`. -/
noncomputable def ind (e : ℝ) (i : Fin 2) (ω : Pair) : ℝ := if expo i ω = e then 1 else 0

/-- The naive mean of the observed outcomes at exposure `e`, `|J(e)|⁻¹ ∑_{i ∈ J(e)} Y_i`
(`0` when `J(e)` is empty). -/
noncomputable def naiveMean (e : ℝ) (ω : Pair) : ℝ :=
  (∑ i, ind e i ω * observed (expo i) (pot₁ i) ω) / ∑ i, ind e i ω

/-- `1{J(e) ≠ ∅}`. -/
noncomputable def defined₁ (e : ℝ) (ω : Pair) : ℝ := if ∑ i, ind e i ω ≠ 0 then 1 else 0

/-- **Proposition 1 is false.** Assumptions 0 and 2 hold and `E[Y_i(1) | W] = 1/2 = μ(1)` for
both units, but `E[mean; J(1) ≠ ∅] ≠ μ(1) Pr(J(1) ≠ ∅)` (`1/4` against `3/8`). -/
theorem prop_1_counterexample :
    FixedNetworkWeights (fun ω : Pair ↦ ω) net law ∧
      (∀ i, WeakUnconfoundedness (expo i) (pot₁ i) net measurable_net law) ∧
      (∀ i, law[pot₁ i 1 | netSigma net] = fun _ ↦ 1 / 2) ∧
      ∫ ω, naiveMean 1 ω ∂law ≠ (1 / 2) * ∫ ω, defined₁ 1 ω ∂law := by
  refine ⟨fixedNetworkWeights, fun i e ↦ condIndep_net i b2r b2r, fun i ↦ ?_, ?_⟩
  · rw [condExp_net, integral_law]
    fin_cases i <;> simp [pot₁, other, b2r] <;> norm_num
  · rw [integral_law, integral_law]
    simp [naiveMean, defined₁, ind, observed, pot₁, expo, coord, other, b2r, Fin.sum_univ_two]
    norm_num

/-! ### Proposition 2 -/

/-- Proposition 2's outcomes: `Y_i(e) = e + E_j - 1/2`, `j ≠ i`. -/
noncomputable def pot₂ (i : Fin 2) (e : ℝ) (ω : Pair) : ℝ := e + b2r (other i ω) - 1 / 2

/-- The OLS slope of `y` on `x` (`0` when all `x` are equal). -/
noncomputable def olsSlope (x y : Fin 2 → ℝ) : ℝ :=
  (∑ i, (x i - (∑ k, x k) / 2) * (y i - (∑ k, y k) / 2)) / ∑ i, (x i - (∑ k, x k) / 2) ^ 2

/-- The naive regression slope of the observed outcomes on the exposures. -/
noncomputable def naiveSlope (ω : Pair) : ℝ :=
  olsSlope (fun i ↦ expo i ω) (fun i ↦ observed (expo i) (pot₂ i) ω)

/-- `1{the slope is defined}`. -/
noncomputable def defined₂ (ω : Pair) : ℝ :=
  if ∑ i, (expo i ω - (∑ k, expo k ω) / 2) ^ 2 ≠ 0 then 1 else 0

/-- **Proposition 2 is false.** Assumptions 0, 1, and 2 hold and `E[Y_i(e) | W] = 0 + 1 · e` for
both units and every `e`, so `Δ = μ(1) - μ(0) = 1`, but
`E[slope; defined] = 0 ≠ 1/2 = Δ Pr(defined)`. -/
theorem prop_2_counterexample :
    FixedNetworkWeights (fun ω : Pair ↦ ω) net law ∧
      (∀ i, StrongUnconfoundedness (expo i) (pot₂ i) net measurable_net law) ∧
      (∀ i, WeakUnconfoundedness (expo i) (pot₂ i) net measurable_net law) ∧
      (∀ i e, law[pot₂ i e | netSigma net] = fun _ ↦ 0 + 1 * e) ∧
      ∫ ω, naiveSlope ω ∂law ≠ 1 * ∫ ω, defined₂ ω ∂law := by
  refine ⟨fixedNetworkWeights, fun i ↦ ?_, fun i e ↦ ?_, fun i e ↦ ?_, ?_⟩
  · exact condIndep_net i b2r (fun b e ↦ e + b2r b - 1 / 2)
  · exact condIndep_net i b2r (fun b ↦ e + b2r b - 1 / 2)
  · rw [condExp_net, integral_law]
    funext _
    fin_cases i <;> simp [pot₂, other, b2r] <;> ring
  · rw [integral_law, integral_law]
    simp [naiveSlope, olsSlope, defined₂, observed, pot₂, expo, coord, other, b2r,
      Fin.sum_univ_two]
    norm_num

end ExperimentLib.DoudchenkoEtAl.Naive
