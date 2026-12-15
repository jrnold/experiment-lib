module

public import ExperimentLib.Papers.DoudchenkoEtAl.Setting
public import ExperimentLib.Probability.FairCoin
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Theorems 2 and 3 fail without positivity

The worked example of [doudchenko2020], Appendix A.1: outcome units of type S have one edge of
weight 1, units of type D have two edges of weight 1/2, the types are equally common, and each
diversion unit is treated by an independent fair coin. A unit is `ω = (type, Z₁, Z₂)` with
`type = true` for D; its exposure is `Z₁` (type S) or `(Z₁ + Z₂)/2` (type D), and `W` is its type.
We take `Y(e) = 1` for type S and `Y(e) = e` for type D (the paper has `0` for type S, which hides
the gap). At `e = 1/2`, single-edge units have `r(1/2, W) = 0`, so the weighting estimators of
Theorems 2 and 3 miss them: both are at most `1/4`, while `μ(1/2) = 3/4`. Weak unconfoundedness
holds because `Y(e)` is a function of `W`.

## Main results

* `thm_2_counterexample`, `thm_3_counterexample`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory ExperimentLib.Statistics.Causal ExperimentLib.Probability

namespace ExperimentLib.DoudchenkoEtAl.Positivity

/-- A unit of the worked example: `(type, Z₁, Z₂)`, `type = true` for two-edge units. -/
abbrev Unit3 := Bool × Bool × Bool

/-- Units drawn uniformly: fair type, independent fair coins. -/
noncomputable def law : Measure Unit3 := fairCoin.prod (fairCoin.prod fairCoin)

instance : IsProbabilityMeasure law := by unfold law; infer_instance

/-- `true ↦ 1`, `false ↦ 0`. -/
def b2r (b : Bool) : ℝ := if b then 1 else 0

/-- The exposure: `Z₁` for type S, `(Z₁ + Z₂)/2` for type D. -/
noncomputable def expo (ω : Unit3) : ℝ :=
  if ω.1 then (b2r ω.2.1 + b2r ω.2.2) / 2 else b2r ω.2.1

/-- The network information of a unit: its type. -/
def net (ω : Unit3) : Bool := ω.1

/-- Potential outcomes: `1` for type S, `e` for type D. -/
def pot (e : ℝ) (ω : Unit3) : ℝ := if ω.1 then e else 1

theorem integral_law (f : Unit3 → ℝ) :
    ∫ ω, f ω ∂law = (f (true, true, true) + f (true, true, false) + f (true, false, true) +
      f (true, false, false) + f (false, true, true) + f (false, true, false) +
      f (false, false, true) + f (false, false, false)) / 8 := by
  unfold law
  rw [integral_prod _ Integrable.of_finite]
  simp only [integral_prod _ Integrable.of_finite, integral_fairCoin]
  ring

theorem measurable_net : Measurable net := measurable_of_finite _

theorem weak_unconfoundedness :
    WeakUnconfoundedness expo pot net measurable_net law := by
  intro e
  refine condIndep_of_le_right measurable_net.comap_le (measurable_of_finite expo).comap_le ?_
  refine Measurable.comap_le ?_
  have : pot e = (fun b : Bool ↦ if b then e else 1) ∘ net := by
    funext ω; rfl
  rw [this]
  exact (measurable_of_finite _).comp (comap_measurable net)

/-- The GPS at `1/2` vanishes on single-edge units (almost surely). -/
theorem gps_half_eq_zero_of_single :
    ∀ᵐ ω ∂law, ω.1 = false → gps expo net (1 / 2) law ω = 0 := by
  set S : Set Unit3 := {ω | ω.1 = false}
  have hS : MeasurableSet[netSigma net] S := ⟨{false}, measurableSet_singleton _, rfl⟩
  have hS' : MeasurableSet S := (Set.toFinite S).measurableSet
  have hzero : ∫ ω in S, gps expo net (1 / 2) law ω ∂law = 0 := by
    refine (setIntegral_condExp (μ := law) (f := treatedIndicator (atLevel expo (1 / 2)))
      measurable_net.comap_le
      (treatedIndicator_integrable (measurable_atLevel (measurable_of_finite expo) _)) hS).trans ?_
    refine setIntegral_eq_zero_of_forall_eq_zero fun ω hω ↦ ?_
    have h1 : ω.1 = false := hω
    have : expo ω ≠ 1 / 2 := by
      rcases ω with ⟨t, z₁, z₂⟩
      cases z₁ <;> simp_all [expo, b2r]
    have h2 : expo ω ≠ 2⁻¹ := by simpa using this
    simp [atLevel, h2]
  have hnn : 0 ≤ᵐ[law.restrict S] gps expo net (1 / 2) law :=
    ae_restrict_of_ae (propensityScore_ae_nonneg _ _ _)
  have h := (setIntegral_eq_zero_iff_of_nonneg_ae hnn integrable_condExp.integrableOn).mp hzero
  filter_upwards [(ae_restrict_iff' hS').mp h] with ω hω h1
  exact hω h1

/-- `∫ 1{r(1/2, W) ≠ 0} Y(1/2) ≤ 1/4 < 3/4 = μ(1/2)`. -/
theorem setIntegral_pos_lt :
    ∫ ω, {ω | gps expo net (1 / 2) law ω ≠ 0}.indicator (pot (1 / 2)) ω ∂law <
      ∫ ω, pot (1 / 2) ω ∂law := by
  have hle : ∫ ω, {ω | gps expo net (1 / 2) law ω ≠ 0}.indicator (pot (1 / 2)) ω ∂law ≤
      ∫ ω, {ω : Unit3 | ω.1 = true}.indicator (pot (1 / 2)) ω ∂law := by
    refine integral_mono_ae Integrable.of_finite Integrable.of_finite ?_
    filter_upwards [gps_half_eq_zero_of_single] with ω hω
    rcases ω with ⟨t, z⟩
    cases t
    · have h0 := hω rfl
      have hl : ({ω | gps expo net (1 / 2) law ω ≠ 0}.indicator (pot (1 / 2))) (false, z) = 0 :=
        Set.indicator_of_notMem (by simpa using h0) _
      rw [hl]
      simp
    · have hD : ({ω : Unit3 | ω.1 = true}.indicator (pot (1 / 2))) (true, z) = 1 / 2 := by
        simp [pot]
      rw [hD]
      unfold Set.indicator
      split_ifs <;> simp [pot]
  refine hle.trans_lt ?_
  rw [integral_law, integral_law]
  simp [Set.indicator, pot]
  norm_num

/-- **Theorem 2 fails without positivity.** In the worked example with baseline outcome `1` for
single-edge units, weak unconfoundedness holds, but at `e = 1/2`
`E[Y 1{E = e} / r(E, W)] < E[Y(e)]`. -/
theorem thm_2_counterexample :
    WeakUnconfoundedness expo pot net measurable_net law ∧
      ∫ ω, treatedIndicator (atLevel expo (1 / 2)) ω * observed expo pot ω /
        gps expo net (1 / 2) law ω ∂law < ∫ ω, pot (1 / 2) ω ∂law := by
  refine ⟨weak_unconfoundedness, ?_⟩
  rw [integral_ipw_eq_setIntegral_pos (measurable_of_finite expo) measurable_net (1 / 2)
    (measurable_of_finite _) Integrable.of_finite weak_unconfoundedness Integrable.of_finite]
  exact setIntegral_pos_lt

/-- **Theorem 3 fails without positivity.** In the same example,
`E[β(e, r(e, W)) 1{E = e} / r(E, W)] < E[Y(e)]` at `e = 1/2`. -/
theorem thm_3_counterexample :
    WeakUnconfoundedness expo pot net measurable_net law ∧
      ∫ ω, treatedIndicator (atLevel expo (1 / 2)) ω * outcomeModel expo pot net (1 / 2) law ω /
        gps expo net (1 / 2) law ω ∂law < ∫ ω, pot (1 / 2) ω ∂law := by
  refine ⟨weak_unconfoundedness, ?_⟩
  rw [integral_dd_eq_setIntegral_pos (measurable_of_finite expo) measurable_net (1 / 2)
    Integrable.of_finite Integrable.of_finite]
  exact setIntegral_pos_lt

end ExperimentLib.DoudchenkoEtAl.Positivity
