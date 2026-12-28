/-
Cortez, Eichhorn & Yu (arXiv:2205.14552v4): the remark after Theorem `thm:ga_cr_var`, that the
variance vanishes along growing sparse networks, and consistency of the polynomial-interpolation
estimator, for both staggered designs with a fixed number of stages. All results come from the
exact finite-sample bounds. `GrowingDegree.lean` treats a degree and number of stages that grow.

* `tail_bernoulli`: Chebyshev with the explicit bound of `var_bernoulli_le`,
  `Pr(|TTÊ − TTE| ≥ ε) ≤ 4(T+1)² d_in d_out Y² / (n Δ^{2T} ε²)`, for every finite population.
* `tail_bernoulli_obs`, `tail_crd_obs`: the same with noise, for each design.
* `variance_tendsto_bernoulli_obs`, `variance_tendsto_crd_obs`: along any sequence of populations
  with `n → ∞`, fixed `T`, outcome bound `Y`, noise variances at most `σ²`, and a fixed schedule
  (Bernoulli) or count gaps at least `c n` (complete randomization), the variance vanishes as soon
  as `d_in d_out / n → 0`.
* `consistent_bernoulli` (noiseless), `consistent_bernoulli_obs`, `consistent_crd_obs`: under the
  same conditions the estimator is consistent. With `T` fixed this is weaker than the paper's
  `d = o(log n)` (finding 8 in the proof-check note): `d = o(√n)` suffices.
-/
module

public import ExperimentLib.Papers.CortezEichhornYu.CRDVariance
public import Causalean.Stat.FiniteDesign.Chebyshev
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Order.Basic

@[expose] public section

open scoped BigOperators Topology
open Finset Filter MeasureTheory ProbabilityTheory
open Causalean.Experimentation.DesignBased

set_option linter.unusedSectionVars false

namespace CortezEichhornYu

open Classical in
/-- **Finite-sample tail bound.** Under [the staggered Bernoulli design with gap `Δ`](hyp:hΔ,hgap)
and [distinct probabilities](hyp:hx), for [a degree-`β` model](hyp:hβ,hβT) [supported on a
network with in- and out-degrees at most `d_in`, `d_out`](hyp:hN,hin,hout) and [outcome bound
`Y`](hyp:hY), [the estimator is `ε` away from the TTE with probability at most
`4(T+1)² d_in d_out Y² / (n Δ^{2T} ε²)`](goal). -/
theorem tail_bernoulli {U : Type*} [Fintype U] [DecidableEq U] {T : ℕ} (P : Schedule T)
    (hx : Distinct P.p T) {Δ : ℝ} (hΔ : 0 < Δ) (hgap : ∀ t < T, P.p t + Δ ≤ P.p (t + 1))
    (M : Model U) {β : ℕ} (hβ : M.HasDegree β) (hβT : β ≤ T) {N : U → Finset U}
    (hN : M.Supported N) {dIn dOut : ℕ} (hin : ∀ i, (N i).card ≤ dIn)
    (hout : ∀ j, (univ.filter fun i => j ∈ N i).card ≤ dOut) {Y : ℝ}
    (hY : ∀ i, M.absSum i ≤ Y) {ε : ℝ} (hε : 0 < ε) :
    (P.design U).Pr (fun s => ε ≤ |est M P.p T (fun t => treat t s) - M.tte|)
      ≤ 4 * (T + 1) ^ 2 * (dIn * dOut) * Y ^ 2 / ((Fintype.card U : ℝ) * Δ ^ (2 * T)) / ε ^ 2 := by
  have h := (P.design U).chebyshev (fun s => est M P.p T (fun t => treat t s)) hε
  rw [unbiased_bernoulli P hx M hβ hβT] at h
  exact h.trans (div_le_div_of_nonneg_right (var_bernoulli_le P hΔ hgap M hN hin hout hY)
    (sq_nonneg ε))

/-- **Chebyshev from a variance bound.** For [a square-integrable statistic](hyp:hX) with [mean
`m`](hyp:hm) and [variance at most `V`](hyp:hV), [`P(|X − m| ≥ ε) ≤ V/ε²`](goal). -/
lemma measureReal_ge_le_of_variance_le {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'}
    [IsProbabilityMeasure μ] {X : Ω' → ℝ} (hX : MemLp X 2 μ) {m V : ℝ} (hm : ∫ ω, X ω ∂μ = m)
    (hV : Var[X; μ] ≤ V) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε ≤ |X ω - m|} ≤ V / ε ^ 2 := by
  have h := meas_ge_le_variance_div_sq hX hε
  rw [hm] at h
  have h0 : 0 ≤ Var[X; μ] / ε ^ 2 := div_nonneg (variance_nonneg _ _) (sq_nonneg _)
  exact (ENNReal.toReal_le_of_le_ofReal h0 h).trans
    (div_le_div_of_nonneg_right hV (sq_nonneg _))

/-- **Finite-sample tail bound with noise, staggered Bernoulli.** As `tail_bernoulli`, for
[observations with independent mean-zero noise of variance `σ²`](hyp:ν): [the tail probability is
at most the bound of `var_bernoulli_obs_le` divided by `ε²`](goal). -/
theorem tail_bernoulli_obs {U E : Type*} [Fintype U] [DecidableEq U] [MeasurableSpace E]
    {T : ℕ} (ν : Noise (U × Fin (T + 1)) E) (P : Schedule T) (hx : Distinct P.p T) {Δ : ℝ}
    (hΔ : 0 < Δ) (hgap : ∀ t < T, P.p t + Δ ≤ P.p (t + 1)) (M : Model U) {β : ℕ}
    (hβ : M.HasDegree β) (hβT : β ≤ T) {N : U → Finset U} (hN : M.Supported N) {dIn dOut : ℕ}
    (hin : ∀ i, (N i).card ≤ dIn) (hout : ∀ j, (univ.filter fun i => j ∈ N i).card ≤ dOut)
    {Y : ℝ} (hY : ∀ i, M.absSum i ≤ Y) {ε : ℝ} (hε : 0 < ε) :
    (joint (P.design U) ν).real
        {p | ε ≤ |estObs M P.p T (fun t => treat t p.1) (fun k => ν.ε k p.2) - M.tte|}
      ≤ (4 * (T + 1) ^ 2 * (dIn * dOut) * Y ^ 2 / ((Fintype.card U : ℝ) * Δ ^ (2 * T))
        + 4 * (T + 1) * ν.σ2 / ((Fintype.card U : ℝ) * Δ ^ (2 * T))) / ε ^ 2 :=
  measureReal_ge_le_of_variance_le (memLp_estObs (P.design U) (fun t s => treat t s) M P.p T ν)
    (unbiased_bernoulli_obs ν P hx M hβ hβT) (var_bernoulli_obs_le ν P hΔ hgap M hN hin hout hY) hε

/-- **Finite-sample tail bound with noise, staggered complete randomization.** Under [the counts
`k`](hyp:κ,hκ) with [gaps at least `Δ > 0`](hyp:hΔ,hgap), for [a model of degree at most
`β ≤ T`](hyp:hβ,hβT) on [a network](hyp:hN,hin,hout) with [outcome bound `Y`](hyp:hY) and
[independent mean-zero noise](hyp:ν), [the tail probability is at most the bound of
`var_crd_obs_le` divided by `ε²`](goal). -/
theorem tail_crd_obs {U E : Type*} [Fintype U] [DecidableEq U] [Nonempty U] [MeasurableSpace E]
    {T : ℕ} (ν : Noise (U × Fin (T + 1)) E) (κ : Counts T) (hκ : κ.k T ≤ Fintype.card U) {Δ : ℝ}
    (hΔ : 0 < Δ) (hgap : ∀ t < T, (κ.k t : ℝ) + Δ ≤ κ.k (t + 1)) (M : Model U) {β : ℕ}
    (hβ : M.HasDegree β) (hβT : β ≤ T) {N : U → Finset U} (hN : M.Supported N) {dIn dOut : ℕ}
    (hin : ∀ i, (N i).card ≤ dIn) (hout : ∀ j, (univ.filter fun i => j ∈ N i).card ≤ dOut)
    {Y : ℝ} (hY : ∀ i, M.absSum i ≤ Y) {ε : ℝ} (hε : 0 < ε) :
    (joint (κ.design U hκ) ν).real
        {p | ε ≤ |estObs M (fun t => (κ.k t : ℝ) / Fintype.card U) T (fun t => treat t p.1)
          (fun k => ν.ε k p.2) - M.tte|}
      ≤ (4 * (T + 1) ^ 2 * Y ^ 2 *
          ((dIn * dOut : ℝ) / Fintype.card U + (β ^ 2 : ℝ) / Fintype.card U) *
          ((Fintype.card U : ℝ) / Δ) ^ (2 * T)
        + 4 * (T + 1) * ν.σ2 * ((Fintype.card U : ℝ) / Δ) ^ (2 * T) / Fintype.card U) / ε ^ 2 :=
  measureReal_ge_le_of_variance_le
    (memLp_estObs (κ.design U hκ) (fun t s => treat t s) M _ T ν)
    (unbiased_crd_obs ν κ hκ (κ.distinct_of_gap hΔ hgap) M hβ hβT)
    (var_crd_obs_le ν κ hκ hΔ hgap M hN hin hout hY hβ) hε

open Classical in
/-- **Consistency.** Along [a sequence of populations `U k`](hyp:U) with a fixed [schedule with
gap `Δ`](hyp:hΔ,hgap) and [distinct probabilities](hyp:hx), [degree-`β` models](hyp:hβ,hβT)
[supported on networks with degrees at most `d_in k`, `d_out k`](hyp:hN,hin,hout) and [a common
outcome bound `Y`](hyp:hY), if [`d_in d_out / n → 0`](hyp:hrate) then [for every `ε > 0` the
probability that the estimator is `ε` away from the TTE tends to zero](goal). -/
theorem consistent_bernoulli {U : ℕ → Type*} [∀ k, Fintype (U k)] [∀ k, DecidableEq (U k)]
    {T : ℕ} (P : Schedule T) (hx : Distinct P.p T) {Δ : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ t < T, P.p t + Δ ≤ P.p (t + 1)) (M : ∀ k, Model (U k)) {β : ℕ}
    (hβ : ∀ k, (M k).HasDegree β) (hβT : β ≤ T) (N : ∀ k, U k → Finset (U k))
    (hN : ∀ k, (M k).Supported (N k)) (dIn dOut : ℕ → ℕ) (hin : ∀ k i, (N k i).card ≤ dIn k)
    (hout : ∀ k j, (univ.filter fun i => j ∈ N k i).card ≤ dOut k) {Y : ℝ}
    (hY : ∀ k i, (M k).absSum i ≤ Y)
    (hrate : Tendsto (fun k => ((dIn k : ℝ) * dOut k) / Fintype.card (U k)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => (P.design (U k)).Pr
        (fun s => ε ≤ |est (M k) P.p T (fun t => treat t s) - (M k).tte|)) atTop (𝓝 0) := by
  set K : ℝ := 4 * (T + 1) ^ 2 * Y ^ 2 / (Δ ^ (2 * T) * ε ^ 2)
  have hbound : ∀ k, (P.design (U k)).Pr
      (fun s => ε ≤ |est (M k) P.p T (fun t => treat t s) - (M k).tte|)
      ≤ K * (((dIn k : ℝ) * dOut k) / Fintype.card (U k)) := by
    intro k
    refine (tail_bernoulli P hx hΔ hgap (M k) (hβ k) hβT (hN k) (hin k) (hout k) (hY k) hε).trans
      (le_of_eq ?_)
    simp only [K]
    by_cases hn : (Fintype.card (U k) : ℝ) = 0
    · rw [hn]; simp
    · have hΔT : Δ ^ (2 * T) ≠ 0 := pow_ne_zero _ hΔ.ne'
      field_simp
  have hK : Tendsto (fun k => K * (((dIn k : ℝ) * dOut k) / Fintype.card (U k))) atTop (𝓝 0) := by
    simpa using hrate.const_mul K
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hK
    (fun k => (P.design (U k)).Pr_nonneg _) hbound

section Sequences

variable {U E : ℕ → Type*} [∀ k, Fintype (U k)] [∀ k, DecidableEq (U k)]
  [∀ k, MeasurableSpace (E k)]

/-- **The variance vanishes, staggered Bernoulli.** Along [populations with `n → ∞`](hyp:hn), with
[a fixed schedule with gap `Δ`](hyp:hΔ,hgap), [models supported on networks with degrees at most
`d_in k`, `d_out k`](hyp:hN,hin,hout), [a common outcome bound `Y`](hyp:hY) and [noise variances
at most `σ²`](hyp:hσ), if [`d_in d_out / n → 0`](hyp:hrate) then [the variance of the estimator
tends to zero](goal). -/
theorem variance_tendsto_bernoulli_obs {T : ℕ} (ν : ∀ k, Noise (U k × Fin (T + 1)) (E k))
    {σ2 : ℝ} (hσ : ∀ k, (ν k).σ2 ≤ σ2) (P : Schedule T) {Δ : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ t < T, P.p t + Δ ≤ P.p (t + 1)) (M : ∀ k, Model (U k))
    (N : ∀ k, U k → Finset (U k)) (hN : ∀ k, (M k).Supported (N k)) (dIn dOut : ℕ → ℕ)
    (hin : ∀ k i, (N k i).card ≤ dIn k)
    (hout : ∀ k j, (univ.filter fun i => j ∈ N k i).card ≤ dOut k) {Y : ℝ}
    (hY : ∀ k i, (M k).absSum i ≤ Y)
    (hn : Tendsto (fun k => (Fintype.card (U k) : ℝ)) atTop atTop)
    (hrate : Tendsto (fun k => ((dIn k : ℝ) * dOut k) / Fintype.card (U k)) atTop (𝓝 0)) :
    Tendsto (fun k => Var[fun p => estObs (M k) P.p T (fun t => treat t p.1)
        (fun l => (ν k).ε l p.2); joint (P.design (U k)) (ν k)]) atTop (𝓝 0) := by
  have hinv : Tendsto (fun k => (Fintype.card (U k) : ℝ)⁻¹) atTop (𝓝 0) := hn.inv_tendsto_atTop
  have hD : 0 < Δ ^ (2 * T) := by positivity
  have hlim : Tendsto (fun k => 4 * ((T : ℝ) + 1) ^ 2 * Y ^ 2 / Δ ^ (2 * T)
      * (((dIn k : ℝ) * dOut k) / Fintype.card (U k))
      + 4 * ((T : ℝ) + 1) * σ2 / Δ ^ (2 * T) * (Fintype.card (U k) : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (hrate.const_mul _).add (hinv.const_mul _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun k => variance_nonneg _ _) (fun k => ?_)
  refine (var_bernoulli_obs_le (ν k) P hΔ hgap (M k) (hN k) (hin k) (hout k) (hY k)).trans ?_
  refine add_le_add (le_of_eq ?_) ?_
  · rw [div_mul_div_comm]
    ring
  · rw [mul_comm (Fintype.card (U k) : ℝ), ← div_div, div_eq_mul_inv _ (Fintype.card (U k) : ℝ)]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hσ k) (by positivity)) hD.le

/-- **The variance vanishes, staggered complete randomization.** Along [populations with
`n → ∞`](hyp:hn), with [counts](hyp:κ,hκ) whose [gaps are at least `c n`, `c > 0`](hyp:hc,hgap),
[models of degree at most `β`](hyp:hβ) supported on [networks with degrees at most `d_in k`,
`d_out k`](hyp:hN,hin,hout), [a common outcome bound `Y`](hyp:hY) and [noise variances at most
`σ²`](hyp:hσ), if [`d_in d_out / n → 0`](hyp:hrate) then [the variance of the estimator tends to
zero](goal). -/
theorem variance_tendsto_crd_obs [∀ k, Nonempty (U k)] {T : ℕ}
    (ν : ∀ k, Noise (U k × Fin (T + 1)) (E k)) {σ2 : ℝ} (hσ : ∀ k, (ν k).σ2 ≤ σ2)
    (κ : ℕ → Counts T) (hκ : ∀ k, (κ k).k T ≤ Fintype.card (U k)) {c : ℝ} (hc : 0 < c)
    (hgap : ∀ k, ∀ t < T, ((κ k).k t : ℝ) + c * Fintype.card (U k) ≤ (κ k).k (t + 1))
    (M : ∀ k, Model (U k)) {β : ℕ} (hβ : ∀ k, (M k).HasDegree β)
    (N : ∀ k, U k → Finset (U k)) (hN : ∀ k, (M k).Supported (N k)) (dIn dOut : ℕ → ℕ)
    (hin : ∀ k i, (N k i).card ≤ dIn k)
    (hout : ∀ k j, (univ.filter fun i => j ∈ N k i).card ≤ dOut k) {Y : ℝ}
    (hY : ∀ k i, (M k).absSum i ≤ Y)
    (hn : Tendsto (fun k => (Fintype.card (U k) : ℝ)) atTop atTop)
    (hrate : Tendsto (fun k => ((dIn k : ℝ) * dOut k) / Fintype.card (U k)) atTop (𝓝 0)) :
    Tendsto (fun k => Var[fun p => estObs (M k)
        (fun t => ((κ k).k t : ℝ) / Fintype.card (U k)) T (fun t => treat t p.1)
        (fun l => (ν k).ε l p.2); joint ((κ k).design (U k) (hκ k)) (ν k)]) atTop (𝓝 0) := by
  have hinv : Tendsto (fun k => (Fintype.card (U k) : ℝ)⁻¹) atTop (𝓝 0) := hn.inv_tendsto_atTop
  have hlim : Tendsto (fun k => 4 * ((T : ℝ) + 1) ^ 2 * Y ^ 2 * (1 / c) ^ (2 * T)
      * (((dIn k : ℝ) * dOut k) / Fintype.card (U k) + (β : ℝ) ^ 2 * (Fintype.card (U k) : ℝ)⁻¹)
      + 4 * ((T : ℝ) + 1) * σ2 * (1 / c) ^ (2 * T) * (Fintype.card (U k) : ℝ)⁻¹)
      atTop (𝓝 0) := by
    simpa using ((hrate.add (hinv.const_mul ((β : ℝ) ^ 2))).const_mul
      (4 * ((T : ℝ) + 1) ^ 2 * Y ^ 2 * (1 / c) ^ (2 * T))).add
      (hinv.const_mul (4 * ((T : ℝ) + 1) * σ2 * (1 / c) ^ (2 * T)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun k => variance_nonneg _ _) (fun k => ?_)
  have hpos : (0 : ℝ) < Fintype.card (U k) := by exact_mod_cast Fintype.card_pos
  refine (var_crd_obs_le (ν k) (κ k) (hκ k) (mul_pos hc hpos) (hgap k) (M k) (hN k) (hin k)
    (hout k) (hY k) (hβ k)).trans ?_
  have e : (Fintype.card (U k) : ℝ) / (c * Fintype.card (U k)) = 1 / c := by field_simp
  rw [e]
  refine add_le_add (le_of_eq ?_) ?_
  · rw [← div_eq_mul_inv]
    ring
  · rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul_of_nonneg_left (hσ k) (by positivity)

/-- A sequence of square-integrable estimators with [mean `m k`](hyp:hm) and [variance tending to
zero](hyp:hV) is [consistent](goal). -/
lemma tendsto_measureReal_of_variance {Ω' : ℕ → Type*} [∀ k, MeasurableSpace (Ω' k)]
    (μ : ∀ k, Measure (Ω' k)) [∀ k, IsProbabilityMeasure (μ k)] {X : ∀ k, Ω' k → ℝ}
    (hX : ∀ k, MemLp (X k) 2 (μ k)) {m : ℕ → ℝ} (hm : ∀ k, ∫ ω, X k ω ∂(μ k) = m k)
    (hV : Tendsto (fun k => Var[X k; μ k]) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => (μ k).real {ω | ε ≤ |X k ω - m k|}) atTop (𝓝 0) := by
  have h0 : Tendsto (fun k => Var[X k; μ k] / ε ^ 2) atTop (𝓝 0) := by
    simpa using hV.div_const (ε ^ 2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
    (fun k => measureReal_nonneg)
    (fun k => measureReal_ge_le_of_variance_le (hX k) (hm k) le_rfl hε)

/-- **Consistency with noise, staggered Bernoulli.** Under the hypotheses of
`variance_tendsto_bernoulli_obs` with [distinct probabilities](hyp:hx) and [degrees at most
`β ≤ T`](hyp:hβ,hβT), [for every `ε > 0` the probability that the estimator is `ε` away from the
TTE tends to zero](goal). -/
theorem consistent_bernoulli_obs {T : ℕ} (ν : ∀ k, Noise (U k × Fin (T + 1)) (E k))
    {σ2 : ℝ} (hσ : ∀ k, (ν k).σ2 ≤ σ2) (P : Schedule T) (hx : Distinct P.p T) {Δ : ℝ}
    (hΔ : 0 < Δ) (hgap : ∀ t < T, P.p t + Δ ≤ P.p (t + 1)) (M : ∀ k, Model (U k)) {β : ℕ}
    (hβ : ∀ k, (M k).HasDegree β) (hβT : β ≤ T)
    (N : ∀ k, U k → Finset (U k)) (hN : ∀ k, (M k).Supported (N k)) (dIn dOut : ℕ → ℕ)
    (hin : ∀ k i, (N k i).card ≤ dIn k)
    (hout : ∀ k j, (univ.filter fun i => j ∈ N k i).card ≤ dOut k) {Y : ℝ}
    (hY : ∀ k i, (M k).absSum i ≤ Y)
    (hn : Tendsto (fun k => (Fintype.card (U k) : ℝ)) atTop atTop)
    (hrate : Tendsto (fun k => ((dIn k : ℝ) * dOut k) / Fintype.card (U k)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => (joint (P.design (U k)) (ν k)).real
        {p | ε ≤ |estObs (M k) P.p T (fun t => treat t p.1) (fun l => (ν k).ε l p.2)
          - (M k).tte|}) atTop (𝓝 0) :=
  tendsto_measureReal_of_variance (fun k => joint (P.design (U k)) (ν k))
    (fun k => memLp_estObs (P.design (U k)) (fun t s => treat t s) (M k) P.p T (ν k))
    (fun k => unbiased_bernoulli_obs (ν k) P hx (M k) (hβ k) hβT)
    (variance_tendsto_bernoulli_obs ν hσ P hΔ hgap M N hN dIn dOut hin hout hY hn hrate) hε

/-- **Consistency with noise, staggered complete randomization.** Under the hypotheses of
`variance_tendsto_crd_obs` with [degrees at most `β ≤ T`](hyp:hβ,hβT), [for every `ε > 0` the
probability that the estimator is `ε` away from the TTE tends to zero](goal). -/
theorem consistent_crd_obs [∀ k, Nonempty (U k)] {T : ℕ}
    (ν : ∀ k, Noise (U k × Fin (T + 1)) (E k)) {σ2 : ℝ} (hσ : ∀ k, (ν k).σ2 ≤ σ2)
    (κ : ℕ → Counts T) (hκ : ∀ k, (κ k).k T ≤ Fintype.card (U k)) {c : ℝ} (hc : 0 < c)
    (hgap : ∀ k, ∀ t < T, ((κ k).k t : ℝ) + c * Fintype.card (U k) ≤ (κ k).k (t + 1))
    (M : ∀ k, Model (U k)) {β : ℕ} (hβ : ∀ k, (M k).HasDegree β) (hβT : β ≤ T)
    (N : ∀ k, U k → Finset (U k)) (hN : ∀ k, (M k).Supported (N k)) (dIn dOut : ℕ → ℕ)
    (hin : ∀ k i, (N k i).card ≤ dIn k)
    (hout : ∀ k j, (univ.filter fun i => j ∈ N k i).card ≤ dOut k) {Y : ℝ}
    (hY : ∀ k i, (M k).absSum i ≤ Y)
    (hn : Tendsto (fun k => (Fintype.card (U k) : ℝ)) atTop atTop)
    (hrate : Tendsto (fun k => ((dIn k : ℝ) * dOut k) / Fintype.card (U k)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => (joint ((κ k).design (U k) (hκ k)) (ν k)).real
        {p | ε ≤ |estObs (M k) (fun t => ((κ k).k t : ℝ) / Fintype.card (U k)) T
          (fun t => treat t p.1) (fun l => (ν k).ε l p.2) - (M k).tte|}) atTop (𝓝 0) :=
  tendsto_measureReal_of_variance (fun k => joint ((κ k).design (U k) (hκ k)) (ν k))
    (fun k => memLp_estObs ((κ k).design (U k) (hκ k)) (fun t s => treat t s) (M k) _ T (ν k))
    (fun k => unbiased_crd_obs (ν k) (κ k) (hκ k)
      ((κ k).distinct_of_gap (mul_pos hc (by exact_mod_cast Fintype.card_pos)) (hgap k)) (M k)
      (hβ k) hβT)
    (variance_tendsto_crd_obs ν hσ κ hκ hc hgap M hβ N hN dIn dOut hin hout hY hn hrate) hε

end Sequences

end CortezEichhornYu
