/-
Cortez, Eichhorn & Yu (arXiv:2205.14552v4): consistency of the polynomial-interpolation estimator
under the staggered Bernoulli design, from the exact finite-sample results.

The paper states its variance results as `O(·)` bounds and remarks (after Theorem
`thm:ga_bern_var`) that the estimator is consistent when `d = o(log n)`. Here:

* `tail_bernoulli`: Chebyshev with the explicit bound of `var_bernoulli_le`,
  `Pr(|TTÊ − TTE| ≥ ε) ≤ 4(T+1)² d_in d_out Y² / (n Δ^{2T} ε²)`, for every finite population.
* `tail_bernoulli_obs`: the same with additive noise of variance `σ²`.
* `consistent_bernoulli`: along any sequence of populations with fixed `T`, schedule, outcome
  bound `Y` and gap `Δ`, the estimator is consistent as soon as `d_in d_out / n → 0`. This is
  much weaker than the paper's `d = o(log n)` (finding 8 in the proof-check note): `d = o(√n)`
  suffices when `d_in, d_out ≤ d`.
-/
module

public import ExperimentLib.Papers.CortezEichhornYu.Noise
public import Causalean.Stat.FiniteDesign.Chebyshev
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Order.Basic

@[expose] public section

open scoped BigOperators Topology
open Finset Filter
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

open Classical in
/-- **Finite-sample tail bound with noise.** As `tail_bernoulli`, for [observations with additive
noise of variance `σ² ≥ 0`](hyp:hσ): [the tail probability is at most the bound of
`var_bernoulli_obs_le` divided by `ε²`](goal). -/
theorem tail_bernoulli_obs {U E : Type*} [Fintype U] [DecidableEq U] [Fintype E] (ν : Noise E)
    {T : ℕ} (P : Schedule T) (hx : Distinct P.p T) {Δ : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ t < T, P.p t + Δ ≤ P.p (t + 1)) (M : Model U) {β : ℕ} (hβ : M.HasDegree β)
    (hβT : β ≤ T) {N : U → Finset U} (hN : M.Supported N) {dIn dOut : ℕ}
    (hin : ∀ i, (N i).card ≤ dIn) (hout : ∀ j, (univ.filter fun i => j ∈ N i).card ≤ dOut)
    {Y : ℝ} (hY : ∀ i, M.absSum i ≤ Y) (hσ : 0 ≤ ν.σ2) {ε : ℝ} (hε : 0 < ε) :
    (joint (P.design U) ν T).Pr
        (fun sε => ε ≤ |estObs M P.p T (fun t => treat t sε.1) ν.e sε.2 - M.tte|)
      ≤ (4 * (T + 1) ^ 2 * (dIn * dOut) * Y ^ 2 / ((Fintype.card U : ℝ) * Δ ^ (2 * T))
        + 4 * (T + 1) * ν.σ2 / ((Fintype.card U : ℝ) * Δ ^ (2 * T))) / ε ^ 2 := by
  have h := (joint (P.design U) ν T).chebyshev
    (fun sε => estObs M P.p T (fun t => treat t sε.1) ν.e sε.2) hε
  rw [unbiased_bernoulli_obs ν P hx M hβ hβT] at h
  exact h.trans (div_le_div_of_nonneg_right
    (var_bernoulli_obs_le ν P hΔ hgap M hN hin hout hY hσ) (sq_nonneg ε))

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

end CortezEichhornYu
