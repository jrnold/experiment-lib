module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Tactic.Linarith

/-!
# Heymann (2025): systems with burnout variables

The model of [heymann2025counterfactual]: campaigns spend on a sequence of `N` events and stop once
their spend reaches their budget. This file has the sequential simulation, the parallel simulation
(Algorithm 2), and the assumptions of the main theorem.

Events are indexed from 0 in Lean, so `e n` is the paper's event `n + 1`.

## Main definitions

* `spend`: the sequential simulation.
* `remMean`: the mean of the spend rule over the events not yet seen, which is the conditional
  expectation in Algorithm 2 under sampling without replacement.
* `ParRun`: the runs of Algorithm 2, for every way of breaking ties.
* `SmallContribution`, `SmoothOn`: Assumptions 3.2 and 3.3.

## References

* [heymann2025counterfactual]
-/

@[expose] public section

namespace ExperimentLib.Heymann

open Finset

variable {E C : Type*} [Fintype C] [DecidableEq C]

/-- [The campaigns whose spend is below their budget](goal). -/
noncomputable def active (b s : C → ℝ) : Finset C := {c | s c < b c}

/-- **The sequential simulation**: [the cumulated spend after `n` events, where event `n` is
resolved with the campaigns that were active before it](goal). -/
noncomputable def spend (f : E → Finset C → C → ℝ) (b : C → ℝ) (e : ℕ → E) : ℕ → C → ℝ
  | 0 => 0
  | n + 1 => fun c => spend f b e n c + f (e n) (active b (spend f b e n)) c

/-- [The spend on events `m, …, n - 1` with the fixed set `A` of active campaigns](goal). -/
def blockSpend (f : E → Finset C → C → ℝ) (e : ℕ → E) (A : Finset C) (m n : ℕ) (c : C) : ℝ :=
  ∑ i ∈ Ico m n, f (e i) A c

/-- [The mean spend of `c` over the events not yet seen](goal). Under sampling without replacement
this is the conditional expectation `F` of Algorithm 2 given the first `n` events. -/
noncomputable def remMean (f : E → Finset C → C → ℝ) (e : ℕ → E) (N : ℕ) (A : Finset C) (n : ℕ)
    (c : C) : ℝ :=
  blockSpend f e A n N c / (N - n : ℕ)

/-- **Runs of Algorithm 2.** `ParRun f b e N n A s T` says that [a run that has processed `n`
events, with active set `A` and spends `s`, can end with spends `T`](goal). A step removes a
campaign with positive mean spend that minimizes (remaining budget) / (mean spend), after the
printed number of events; a run ends when all events are processed or no campaign is active, and
when no active campaign spends, the remaining events are processed with the current set. -/
inductive ParRun (f : E → Finset C → C → ℝ) (b : C → ℝ) (e : ℕ → E) (N : ℕ) :
    ℕ → Finset C → (C → ℝ) → (C → ℝ) → Prop
  | done {n A s} (h : N ≤ n ∨ A = ∅) : ParRun f b e N n A s s
  | idle {n A s} (hn : n < N) (h : ∀ c ∈ A, remMean f e N A n c = 0) :
      ParRun f b e N n A s fun c => s c + blockSpend f e A n N c
  | step {n A s T} (hn : n < N) (c : C) (hc : c ∈ A) (hF : 0 < remMean f e N A n c)
      (hmin : ∀ c' ∈ A, 0 < remMean f e N A n c' →
        (b c - s c) / remMean f e N A n c ≤ (b c' - s c') / remMean f e N A n c')
      (hrun : ParRun f b e N (min (n + ⌊(b c - s c) / remMean f e N A n c⌋₊) N) (A.erase c)
        (fun k => s k +
          blockSpend f e A n (min (n + ⌊(b c - s c) / remMean f e N A n c⌋₊) N) k) T) :
      ParRun f b e N n A s T

/-- **Assumption 3.2**: [every single contribution is below `K / N`](goal). -/
def SmallContribution (f : E → Finset C → C → ℝ) (N : ℕ) (K : ℝ) : Prop :=
  ∀ e A c, f e A c < K / N

/-- The event of **Assumption 3.3**: along the event sequence `e`, [removing campaign `c` from any
active set raises the spend of another campaign over any interval by at most `γ` times the spend of
`c`, plus `ε`](goal). The condition bounds increases only. -/
def SmoothOn (f : E → Finset C → C → ℝ) (e : ℕ → E) (N : ℕ) (γ ε : ℝ) : Prop :=
  ∀ c' c, c' ≠ c → ∀ m n, m ≤ n → n ≤ N → ∀ A,
    blockSpend f e (A.erase c) m n c' - blockSpend f e A m n c' ≤
      γ * blockSpend f e A m n c + ε

end ExperimentLib.Heymann
