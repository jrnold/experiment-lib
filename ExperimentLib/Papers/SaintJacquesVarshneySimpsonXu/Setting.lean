module

public import ExperimentLib.Core.Model.NeighborhoodInterference

/-!
# Ego-cluster designs: the setting of Saint-Jacques, Varshney, Simpson, and Xu (2019)

The setting of [saintjacques2019egoclusters], §2 and §3.1: the one-out network effect
assumption, ego clusterings, the loss rate, and the treatment assignment of Algorithm 1.

Interference runs along a possibly directed network `g : InNbhd U` (Core), and potential
outcomes `μ i z` are indexed by the full assignment `z : U → Bool`.

## Main definitions

* `OneOutDisplay`: the paper's displayed one-out assumption, read literally.
* `allNbrs i own nbr`: the assignment `Y_i(Z_i = own, Z_{-i} = nbr)`.
* `pureEffect`, `totalEffect`: the pure and total network effects of §2.
* `EgoClustering`: egos (indexed by `ι`), each unit's ego role, and its cluster.
* `EgoClustering.lossRate`: the §3.1 loss rate `1 - |cluster alters| / |original alters|`.
* `EgoClustering.assign`: alters follow their cluster's coin, egos get `egoZ`, the rest `rest`;
  `EgoClustering.algorithm1` is Algorithm 1 (egos always treated).
* `printedLossRate`: the ratio Algorithm 2 computes as its `egoLossRate`.

## Main results

* `oneOutDisplay_of_nia`, `oneOutDisplay_not_nia`: neighborhood interference implies the
  display, and the display does not imply neighborhood interference.
* `EgoClustering.egoOutcome_eq`: under neighborhood interference, an ego with zero loss has
  outcome `Y_i(egoZ, coin 1)`.
* `EgoClustering.pure_network_effect`, `total_network_effect`, `egos_control_effect`.
* `printedLossRate_eq_one_sub`: Algorithm 2's `egoLossRate` is one minus the loss rate.

## References

* [saintjacques2019egoclusters] G. Saint-Jacques, M. Varshney, J. Simpson, and Y. Xu, Using
  Ego-Clusters to Measure Network Effects at LinkedIn, arXiv:1903.08755 (2019).
-/

@[expose] public section

open scoped BigOperators
open Finset ExperimentLib

namespace SaintJacquesVarshneySimpsonXu

variable {U : Type*} [DecidableEq U]

/-! ### The one-out assumption (§2) -/

/-- The paper's displayed one-out assumption, read literally:
`Y_i(Z_i, Z_{j ∈ N(i)} = 1) = Y_i(Z_i, Z_{j ∈ I} = 1)`. When all of `i`'s in-neighbours are
treated, `i`'s outcome is its outcome when everyone else is treated too. -/
def OneOutDisplay (g : InNbhd U) (μ : U → (U → Bool) → ℝ) : Prop :=
  ∀ i z, (∀ j ∈ g.N i, z j = true) →
    μ i z = μ i (Function.update (fun _ => true) i (z i))

/-- Neighborhood interference (the paper's gloss, "an individual's outcome depends only on
their own treatment as well as their immediate neighbor's") implies the displayed one-out
assumption. -/
theorem oneOutDisplay_of_nia {g : InNbhd U} {μ : U → (U → Bool) → ℝ} (h : NIA g μ) :
    OneOutDisplay g μ := by
  intro i z hz
  apply h i
  · simp
  · intro j hj
    rw [Function.update_of_ne (by rintro rfl; exact g.irrefl _ hj), hz j hj]

/-- A three-unit network in which unit `0`'s only in-neighbour is unit `1`. -/
def exNet : InNbhd (Fin 3) :=
  ⟨fun i => if i = 0 then {1} else ∅, by decide⟩

/-- Unit `0`'s outcome is `1` exactly when its neighbour `1` is in control and the
non-neighbour `2` is treated; every other outcome is `0`. -/
noncomputable def exOutcome : Fin 3 → (Fin 3 → Bool) → ℝ :=
  fun i z => if i = 0 ∧ z 1 = false ∧ z 2 = true then 1 else 0

/-- The displayed one-out assumption is strictly weaker than neighborhood interference: it
constrains outcomes only when all neighbours are treated, so it says nothing about the
alters-in-control world `Y_i(Z_i, Z_{-i} = 0)` that the pure network effect needs. -/
theorem oneOutDisplay_not_nia : OneOutDisplay exNet exOutcome ∧ ¬ NIA exNet exOutcome := by
  refine ⟨?_, ?_⟩
  · intro i z hz
    by_cases hi : i = 0
    · subst hi
      have h1 : z 1 = true := hz 1 (by simp [exNet])
      simp [exOutcome, h1]
    · simp [exOutcome, hi]
  · intro h
    have := h 0 (fun _ => false) (fun j => decide (j = 2)) (by decide)
      (by intro j hj; simp [exNet] at hj; subst hj; decide)
    simp [exOutcome] at this

/-! ### Exposures and effects -/

/-- The assignment `Y_i(Z_i = own, Z_{-i} = nbr)`: [unit `i`](hyp:i) gets [`own`](hyp:own), every
other unit gets [`nbr`](hyp:nbr). Under neighborhood interference only `i`'s neighbours matter. -/
def allNbrs (i : U) (own nbr : Bool) : U → Bool := Function.update (fun _ => nbr) i own

/-- The [pure network effect](goal) of §2 for [unit `i`](hyp:i):
`Y_i(Z_i = 1, Z_{-i} = 1) - Y_i(Z_i = 1, Z_{-i} = 0)`. -/
def pureEffect (μ : U → (U → Bool) → ℝ) (i : U) : ℝ :=
  μ i (allNbrs i true true) - μ i (allNbrs i true false)

/-- The [total effect](goal) of §2 for [unit `i`](hyp:i):
`Y_i(Z_i = 1, Z_{-i} = 1) - Y_i(Z_i = 0, Z_{-i} = 0)`. -/
def totalEffect (μ : U → (U → Bool) → ℝ) (i : U) : ℝ :=
  μ i (allNbrs i true true) - μ i (allNbrs i false false)

/-! ### Ego clusterings (§3.1) -/

/-- An [ego clustering](goal) of [a network `g`](hyp:g): egos indexed by `ι`, each unit's ego
role (`egoOf v = some k` when `v` is ego `k`), and each unit's cluster (`owner v = some k`
when `v` is a cluster alter of ego `k`). Cluster alters are original alters, no ego is a
cluster alter, and each unit is in at most one cluster ("one cluster per node only"). -/
structure EgoClustering (ι : Type*) (g : InNbhd U) where
  /-- The ego of each cluster. -/
  ego : ι → U
  /-- The cluster a unit is the ego of, if any. -/
  egoOf : U → Option ι
  /-- The cluster a unit is a (cluster) alter of, if any. -/
  owner : U → Option ι
  egoOf_ego : ∀ k, egoOf (ego k) = some k
  ego_egoOf : ∀ v k, egoOf v = some k → ego k = v
  owner_not_ego : ∀ v k, owner v = some k → egoOf v = none
  owner_mem : ∀ v k, owner v = some k → v ∈ g.N (ego k)

/-- The [loss-rate formula](goal) `1 - kept / total` of §3.1 for [kept alters](hyp:kept) out of
[original alters](hyp:total). -/
noncomputable def lossRateOf (kept total : ℕ) : ℝ := 1 - (kept : ℝ) / (total : ℝ)

/-- The [ratio Algorithm 2 records as `egoLossRate`](goal):
`len(clusters[memberId]) / len(alters)`. -/
noncomputable def printedLossRate (kept total : ℕ) : ℝ := (kept : ℝ) / (total : ℝ)

/-- Algorithm 2's `egoLossRate` is the share of alters kept, one minus the §3.1 loss rate. -/
theorem printedLossRate_eq_one_sub (kept total : ℕ) :
    printedLossRate kept total = 1 - lossRateOf kept total := by
  simp [printedLossRate, lossRateOf]

/-- An ego that keeps both of its two alters has loss rate `0`, but Algorithm 2 records `1`. -/
theorem printedLossRate_ne_lossRateOf :
    printedLossRate 2 2 = 1 ∧ lossRateOf 2 2 = 0 := by
  norm_num [printedLossRate, lossRateOf]

namespace EgoClustering

variable {ι : Type*} {g : InNbhd U} (C : EgoClustering ι g)

section Loss

variable [DecidableEq ι]

/-- The [cluster alters](goal) of [ego `k`](hyp:k): its original alters placed in its cluster. -/
def clusterAlters (k : ι) : Finset U := (g.N (C.ego k)).filter (fun j => C.owner j = some k)

/-- The [lost alters](goal) of [ego `k`](hyp:k): its original alters outside its cluster. -/
def lostAlters (k : ι) : Finset U := (g.N (C.ego k)).filter (fun j => C.owner j ≠ some k)

/-- The [loss rate](goal) `α` of [ego `k`](hyp:k) (§3.1):
`1 - |cluster alters| / |original alters|`. -/
noncomputable def lossRate (k : ι) : ℝ :=
  lossRateOf (C.clusterAlters k).card (g.N (C.ego k)).card

/-- [Ego `k`](hyp:k) has [zero loss](goal): its cluster holds all of its original alters. -/
def ZeroLoss (k : ι) : Prop := ∀ j ∈ g.N (C.ego k), C.owner j = some k

lemma card_cluster_add_lost (k : ι) :
    (C.clusterAlters k).card + (C.lostAlters k).card = (g.N (C.ego k)).card :=
  Finset.card_filter_add_card_filter_not _

/-- With original alters, the loss rate is the share of lost alters. -/
lemma lossRate_eq (k : ι) (hN : (g.N (C.ego k)).Nonempty) :
    C.lossRate k = ((C.lostAlters k).card : ℝ) / ((g.N (C.ego k)).card : ℝ) := by
  have hpos : (0 : ℝ) < (g.N (C.ego k)).card := by exact_mod_cast hN.card_pos
  have h := C.card_cluster_add_lost k
  have h' : ((C.clusterAlters k).card : ℝ) + (C.lostAlters k).card = (g.N (C.ego k)).card := by
    exact_mod_cast h
  unfold lossRate lossRateOf
  field_simp
  linarith

lemma lossRate_nonneg (k : ι) : 0 ≤ C.lossRate k := by
  unfold lossRate lossRateOf
  rcases Nat.eq_zero_or_pos (g.N (C.ego k)).card with h | h
  · simp [h]
  · have hle : (C.clusterAlters k).card ≤ (g.N (C.ego k)).card := Finset.card_filter_le _ _
    have : ((C.clusterAlters k).card : ℝ) / (g.N (C.ego k)).card ≤ 1 := by
      rw [div_le_one (by exact_mod_cast h)]; exact_mod_cast hle
    linarith

lemma lossRate_le_one (k : ι) : C.lossRate k ≤ 1 := by
  unfold lossRate lossRateOf
  have : (0 : ℝ) ≤ ((C.clusterAlters k).card : ℝ) / (g.N (C.ego k)).card := by positivity
  linarith

/-- Zero loss means loss rate `0` (for an ego with original alters). -/
lemma lossRate_eq_zero_of_zeroLoss (k : ι) (hk : C.ZeroLoss k) (hN : (g.N (C.ego k)).Nonempty) :
    C.lossRate k = 0 := by
  rw [C.lossRate_eq k hN]
  have : C.lostAlters k = ∅ := by
    unfold lostAlters
    exact Finset.filter_eq_empty_iff.mpr fun j hj h => h (hk j hj)
  simp [this]

end Loss

/-! ### Assignment (Algorithm 1) -/

/-- The [ego-cluster assignment](goal): ego `k` gets [`egoZ k`](hyp:egoZ), a cluster alter of
ego `k` gets [the cluster's coin `coin k`](hyp:coin), and every other unit gets
[`rest`](hyp:rest). -/
def assign (egoZ coin : ι → Bool) (rest : U → Bool) : U → Bool := fun v =>
  match C.egoOf v with
  | some k => egoZ k
  | none =>
    match C.owner v with
    | some k => coin k
    | none => rest v

/-- [Algorithm 1](goal): egos are always treated, and each cluster's alters follow
[its coin](hyp:coin). Units outside the clusters get [`rest`](hyp:rest). -/
def algorithm1 (coin : ι → Bool) (rest : U → Bool) : U → Bool :=
  C.assign (fun _ => true) coin rest

@[simp] lemma assign_ego (egoZ coin : ι → Bool) (rest : U → Bool) (k : ι) :
    C.assign egoZ coin rest (C.ego k) = egoZ k := by
  simp [assign, C.egoOf_ego]

lemma assign_of_owner (egoZ coin : ι → Bool) (rest : U → Bool) {v : U} {k : ι}
    (h : C.owner v = some k) : C.assign egoZ coin rest v = coin k := by
  simp [assign, C.owner_not_ego v k h, h]

/-- **Ego exposure.** Under neighborhood interference, an ego with zero loss has the outcome
`Y_i(Z_i = egoZ k, Z_{-i} = coin k)`: all of its neighbours carry its cluster's coin. -/
theorem egoOutcome_eq {μ : U → (U → Bool) → ℝ} (hμ : NIA g μ) (egoZ coin : ι → Bool)
    (rest : U → Bool) (k : ι) (hk : C.ZeroLoss k) :
    μ (C.ego k) (C.assign egoZ coin rest) = μ (C.ego k) (allNbrs (C.ego k) (egoZ k) (coin k)) := by
  apply hμ
  · simp [allNbrs]
  · intro j hj
    rw [C.assign_of_owner egoZ coin rest (hk j hj), allNbrs,
      Function.update_of_ne (by rintro rfl; exact g.irrefl _ hj)]

/-- **Pure network effect (§2).** With egos all treated (Algorithm 1), the contrast between a
zero-loss ego's outcome when its cluster's coin is treatment and when it is control is the pure
network effect `Y_i(1, 1) - Y_i(1, 0)`. -/
theorem pure_network_effect {μ : U → (U → Bool) → ℝ} (hμ : NIA g μ) (coin₁ coin₀ : ι → Bool)
    (rest₁ rest₀ : U → Bool) (k : ι) (hk : C.ZeroLoss k) (h₁ : coin₁ k = true)
    (h₀ : coin₀ k = false) :
    μ (C.ego k) (C.algorithm1 coin₁ rest₁) - μ (C.ego k) (C.algorithm1 coin₀ rest₀)
      = pureEffect μ (C.ego k) := by
  simp only [algorithm1, C.egoOutcome_eq hμ _ _ _ k hk, h₁, h₀, pureEffect]

/-- **Total effect (§2).** Giving egos their alters' treatment, the contrast is the total effect
`Y_i(1, 1) - Y_i(0, 0)`. -/
theorem total_network_effect {μ : U → (U → Bool) → ℝ} (hμ : NIA g μ) (coin₁ coin₀ : ι → Bool)
    (rest₁ rest₀ : U → Bool) (k : ι) (hk : C.ZeroLoss k) (h₁ : coin₁ k = true)
    (h₀ : coin₀ k = false) :
    μ (C.ego k) (C.assign coin₁ coin₁ rest₁) - μ (C.ego k) (C.assign coin₀ coin₀ rest₀)
      = totalEffect μ (C.ego k) := by
  simp only [C.egoOutcome_eq hμ _ _ _ k hk, h₁, h₀, totalEffect]

/-- With egos all in control, the contrast is `Y_i(0, 1) - Y_i(0, 0)`, the pure network effect
on untreated egos, not the displayed `Y_i(1, 1) - Y_i(1, 0)`. -/
theorem egos_control_effect {μ : U → (U → Bool) → ℝ} (hμ : NIA g μ) (coin₁ coin₀ : ι → Bool)
    (rest₁ rest₀ : U → Bool) (k : ι) (hk : C.ZeroLoss k) (h₁ : coin₁ k = true)
    (h₀ : coin₀ k = false) :
    μ (C.ego k) (C.assign (fun _ => false) coin₁ rest₁)
        - μ (C.ego k) (C.assign (fun _ => false) coin₀ rest₀)
      = μ (C.ego k) (allNbrs (C.ego k) false true)
        - μ (C.ego k) (allNbrs (C.ego k) false false) := by
  simp only [C.egoOutcome_eq hμ _ _ _ k hk, h₁, h₀]

end EgoClustering

end SaintJacquesVarshneySimpsonXu
