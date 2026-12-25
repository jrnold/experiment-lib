/-
The Bernoulli allocation of the application (§6) and the implementability of key-associated
allocations, for Zigler & Papadogeorgou (arXiv:1807.08660v1).

§6 sets `π(A^k_{(-i*)} | A_{i*} = a, α) = ∏_{p_{k ≠ i} ∈ T_j} α^{A_k} (1 − α)^{1 − A_k}`
(`bernAlloc`); its weights sum to one (`bernAlloc_isProb`).

§5.1 describes `Ȳ^k(A_{i*} = a, α)` as "the cluster-level average potential outcome when `p*`
receives treatment `a` and all other `p_i` in the cluster receive allocation program `α`". The key
unit `p*_{i(j)}` depends on the outcome unit (in §6, the plant closest to each zip code), so the
outcome units of one cluster average over different counterfactual allocations. When two outcome
units share an interventional unit that is key for one but not the other, no allocation of the
interventional units implies all the key-associated laws at once
(`not_implementable_key`; under the Bernoulli allocation with `0 < α < 1`,
`not_implementable_bern`), in the sense of Definition 6 of the 2025 follow-up
(`PSIM.Implementable`). Eq. (10) is formally a per-unit average and the paper never claims a
single allocation program; this is a remark on the prose gloss, not an error in the paper.
-/
module

public import ExperimentLib.Papers.ZiglerPapadogeorgou.Estimator
public import ExperimentLib.Core.Model.InterventionSetsBernoulli
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib
namespace ZP

open PSIM (Loc res pi1 cb Implementable)

variable {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M]
variable {S : M → Finset N}

/-! ### Product sums -/

/-- The [marginal of the product law `∏_k α^{s_k}(1 − α)^{1 − s_k}` at one coordinate](goal):
`∑_s ∏_k cb(α, s_k) 1(s_{k₀} = b) = cb(α, b)`. -/
lemma sum_prod_cb_ind {ι : Type*} [Fintype ι] [DecidableEq ι] (α : ℝ) (k₀ : ι) (b : Bool) :
    ∑ s : ι → Bool, (∏ k, cb α (s k)) * (if s k₀ = b then 1 else 0) = cb α b := by
  have h : ∀ s : ι → Bool, (∏ k, cb α (s k)) * (if s k₀ = b then 1 else 0)
      = ∏ k, (cb α (s k) * (if k = k₀ then (if s k = b then 1 else 0) else 1)) := by
    intro s
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ k₀]
    simp
  simp_rw [h]
  rw [← Fintype.prod_sum (fun k c => cb α c * (if k = k₀ then (if c = b then 1 else 0) else 1))]
  have h2 : ∀ k, ∑ c : Bool, cb α c * (if k = k₀ then (if c = b then (1 : ℝ) else 0) else 1)
      = if k = k₀ then cb α b else 1 := by
    intro k
    by_cases hk : k = k₀
    · subst hk; cases b <;> simp
    · simp [hk, cb]
  simp_rw [h2]
  rw [Finset.prod_ite_eq' Finset.univ k₀]
  simp

/-- [The product law `∏_k α^{s_k}(1 − α)^{1 − s_k}` sums to one](goal). -/
lemma sum_prod_cb {ι : Type*} [Fintype ι] [DecidableEq ι] (α : ℝ) :
    ∑ s : ι → Bool, ∏ k, cb α (s k) = 1 := by
  rw [← Fintype.prod_sum (fun _ c => cb α c)]
  simp [cb]

/-! ### The Bernoulli allocation (§6) -/

/-- **§6.** The [independent Bernoulli allocation](goal)
`π(s | A_i = a; α) = ∏_{p_{k ≠ i} ∈ T_j} α^{s_k}(1 − α)^{1 − s_k}` with [propensity `α`](hyp:α). -/
noncomputable def bernAlloc (α : ℝ) : Alloc S := fun _ _ _ s => ∏ k, cb α (s k)

omit [Fintype N] [Fintype M] [DecidableEq M] in
/-- [The Bernoulli allocation's weights sum to one](goal), for every real `α`. They are nonnegative
when `0 ≤ α ≤ 1`, which this statement doesn't say. -/
theorem bernAlloc_isProb (α : ℝ) : IsProb (bernAlloc (S := S) α) :=
  fun _ _ _ => sum_prod_cb α

/-! ### Key-associated allocations need not be implementable -/

omit [Fintype M] [DecidableEq M] in
/-- [Two outcome units sharing interventional unit `k`](hyp:hk,hk') see [the same marginal law of
`A_k`](goal) under any [implementable family of local laws](hyp:hI). -/
lemma implementable_marg (h : (m : M) → Loc S m → ℝ) (hI : Implementable S h) (j j' : M) (k : N)
    (hk : k ∈ S j) (hk' : k ∈ S j') (a : Bool) :
    ∑ v, h j v * (if v ⟨k, hk⟩ = a then 1 else 0)
      = ∑ v, h j' v * (if v ⟨k, hk'⟩ = a then 1 else 0) := by
  obtain ⟨G, hG⟩ := hI
  simp_rw [hG]
  exact (PSIM.E_res G S j (fun v => if v ⟨k, hk⟩ = a then (1 : ℝ) else 0)).symm.trans
    (PSIM.E_res G S j' (fun v => if v ⟨k, hk'⟩ = a then (1 : ℝ) else 0))

omit [Fintype M] [DecidableEq M] in
/-- **Key-associated allocations are not implementable when keys differ.** Let [`k` be the key
unit of `m_j`](hyp:hkey) and [a non-key member of `T_{j'}`](hyp:hk',hne), and let [the allocation
of `m_{j'}` give `A_k = a` probability other than one](hyp:hmarg). Then [no allocation of the
interventional units implies the key-associated laws `1(A_{i*} = a) π(A_{(-i*)} | a; α)` of all
outcome units](goal). -/
theorem not_implementable_key (π : Alloc S) (hπ : IsProb π) (key : (j : M) → ↥(S j)) (a : Bool)
    (j j' : M) (k : N) (hk : k ∈ S j) (hk' : k ∈ S j') (hkey : key j = ⟨k, hk⟩)
    (hne : key j' ≠ ⟨k, hk'⟩)
    (hmarg : ∑ s, π j' (key j') a s * (if s ⟨⟨k, hk'⟩, fun h => hne h.symm⟩ = a then 1 else 0)
      ≠ 1) :
    ¬ Implementable S (gKey π key a) := by
  intro hI
  have hm := implementable_marg _ hI j j' k hk hk' a
  unfold gKey at hm
  rw [sum_gAt_mul, sum_gAt_mul] at hm
  have hl : ∀ s : Oth S j (key j) → Bool,
      (if ins (key j) a s ⟨k, hk⟩ = a then (1 : ℝ) else 0) = 1 := fun s => by
    rw [← hkey, ins_self]; simp
  have hr : ∀ s : Oth S j' (key j') → Bool,
      ins (key j') a s ⟨k, hk'⟩ = s ⟨⟨k, hk'⟩, fun h => hne h.symm⟩ := fun s =>
    ins_ne (key j') a s ⟨k, hk'⟩ _
  simp_rw [hl, hr, mul_one, hπ j (key j) a] at hm
  exact hmarg hm.symm

omit [Fintype M] [DecidableEq M] in
/-- **§6's allocation.** Under [the Bernoulli allocation with `0 < α < 1`](hyp:hα0,hα1), if [unit
`k` is key for `m_j`](hyp:hkey) and [a non-key member of `T_{j'}`](hyp:hk',hne), [the
key-associated laws are not implementable](goal). -/
theorem not_implementable_bern {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (key : (j : M) → ↥(S j))
    (a : Bool) (j j' : M) (k : N) (hk : k ∈ S j) (hk' : k ∈ S j') (hkey : key j = ⟨k, hk⟩)
    (hne : key j' ≠ ⟨k, hk'⟩) :
    ¬ Implementable S (gKey (bernAlloc α) key a) := by
  refine not_implementable_key _ (bernAlloc_isProb α) key a j j' k hk hk' hkey hne ?_
  unfold bernAlloc
  rw [sum_prod_cb_ind]
  exact (PSIM.cb_lt_one hα0 hα1 a).ne

end ZP
end ExperimentLib
