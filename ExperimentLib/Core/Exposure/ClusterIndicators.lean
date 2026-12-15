module

public import ExperimentLib.Core.Estimator
public import Causalean.Experimentation.DesignBased.Designs.BernoulliMoments
public import Causalean.Experimentation.DesignBased.ProductBlock

/-!
# All-treated and all-control exposure indicators under the cluster design

For a set `S` of clusters, `T1 S` is one when every cluster in `S` is treated and `T0 S` when
every one is in control. Under the cluster Bernoulli design `design p` their means are `p^|S|`
and `(1 − p)^|S|`. `expHat` is the Horvitz–Thompson estimator on these neighbourhood exposures
[leung2022]; with `S = {C(i)}` it is the plain cluster Horvitz–Thompson estimator.

## Main definitions

* `T1`, `T0`: the all-treated and all-control indicators of a set of clusters.
* `expHat`: the neighbourhood-exposure Horvitz–Thompson estimator.

## Main results

* `E_T1`, `E_T0`: the exposure probabilities `p^|S|` and `(1 − p)^|S|`.
* `E_mul_block`: functions of a block of clusters and of its complement are independent.
* `E_ind`, `E_T1_mul_ind`, `E_T0_mul_ind`: mixed moments with one cluster's indicator.
* `expHat_singleton`: watching only the own cluster gives the cluster HT estimator.

## Implementation notes

Moved from `Papers/Leung2022/Leung.lean` (JRN-688), which `Core/Exposure`, `Core/Design`,
`Core/Probability/Witness` and `Results/Hajek/HajekRatio` imported for these lemmas. The names
are unchanged.

## References

* [leung2022]
-/

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib

variable {U C : Type*} [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C]

/-! ### Exposure indicators and their probabilities -/

/-- The [all-treated exposure indicator](goal) for [a set of clusters](hyp:S): one iff every
cluster in `S` is treated. -/
def T1 (S : Finset C) (z : C → Bool) : ℝ := ∏ c ∈ S, (if z c then (1 : ℝ) else 0)

/-- The [all-control exposure indicator](goal) for [a set of clusters](hyp:S). -/
def T0 (S : Finset C) (z : C → Bool) : ℝ := ∏ c ∈ S, (if z c then (0 : ℝ) else 1)

omit [Fintype C] [DecidableEq C] in
lemma T1_eq_one_or_zero (S : Finset C) (z : C → Bool) :
    (T1 S z = 1 ∧ ∀ c ∈ S, z c = true) ∨ T1 S z = 0 := by
  by_cases h : ∀ c ∈ S, z c = true
  · left; exact ⟨Finset.prod_eq_one fun c hc => by simp [h c hc], h⟩
  · right
    push Not at h
    obtain ⟨c, hc, hzc⟩ := h
    exact Finset.prod_eq_zero hc (by simp [hzc])

omit [Fintype C] [DecidableEq C] in
lemma T0_eq_one_or_zero (S : Finset C) (z : C → Bool) :
    (T0 S z = 1 ∧ ∀ c ∈ S, z c = false) ∨ T0 S z = 0 := by
  by_cases h : ∀ c ∈ S, z c = false
  · left; exact ⟨Finset.prod_eq_one fun c hc => by simp [h c hc], h⟩
  · right
    push Not at h
    obtain ⟨c, hc, hzc⟩ := h
    exact Finset.prod_eq_zero hc (by simp_all)

/-- Under the cluster design, the expectation of a product of per-cluster functions factors
into per-cluster coin expectations. -/
lemma E_prod_coords (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (g : C → Bool → ℝ) :
    (design (C := C) p hp0 hp1).E (fun z => ∏ c, g c (z c))
      = ∏ c, (p * g c true + (1 - p) * g c false) :=
  bernoulliDesign_E_prod (fun _ => p) (fun _ => hp0) (fun _ => hp1) g

omit [Fintype C] in
lemma T1_eq_prod_univ [Fintype C] (S : Finset C) (z : C → Bool) :
    T1 S z = ∏ c, (if c ∈ S then (if z c then (1 : ℝ) else 0) else 1) := by
  rw [T1, Finset.prod_ite_mem, Finset.univ_inter]

omit [Fintype C] in
lemma T0_eq_prod_univ [Fintype C] (S : Finset C) (z : C → Bool) :
    T0 S z = ∏ c, (if c ∈ S then (if z c then (0 : ℝ) else 1) else 1) := by
  rw [T0, Finset.prod_ite_mem, Finset.univ_inter]

/-- **Remark 3 (overlap).** The all-treated exposure of `k` clusters has probability `p^k`. -/
theorem E_T1 (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset C) :
    (design (C := C) p hp0 hp1).E (T1 S) = p ^ S.card := by
  have : (T1 S : (C → Bool) → ℝ)
      = fun z => ∏ c, (fun c b => if c ∈ S then (if b then (1 : ℝ) else 0) else 1) c (z c) :=
    funext fun z => T1_eq_prod_univ S z
  rw [this]
  refine (E_prod_coords p hp0 hp1
    (fun c b => if c ∈ S then (if b then (1 : ℝ) else 0) else 1)).trans ?_
  rw [show (∏ c, (p * (if c ∈ S then (if true then (1 : ℝ) else 0) else 1)
      + (1 - p) * (if c ∈ S then (if false then (1 : ℝ) else 0) else 1)))
      = ∏ c, (if c ∈ S then p else 1) from
    Finset.prod_congr rfl fun c _ => by by_cases hc : c ∈ S <;> simp [hc]]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

/-- **Remark 3 (overlap).** The all-control exposure of `k` clusters has probability
`(1 − p)^k`. -/
theorem E_T0 (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset C) :
    (design (C := C) p hp0 hp1).E (T0 S) = (1 - p) ^ S.card := by
  have : (T0 S : (C → Bool) → ℝ)
      = fun z => ∏ c, (fun c b => if c ∈ S then (if b then (0 : ℝ) else 1) else 1) c (z c) :=
    funext fun z => T0_eq_prod_univ S z
  rw [this]
  refine (E_prod_coords p hp0 hp1
    (fun c b => if c ∈ S then (if b then (0 : ℝ) else 1) else 1)).trans ?_
  rw [show (∏ c, (p * (if c ∈ S then (if true then (0 : ℝ) else 1) else 1)
      + (1 - p) * (if c ∈ S then (if false then (0 : ℝ) else 1) else 1)))
      = ∏ c, (if c ∈ S then 1 - p else 1) from
    Finset.prod_congr rfl fun c _ => by by_cases hc : c ∈ S <;> simp [hc]]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

/-! ### The estimator -/

/-- Leung's [neighborhood-exposure Horvitz–Thompson estimate](goal)
`(1/n) ∑ᵢ (T₁ᵢ/p₁ᵢ − T₀ᵢ/p₀ᵢ) Yᵢ`, for [a treatment probability](hyp:p), [a
clustering](hyp:clus), [the clusters each unit's exposure watches](hyp:Γ), [potential
outcomes](hyp:μ) and [a cluster assignment](hyp:z). In the paper `Γ i` is the set of clusters
meeting `i`'s `κₙ`-neighborhood. -/
noncomputable def expHat (p : ℝ) (clus : U → C) (Γ : U → Finset C)
    (μ : U → (U → Bool) → ℝ) (z : C → Bool) : ℝ :=
  (1 / (Fintype.card U : ℝ)) *
    ∑ i, (T1 (Γ i) z / p ^ (Γ i).card - T0 (Γ i) z / (1 - p) ^ (Γ i).card) *
      μ i (lift clus z)

omit [DecidableEq U] [DecidableEq C] [Fintype C] in
/-- Watching only a unit's own cluster recovers the Horvitz–Thompson estimator of
`Estimator.lean`: with `κ` below the unit spacing, Leung's estimator is plain HT. -/
theorem expHat_singleton (p : ℝ) (clus : U → C) (μ : U → (U → Bool) → ℝ) (z : C → Bool) :
    expHat p clus (fun i => {clus i}) μ z = tauHat p clus μ z := by
  unfold expHat tauHat
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [T1, T0, unitTreatInd, treatInd]
  split_ifs <;> simp

/-! ### Independence across blocks and mixed moments -/

/-- Functions of a block of clusters and of its complement are independent under the cluster
design (Causalean's `E_prod_block_mul`). -/
lemma E_mul_block (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A : Finset C)
    (f g : (C → Bool) → ℝ)
    (hf : ∀ z z' : C → Bool, (∀ c ∈ A, z c = z' c) → f z = f z')
    (hg : ∀ z z' : C → Bool, (∀ c ∉ A, z c = z' c) → g z = g z') :
    (design (C := C) p hp0 hp1).E (fun z => f z * g z)
      = (design (C := C) p hp0 hp1).E f * (design (C := C) p hp0 hp1).E g := by
  unfold design clusterDesign bernoulliDesign
  exact FiniteDesign.E_prod_block_mul _ A f g hf hg

lemma E_ind (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (c : C) :
    (design (C := C) p hp0 hp1).E (fun z => if z c then (1 : ℝ) else 0) = p := by
  unfold design clusterDesign bernoulliDesign
  rw [FiniteDesign.E_prod_apply (fun _ => coinDesign p hp0 hp1) c (fun b => if b then 1 else 0),
    coinDesign_E]
  simp

/-- `E[T₁(S) · 1{z c}]`: `p^|S|` if `c` is watched, `p^|S| · p` otherwise. -/
lemma E_T1_mul_ind (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset C) (c : C) :
    (design (C := C) p hp0 hp1).E (fun z => T1 S z * (if z c then (1 : ℝ) else 0))
      = p ^ S.card * (if c ∈ S then 1 else p) := by
  by_cases hc : c ∈ S
  · rw [if_pos hc, mul_one, ← E_T1 p hp0 hp1 S]
    refine FiniteDesign.E_congr _ fun z => ?_
    rcases T1_eq_one_or_zero S z with ⟨h, hall⟩ | h
    · simp [h, hall c hc]
    · simp [h]
  · rw [if_neg hc, E_mul_block p hp0 hp1 S (T1 S) _ (fun z z' h => ?_) (fun z z' h => ?_),
      E_T1, E_ind]
    · exact Finset.prod_congr rfl fun c hc => by rw [h c hc]
    · rw [h c hc]

/-- `E[T₀(S) · 1{z c}]`: `0` if `c` is watched, `(1 − p)^|S| · p` otherwise. -/
lemma E_T0_mul_ind (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset C) (c : C) :
    (design (C := C) p hp0 hp1).E (fun z => T0 S z * (if z c then (1 : ℝ) else 0))
      = (1 - p) ^ S.card * (if c ∈ S then 0 else p) := by
  by_cases hc : c ∈ S
  · rw [if_pos hc, mul_zero]
    rw [(design (C := C) p hp0 hp1).E_congr (Y := fun _ => (0 : ℝ)) fun z => ?_,
      FiniteDesign.E_const]
    rcases T0_eq_one_or_zero S z with ⟨h, hall⟩ | h
    · simp [h, hall c hc]
    · simp [h]
  · rw [if_neg hc, E_mul_block p hp0 hp1 S (T0 S) _ (fun z z' h => ?_) (fun z z' h => ?_),
      E_T0, E_ind]
    · exact Finset.prod_congr rfl fun c hc => by rw [h c hc]
    · rw [h c hc]

end ExperimentLib
