/-
Park & Wager (arXiv:2603.25032v2), Appendix E, Lemma `permutation` (Lemma 16 in the paper's
numbering): relabeling the units jointly in the graph, the outcome functions and the assignment
leaves the HT and Hájek estimators and the ADE unchanged, and under Bernoulli(`π`) the centered
estimators have the same law after relabeling.
-/
module

public import ExperimentLib.Statistics.DesignBased.AnonymousInterference.Setting

@[expose] public section

open scoped BigOperators Topology
open Finset Filter
open Causalean.Experimentation.DesignBased
open ExperimentLib.Statistics.DesignBased.AnonymousInterference

namespace ExperimentLib

namespace ParkWager

variable {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

/-! ### Lemma `permutation`: relabeling -/

/-- [The graph relabeled](goal) by [a bijection](hyp:e): `i ∼ j` in the new graph iff
`e i ∼ e j` in [the old one](hyp:G) (the paper's `A^η(i, j) = A(η(i), η(j))`). -/
def relabel (G : Graph U) (e : V ≃ U) : Graph V where
  N i := (G.N (e i)).map e.symm.toEmbedding
  symm i j := by simp [Finset.mem_map_equiv, G.symm (e i) (e j)]
  irrefl i := by simp [Finset.mem_map_equiv, G.irrefl]

omit [Fintype U] [Fintype V] in
lemma mem_relabel (G : Graph U) (e : V ≃ U) (i j : V) :
    j ∈ (relabel G e).N i ↔ e j ∈ G.N (e i) := by
  simp [relabel, Finset.mem_map_equiv]

omit [Fintype U] [Fintype V] in
lemma card_relabel (G : Graph U) (e : V ≃ U) (i : V) :
    ((relabel G e).N i).card = (G.N (e i)).card := by
  simp [relabel]

omit [Fintype U] [Fintype V] in
lemma degC_relabel (G : Graph U) (e : V ≃ U) (i : V) : (relabel G e).degC i = G.degC (e i) := by
  simp [Graph.degC, card_relabel]

omit [Fintype U] [Fintype V] in
/-- The relabeled share at `i` under the relabeled assignment `z ∘ e` is the old share at
`e i`. -/
theorem share_relabel (G : Graph U) (e : V ≃ U) (z : U → Bool) (i : V) :
    share (relabel G e) (z ∘ e) i = share G z (e i) := by
  unfold share
  rw [degC_relabel]
  congr 1
  change ∑ j ∈ (G.N (e i)).map e.symm.toEmbedding, treatInd j (z ∘ e)
    = ∑ j ∈ G.N (e i), treatInd j z
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [treatInd]

omit [Fintype U] [Fintype V] in
lemma anonOutcome_relabel (G : Graph U) (e : V ≃ U) (f : U → Bool → ℝ → ℝ) (z : U → Bool)
    (i : V) :
    anonOutcome (share (relabel G e)) (fun v => f (e v)) i (z ∘ e)
      = anonOutcome (share G) f (e i) z := by
  simp [anonOutcome, share_relabel]

/-- **Lemma `permutation`, HT.** Relabeling [the graph](hyp:G), [the outcome functions](hyp:f)
and [the assignment](hyp:z) by the same [bijection](hyp:e) leaves [the HT estimate
unchanged](goal) (the paper's `H(B^η, b^η, w^η) = H(B, b, w)`). -/
theorem htPW_relabel (π : ℝ) (G : Graph U) (e : V ≃ U) (f : U → Bool → ℝ → ℝ) (z : U → Bool) :
    htPW π (share (relabel G e)) (fun v => f (e v)) (z ∘ e) = htPW π (share G) f z := by
  unfold htPW Causalean.Experimentation.UnknownInterference.htEst
    Causalean.Experimentation.UnknownInterference.htSummand
  rw [Fintype.card_congr e, ← e.sum_comp]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [anonOutcome_relabel, Function.comp_apply]

/-- **Lemma `permutation`, Hájek.** The same joint relabeling leaves [the Hájek estimate
unchanged](goal). -/
theorem hajekPW_relabel (G : Graph U) (e : V ≃ U) (f : U → Bool → ℝ → ℝ) (z : U → Bool) :
    hajekPW (share (relabel G e)) (fun v => f (e v)) (z ∘ e) = hajekPW (share G) f z := by
  have hT : ∀ v, treatInd v (z ∘ e) = treatInd (e v) z := fun v => rfl
  unfold hajekPW
  simp only [hT, anonOutcome_relabel]
  rw [e.sum_comp (fun u => treatInd u z * anonOutcome (share G) f u z),
    e.sum_comp (fun u => treatInd u z),
    e.sum_comp (fun u => (1 - treatInd u z) * anonOutcome (share G) f u z),
    e.sum_comp (fun u => 1 - treatInd u z)]

/-- **Exchangeability of Bernoulli assignment.** Under Bernoulli(`π`), relabeling [the
assignment](hyp:e) does not change [the expectation of any function of it](goal)
(`W ∘ e⁻¹` has the law of `W`). -/
theorem bern_E_comp_equiv (π : ℝ) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (e : V ≃ U)
    (g : (U → Bool) → ℝ) :
    (bern V π hπ0 hπ1).E (fun z => g (z ∘ e.symm)) = (bern U π hπ0 hπ1).E g := by
  rw [← bernPoly_eq_E, ← bernPoly_eq_E]
  unfold bernPoly
  rw [← (e.arrowCongr (Equiv.refl Bool)).sum_comp]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hz : (e.arrowCongr (Equiv.refl Bool)) z = z ∘ e.symm := rfl
  rw [hz]
  congr 1
  exact (e.symm.prod_comp (fun v => coinW π (z v))).symm

/-- `τ̄` is invariant under relabeling, under Bernoulli(`π`). -/
theorem adePW_relabel (π : ℝ) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (G : Graph U) (e : V ≃ U)
    (f : U → Bool → ℝ → ℝ) :
    adePW (bern V π hπ0 hπ1) (share (relabel G e)) (fun v => f (e v))
      = adePW (bern U π hπ0 hπ1) (share G) f := by
  unfold adePW
  rw [Fintype.card_congr e, ← e.sum_comp]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  have hs : ∀ z : V → Bool, share (relabel G e) z v = share G (z ∘ e.symm) (e v) := by
    intro z
    have h := share_relabel G e (z ∘ e.symm) v
    have hz : (z ∘ e.symm) ∘ e = z := by funext x; simp
    rwa [hz] at h
  simp only [hs]
  exact bern_E_comp_equiv π hπ0 hπ1 e
    (fun w => f (e v) true (share G w (e v)) - f (e v) false (share G w (e v)))

/-- **Lemma `permutation`, law of HT.** Under Bernoulli(`π`), the centered HT estimator
`τ̂ − τ̄` of [the relabeled population](hyp:e) has [the same law as for the original](goal):
every [test function](hyp:φ) has the same expectation. -/
theorem permutation_law_ht (π : ℝ) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (G : Graph U) (e : V ≃ U)
    (f : U → Bool → ℝ → ℝ) (φ : ℝ → ℝ) :
    (bern V π hπ0 hπ1).E (fun z => φ (htPW π (share (relabel G e)) (fun v => f (e v)) z
        - adePW (bern V π hπ0 hπ1) (share (relabel G e)) (fun v => f (e v))))
      = (bern U π hπ0 hπ1).E
          (fun z => φ (htPW π (share G) f z - adePW (bern U π hπ0 hπ1) (share G) f)) := by
  rw [adePW_relabel, ← bern_E_comp_equiv π hπ0 hπ1 e]
  refine FiniteDesign.E_congr _ fun z => ?_
  have hz : (z ∘ e.symm) ∘ e = z := by funext x; simp
  rw [← htPW_relabel π G e f (z ∘ e.symm), hz]

/-- **Lemma `permutation`, law of Hájek.** The same for the centered Hájek estimator. -/
theorem permutation_law_hajek (π : ℝ) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (G : Graph U) (e : V ≃ U)
    (f : U → Bool → ℝ → ℝ) (φ : ℝ → ℝ) :
    (bern V π hπ0 hπ1).E (fun z => φ (hajekPW (share (relabel G e)) (fun v => f (e v)) z
        - adePW (bern V π hπ0 hπ1) (share (relabel G e)) (fun v => f (e v))))
      = (bern U π hπ0 hπ1).E
          (fun z => φ (hajekPW (share G) f z - adePW (bern U π hπ0 hπ1) (share G) f)) := by
  rw [adePW_relabel, ← bern_E_comp_equiv π hπ0 hπ1 e]
  refine FiniteDesign.E_congr _ fun z => ?_
  have hz : (z ∘ e.symm) ∘ e = z := by funext x; simp
  rw [← hajekPW_relabel G e f (z ∘ e.symm), hz]

end ParkWager

end ExperimentLib
