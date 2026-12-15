/-
Park & Wager, "Treatment effect estimation under convergent network interference"
(arXiv:2603.25032v2), §2.1: the setting. See
`docs/notes/park-wager-convergent-interference-proof-check.md`.

Anonymous interference `Yᵢ = fᵢ(Wᵢ, Rᵢ)`, with `Rᵢ` the treated share of `i`'s neighbors (`share`,
denominator `dᵢ = degC i = max 1 |N i|`), under Bernoulli(`π`) assignment (`bern`).

* Estimators and estimand: `htPW` (Causalean's `htEst` at constant `π`; `htPW_eq` is the paper's
  display), `hajekPW`, `adePW`. `adePW_eq_ade`: `τ̄` is Hu–Li–Wager's ADE whenever `Rᵢ` ignores
  `Wᵢ`, in every design; so HT is exactly unbiased on a simple graph (`htPW_unbiased`).
* Self-loops: Lemma 2's construction `graphonMatrix` copies the graphon's diagonal
  (`graphonMatrix_diag`); with every loop present `E[τ̂] − τ̄ = 1/n` (`loop_ht_bias`).
-/
module

public import ExperimentLib.Statistics.DesignBased.Designs
public import ExperimentLib.Core.Model.DirectIndirectBernoulli
public import ExperimentLib.Core.Exposure.ExposureHajek

@[expose] public section

open scoped BigOperators Topology
open Finset Filter
open Causalean.Experimentation.DesignBased

namespace ExperimentLib

namespace ParkWager

variable {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

/-! ### Anonymous interference, the estimators and the estimand -/

/-- [Bernoulli assignment](goal) on [the units](hyp:U): each unit is treated independently with
[the same probability](hyp:π). -/
noncomputable abbrev bern (U : Type*) [Fintype U] [DecidableEq U] (π : ℝ) (hπ0 : 0 ≤ π)
    (hπ1 : π ≤ 1) : FiniteDesign (U → Bool) :=
  Statistics.DesignBased.bernUniform U π hπ0 hπ1

/-- For [a graph](hyp:G), [an assignment](hyp:z) and [a unit](hyp:i), the [share of treated
neighbors](goal) `Rᵢ = ∑_{j ∼ i} Wⱼ / dᵢ`, with `dᵢ = max 1 deg i`. -/
noncomputable def share (G : Graph U) (z : U → Bool) (i : U) : ℝ :=
  (∑ j ∈ G.N i, treatInd j z) / G.degC i

/-- [Anonymous-interference potential outcomes](goal) `Yᵢ(z) = fᵢ(zᵢ, Rᵢ(z))` for [an exposure
share](hyp:R) and [outcome functions](hyp:f). -/
def anonOutcome (R : (U → Bool) → U → ℝ) (f : U → Bool → ℝ → ℝ) : U → (U → Bool) → ℝ :=
  fun i z => f i (z i) (R z i)

/-- The [Horvitz–Thompson estimator](goal) of the average direct effect with [treatment
probability](hyp:π), [exposure share](hyp:R) and [outcome functions](hyp:f): Causalean's `htEst`
at constant `π`. -/
noncomputable def htPW (π : ℝ) (R : (U → Bool) → U → ℝ) (f : U → Bool → ℝ → ℝ)
    (z : U → Bool) : ℝ :=
  Causalean.Experimentation.UnknownInterference.htEst (fun _ => π) (anonOutcome R f) z

/-- The [Hájek estimator](goal) `∑ Wᵢ Yᵢ / ∑ Wᵢ − ∑ (1 − Wᵢ) Yᵢ / ∑ (1 − Wᵢ)` for [an exposure
share](hyp:R) and [outcome functions](hyp:f) (an empty arm contributes `0`). -/
noncomputable def hajekPW (R : (U → Bool) → U → ℝ) (f : U → Bool → ℝ → ℝ) (z : U → Bool) : ℝ :=
  (∑ i, treatInd i z * anonOutcome R f i z) / (∑ i, treatInd i z)
    - (∑ i, (1 - treatInd i z) * anonOutcome R f i z) / (∑ i, (1 - treatInd i z))

/-- Under [Bernoulli assignment with probability `π ∈ (0, 1)`](hyp:π,hπ0,hπ1), [`hajekPW` is
the difference of the library's Hájek means of the observed outcomes](goal) for the
own-treatment exposure: the equal inclusion probabilities cancel. -/
theorem hajekPW_eq_hajekMeanObs (R : (U → Bool) → U → ℝ) (f : U → Bool → ℝ → ℝ) (π : ℝ)
    (hπ0 : 0 < π) (hπ1 : π < 1) (z : U → Bool) :
    hajekPW R f z =
      hajekMeanObs (bern U π hπ0.le hπ1.le) (fun z i => z i) id (anonOutcome R f) true z -
        hajekMeanObs (bern U π hπ0.le hπ1.le) (fun z i => z i) id (anonOutcome R f) false z := by
  have h1 : ∀ i (w : U → Bool), expoInd (fun z i => z i) id i true w = treatInd i w :=
    fun i w => by
      simp only [expoInd, expo, FiniteDesign.ind, treatInd, id]
      split_ifs <;> simp_all
  have h0 : ∀ i (w : U → Bool), expoInd (fun z i => z i) id i false w = 1 - treatInd i w :=
    fun i w => by
      simp only [expoInd, expo, FiniteDesign.ind, treatInd, id]
      split_ifs <;> simp_all
  have hT : ∀ i, prop (bern U π hπ0.le hπ1.le) (fun z i => z i) id i true = π := fun i =>
    (Statistics.DesignBased.bernUniform_E_eval (U := U) π hπ0.le hπ1.le i
      (fun c => if c = true then (1 : ℝ) else 0)).trans (by norm_num)
  have hF : ∀ i, prop (bern U π hπ0.le hπ1.le) (fun z i => z i) id i false = 1 - π := fun i =>
    (Statistics.DesignBased.bernUniform_E_eval (U := U) π hπ0.le hπ1.le i
      (fun c => if c = false then (1 : ℝ) else 0)).trans (by norm_num)
  rw [hajekMeanObs_eq_of_prop_eq _ _ _ _ _ hπ0.ne' hT,
    hajekMeanObs_eq_of_prop_eq _ _ _ _ _ (sub_ne_zero.mpr hπ1.ne') hF]
  simp only [h1, h0, hajekPW]

/-- The [average direct effect](goal) `τ̄ = (1/n) ∑ᵢ E[fᵢ(1, Rᵢ) − fᵢ(0, Rᵢ)]` under [a
design](hyp:D), [an exposure share](hyp:R) and [outcome functions](hyp:f). -/
noncomputable def adePW (D : FiniteDesign (U → Bool)) (R : (U → Bool) → U → ℝ)
    (f : U → Bool → ℝ → ℝ) : ℝ :=
  (1 / (Fintype.card U : ℝ)) * ∑ i, D.E (fun z => f i true (R z i) - f i false (R z i))

omit [DecidableEq U] in
/-- The paper's display of the HT estimator,
`(1/n) ∑ᵢ (Wᵢ/π − (1 − Wᵢ)/(1 − π)) fᵢ(Wᵢ, Rᵢ)`. -/
theorem htPW_eq (π : ℝ) (R : (U → Bool) → U → ℝ) (f : U → Bool → ℝ → ℝ) (z : U → Bool) :
    htPW π R f z = (1 / (Fintype.card U : ℝ)) *
      ∑ i, (treatInd i z / π - (1 - treatInd i z) / (1 - π)) * f i (z i) (R z i) := by
  unfold htPW Causalean.Experimentation.UnknownInterference.htEst
    Causalean.Experimentation.UnknownInterference.htSummand anonOutcome
  rw [div_eq_inv_mul, one_div]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold treatInd
  cases z i <;> simp <;> ring

/-- [The exposure share ignores each unit's own treatment](goal): `Rᵢ(z)` does not change when
`zᵢ` does. -/
def OwnFree (R : (U → Bool) → U → ℝ) : Prop :=
  ∀ z i b, R (Function.update z i b) i = R z i

omit [Fintype U] in
/-- On a simple graph (no self-loops) the treated share ignores the unit's own treatment. -/
theorem share_ownFree (G : Graph U) : OwnFree (share G) := by
  intro z i b
  unfold share
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hji : j ≠ i := fun h => G.irrefl i (h ▸ hj)
  simp [treatInd, Function.update_of_ne hji]

/-- When the share ignores the unit's own treatment, `τ̄` is Hu–Li–Wager's ADE of the
anonymous-interference outcomes, in every design. -/
theorem adePW_eq_ade (D : FiniteDesign (U → Bool)) (R : (U → Bool) → U → ℝ) (hR : OwnFree R)
    (f : U → Bool → ℝ → ℝ) : adePW D R f = ade D (anonOutcome R f) := by
  unfold adePW ade
  congr 1
  refine Finset.sum_congr rfl fun i _ => D.E_congr fun z => ?_
  simp only [pairEffect, anonOutcome, Function.update_self, hR z i true, hR z i false]

/-- For every share, `E[τ̂_HT]` is Hu–Li–Wager's ADE of the outcomes `fᵢ(zᵢ, Rᵢ(z))`, under
Bernoulli(`π`) with `π ∈ (0, 1)` (Causalean's `htEst_unbiased`). -/
theorem E_htPW (π : ℝ) (hπ0 : 0 < π) (hπ1 : π < 1) (R : (U → Bool) → U → ℝ)
    (f : U → Bool → ℝ → ℝ) :
    (bern U π hπ0.le hπ1.le).E (htPW π R f) = ade (bern U π hπ0.le hπ1.le) (anonOutcome R f) :=
  hlw_ht_ade_unbiased (anonOutcome R f) (fun _ => π) (fun _ => hπ0.le) (fun _ => hπ1.le)
    (fun _ => hπ0.ne') (fun _ => (sub_pos.mpr hπ1).ne')

/-- **HT is exactly unbiased** for `τ̄` under Bernoulli(`π`), `π ∈ (0, 1)`, whenever the share
ignores the unit's own treatment. -/
theorem htPW_unbiased_of_ownFree (π : ℝ) (hπ0 : 0 < π) (hπ1 : π < 1) (R : (U → Bool) → U → ℝ)
    (hR : OwnFree R) (f : U → Bool → ℝ → ℝ) :
    (bern U π hπ0.le hπ1.le).E (htPW π R f) = adePW (bern U π hπ0.le hπ1.le) R f := by
  rw [adePW_eq_ade _ R hR, E_htPW π hπ0 hπ1]

/-- **HT is exactly unbiased on a simple graph** (the paper's implicit finite fact): under
Bernoulli(`π`) with `π ∈ (0, 1)`, `E[τ̂_HT] = τ̄` for every graph and outcome functions. -/
theorem htPW_unbiased (π : ℝ) (hπ0 : 0 < π) (hπ1 : π < 1) (G : Graph U)
    (f : U → Bool → ℝ → ℝ) :
    (bern U π hπ0.le hπ1.le).E (htPW π (share G) f) = adePW (bern U π hπ0.le hπ1.le) (share G) f :=
  htPW_unbiased_of_ownFree π hπ0 hπ1 (share G) (share_ownFree G) f

/-! ### Self-loops: Lemma 2's construction -/

/-- [Lemma 2's construction](goal) `Gₙ(i, j) = L(i/n, j/n)` from [a graphon](hyp:L), with units
`1, …, n` stored as `0, …, n − 1`. -/
noncomputable def graphonMatrix (L : ℝ → ℝ → ℝ) (n : ℕ) : Fin n → Fin n → ℝ :=
  fun i j => L ((((i : ℕ) + 1 : ℕ) : ℝ) / n) ((((j : ℕ) + 1 : ℕ) : ℝ) / n)

/-- Lemma 2's construction copies [the graphon's diagonal](hyp:hL) onto the diagonal: a
`{0, 1}`-valued graphon with `L(u, u) = 1` (for example the constant `1`) gives [a loop at every
unit](goal), so `Gₙ` is not a simple graph. -/
theorem graphonMatrix_diag (L : ℝ → ℝ → ℝ) (hL : ∀ u, L u u = 1) (n : ℕ) (i : Fin n) :
    graphonMatrix L n i i = 1 :=
  hL _

/-- The [treated share](goal) of [an adjacency matrix](hyp:A) (loops allowed),
`∑ⱼ Aᵢⱼ Wⱼ / max 1 (∑ⱼ Aᵢⱼ)`. -/
noncomputable def matShare (A : U → U → ℝ) (z : U → Bool) (i : U) : ℝ :=
  (∑ j, A i j * treatInd j z) / max 1 (∑ j, A i j)

/-- The [adjacency matrix](goal) of [a graph](hyp:G). -/
def adj (G : Graph U) : U → U → ℝ := fun i j => if j ∈ G.N i then 1 else 0

/-- On a graph's adjacency matrix the matrix share is the graph share. -/
theorem matShare_adj (G : Graph U) : matShare (adj G) = share G := by
  funext z i
  unfold matShare share adj Graph.degC
  simp [ite_mul, Finset.sum_ite_mem]

lemma sum_treatInd_update_sub (z : U → Bool) (i : U) :
    ∑ j, treatInd j (Function.update z i true) - ∑ j, treatInd j (Function.update z i false)
      = 1 := by
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · simp [treatInd]
  · intro j _ hj
    simp [treatInd, Function.update_of_ne hj]
  · simp

/-- **With self-loops HT is biased.** If every unit is linked to every unit, itself included (the
matrix that Lemma 2's construction produces from the constant graphon `1`), and `fᵢ(w, x) = x`,
then `τ̄ = 0` but `E[τ̂_HT] = 1/n`, for every `π ∈ (0, 1)`. -/
theorem loop_ht_bias [Nonempty U] (π : ℝ) (hπ0 : 0 < π) (hπ1 : π < 1) :
    (bern U π hπ0.le hπ1.le).E
        (htPW π (matShare (fun _ _ : U => (1 : ℝ))) (fun _ _ x => x))
      = 1 / (Fintype.card U : ℝ)
    ∧ adePW (bern U π hπ0.le hπ1.le) (matShare (fun _ _ : U => (1 : ℝ))) (fun _ _ x => x) = 0 := by
  have hn : (1 : ℝ) ≤ Fintype.card U := by exact_mod_cast Fintype.card_pos
  refine ⟨?_, by simp [adePW]⟩
  rw [E_htPW π hπ0 hπ1]
  have hPairEq : ∀ i z, pairEffect (anonOutcome (matShare (fun _ _ : U => (1 : ℝ))) (fun _ _ x => x))
      i i z = 1 / (Fintype.card U : ℝ) := by
    intro i z
    simp only [pairEffect, anonOutcome, matShare, one_mul, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, max_eq_right hn]
    rw [← sub_div, sum_treatInd_update_sub]
  unfold ade
  simp only [fun i => FiniteDesign.E_congr (bern U π hπ0.le hπ1.le) (hPairEq i), FiniteDesign.E_const,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

end ParkWager

end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.ParkWager

@[deprecated (since := "2026-12-13")] alias lemma2Matrix := graphonMatrix
@[deprecated (since := "2026-12-13")] alias lemma2Matrix_diag := graphonMatrix_diag

end ExperimentLib.ParkWager
