module

public import Causalean.Experimentation.DesignBased.Designs.BernoulliMoments

/-!
# Statistics that read only some coordinates of a product design

A statistic of a product assignment `ω : ∀ k, α k` *reads only* a block set `R` when it agrees on
any two assignments that agree on `R`. Under a product design, statistics that read disjoint
block sets are independent, so they factor in expectation and are uncorrelated. This file holds
the one definition of that predicate and the two consequences.

## Main definitions

* `ReadsOnly R F`: `F` depends only on the coordinates in `R`.

## Main results

* `ReadsOnly.mono`, `ReadsOnly.comp`: enlarging the block set, post-composing.
* `E_mul_of_disjoint`: `E[FG] = E[F] E[G]` when `F`, `G` read disjoint blocks.
* `Cov_eq_zero_of_disjoint`: such statistics are uncorrelated.
* `readsOnly_iff_dependsOnBlock`: on `U → Bool` it is Causalean's `DependsOnBlock`.

## Implementation notes

The library had four spellings of this predicate: `Saturation.ReadsOnly`
(Core/Design/SaturationDesign, now re-exported from here), `NeymanJackknife.DependsOn`
(defined as `DepOutside Nᶜ`), `DepOutside` (Core/Probability/Hoeffding, the complement form)
and Causalean's `DependsOnBlock`, plus the hypotheses written out inline in Causalean's
`E_prod_block_mul` and `Cov_prod_disjoint_zero`. The other spellings are kept because paper
statements use them; `depOutside_iff_readsOnly_compl` (Hoeffding),
`NeymanJackknife.dependsOn_iff_readsOnly` and `readsOnly_iff_dependsOnBlock` here prove them
equal to `ReadsOnly`. The two product-design results are proved from Causalean's
`E_prod_block_mul` and `Cov_prod_disjoint_zero` rather than again from independence.
-/

@[expose] public section

open Causalean.Experimentation.DesignBased

namespace ExperimentLib.Statistics.DesignBased

variable {K : Type*} [Fintype K] [DecidableEq K] {α : K → Type*} [∀ k, Fintype (α k)]

/-- A function of a block assignment [reads only the blocks in `R`](goal): it agrees on any two
assignments that agree on [those blocks](hyp:R). -/
def ReadsOnly {β : Type*} (R : Finset K) (F : (∀ k, α k) → β) : Prop :=
  ∀ ω ω' : ∀ k, α k, (∀ k ∈ R, ω k = ω' k) → F ω = F ω'

omit [Fintype K] [DecidableEq K] [∀ k, Fintype (α k)] in
/-- [Reading only `R`](hyp:h) implies [reading only any `R' ⊇ R`](goal). -/
lemma ReadsOnly.mono {β : Type*} {R R' : Finset K} {F : (∀ k, α k) → β} (h : ReadsOnly R F)
    (hR : R ⊆ R') : ReadsOnly R' F :=
  fun ω ω' hω => h ω ω' fun k hk => hω k (hR hk)

omit [Fintype K] [DecidableEq K] [∀ k, Fintype (α k)] in
/-- [A function of a statistic that reads only `R`](hyp:h) [reads only `R`](goal). -/
lemma ReadsOnly.comp {β γ : Type*} {R : Finset K} {F : (∀ k, α k) → β} (h : ReadsOnly R F)
    (g : β → γ) : ReadsOnly R (fun ω => g (F ω)) :=
  fun ω ω' hω => by simp only [h ω ω' hω]

/-- **Functions of disjoint blocks factor.** Under [a product design](hyp:D), if [`F` reads only
`S`](hyp:hF), [`G` reads only `T`](hyp:hG) and [`S`, `T` are disjoint](hyp:hST), then
[`E[FG] = E[F] E[G]`](goal). -/
theorem E_mul_of_disjoint (D : ∀ k, FiniteDesign (α k)) {S T : Finset K} (hST : Disjoint S T)
    {F G : (∀ k, α k) → ℝ} (hF : ReadsOnly S F) (hG : ReadsOnly T G) :
    (prodDesign D).E (fun ω => F ω * G ω) = (prodDesign D).E F * (prodDesign D).E G :=
  FiniteDesign.E_prod_block_mul D S F G hF fun ω ω' h =>
    hG ω ω' fun k hk => h k fun hkS => Finset.disjoint_left.mp hST hkS hk

/-- [Functions of disjoint blocks are uncorrelated](goal) under [a product design](hyp:D). -/
theorem Cov_eq_zero_of_disjoint (D : ∀ k, FiniteDesign (α k)) {S T : Finset K}
    (hST : Disjoint S T) {F G : (∀ k, α k) → ℝ} (hF : ReadsOnly S F) (hG : ReadsOnly T G) :
    (prodDesign D).Cov F G = 0 :=
  FiniteDesign.Cov_prod_disjoint_zero D S T hST F G hF hG

omit [Fintype K] [DecidableEq K] in
/-- On treatment vectors `U → Bool`, [`ReadsOnly` is Causalean's
`DependsOnBlock`](goal). -/
theorem readsOnly_iff_dependsOnBlock (N : Finset K) (F : (K → Bool) → ℝ) :
    ReadsOnly (α := fun _ => Bool) N F ↔ DependsOnBlock N F :=
  Iff.rfl

end ExperimentLib.Statistics.DesignBased
