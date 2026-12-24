/-
Ogburn et al., §3.1: the assumptions (A1)–(A5) on the errors of the network model.

Errors are unit-indexed random variables `e : ι → Ω → β` on a finite probability space, so that
each assumption is a predicate on their joint law.

* `ErrorsIndep` is (A1), `IdentDistErr` is (A2a) and (A3a), `IIDErrors` is (A5) and `IIDGiven` is
  each half of (A4).
* `UniqueContactIndep` is (A2b) and (A3b) as printed (`∃! k`), `FarPairIndep` the pairwise reading
  with `∄ k`, and `FarIndep` the repair: joint independence of the errors of any two sets of units
  with no tie or mutual contact between them, which is what §3.5 writes as `{C_I} ⊥ {C_J}`.
* `blockIndep_of_errorsIndep`: (A1) gives the block form `BlockIndep` that identification uses.
* `farIndep_of_idx`: errors that read independent coordinates, with a coordinate shared only by
  units within two hops, satisfy `FarIndep`.
* `cov_eq_zero_of_farIndep`, `var_sum_eq_ball_four`: under `FarIndep`, statistics that read the
  errors one hop away are uncorrelated beyond four hops, and the variance of their sum is the sum
  of covariances over pairs within four hops, not two.
-/
module

public import ExperimentLib.Papers.Ogburn.Identification
public import ExperimentLib.Core.GraphBall
public import ExperimentLib.Statistics.DesignBased.DependencyVariance

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib
namespace Ogburn

/-! ### Independent products of two laws -/

section ProdLaw

variable {ΩA ΩY : Type*} [Fintype ΩA] [Fintype ΩY]

/-- The [independent product](goal) of [two finite laws](hyp:P,Q). -/
def prodLaw (P : FiniteDesign ΩA) (Q : FiniteDesign ΩY) : FiniteDesign (ΩA × ΩY) where
  p ω := P.p ω.1 * Q.p ω.2
  p_nonneg ω := mul_nonneg (P.p_nonneg _) (Q.p_nonneg _)
  p_sum := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, Q.p_sum, mul_one, P.p_sum]

/-- [The independent product satisfies `BlockIndep`](goal). -/
lemma prodLaw_blockIndep (P : FiniteDesign ΩA) (Q : FiniteDesign ΩY) :
    BlockIndep (prodLaw P Q) P Q := fun _ _ => rfl

/-- [Expectations under an independent product are iterated](goal). -/
lemma E_prodLaw (P : FiniteDesign ΩA) (Q : FiniteDesign ΩY) (F : ΩA × ΩY → ℝ) :
    (prodLaw P Q).E F = P.E fun a => Q.E fun b => F (a, b) :=
  E_of_blockIndep _ P Q (prodLaw_blockIndep P Q) fun a b => F (a, b)

end ProdLaw

/-! ### The assumptions -/

section Defs

variable {ι Ω β γ δ : Type*} [Fintype Ω]

/-- [Two statistics are independent under a finite law](goal):
`E[g(X) h(Y)] = E[g(X)] E[h(Y)]` for all real functions `g` and `h`. -/
def PairIndep (P : FiniteDesign Ω) (X : Ω → β) (Y : Ω → γ) : Prop :=
  ∀ (g : β → ℝ) (h : γ → ℝ), P.E (fun ω => g (X ω) * h (Y ω))
    = P.E (fun ω => g (X ω)) * P.E (fun ω => h (Y ω))

/-- **(A1).** [The error vectors `(ε_C,i)ᵢ`, `(ε_X,i)ᵢ` and `(ε_Y,i)ᵢ`](hyp:eC,eX,eY) are
[mutually independent](goal): the expectation of a product of functions of the three vectors
factors. Nothing is said about dependence across units within a vector. -/
def ErrorsIndep (P : FiniteDesign Ω) (eC : ι → Ω → β) (eX : ι → Ω → γ) (eY : ι → Ω → δ) : Prop :=
  ∀ (f : (ι → β) → ℝ) (g : (ι → γ) → ℝ) (h : (ι → δ) → ℝ),
    P.E (fun ω => f (fun i => eC i ω) * g (fun i => eX i ω) * h (fun i => eY i ω))
      = P.E (fun ω => f fun i => eC i ω) * P.E (fun ω => g fun i => eX i ω)
        * P.E (fun ω => h fun i => eY i ω)

/-- **(A2a), (A3a).** [The unit errors are identically distributed](goal). (A2a) asks this of
`ε_X` and of `ε_Y`, (A3a) of `ε_C`. -/
def IdentDistErr (P : FiniteDesign Ω) (e : ι → Ω → β) : Prop :=
  ∀ i j (g : β → ℝ), P.E (fun ω => g (e i ω)) = P.E (fun ω => g (e j ω))

/-- **(A5).** [The unit errors are independent and identically distributed](goal). -/
def IIDErrors [Fintype ι] (P : FiniteDesign Ω) (e : ι → Ω → β) : Prop :=
  IdentDistErr P e ∧
    ∀ g : ι → β → ℝ, P.E (fun ω => ∏ i, g i (e i ω)) = ∏ i, P.E fun ω => g i (e i ω)

/-- The [conditional mean `E[X | Z = z]`](goal) on a finite law (`0` if `P(Z = z) = 0`). -/
noncomputable def condMean [DecidableEq γ] (P : FiniteDesign Ω) (Z : Ω → γ) (z : γ)
    (X : Ω → ℝ) : ℝ :=
  P.E (fun ω => X ω * FiniteDesign.ind (fun ω => Z ω = z) ω) / P.Pr fun ω => Z ω = z

/-- **Each half of (A4).** [Given `Z`, the unit errors are independent and identically
distributed](goal): for every value `z` of positive probability, conditional means of functions of
one error agree across units and conditional means of products factor. (A4) asks this of `ε_X`
given `C`, and of `ε_Y` given `(C, X)`. -/
def IIDGiven [Fintype ι] [DecidableEq γ] (P : FiniteDesign Ω) (e : ι → Ω → β) (Z : Ω → γ) :
    Prop :=
  ∀ z, P.Pr (fun ω => Z ω = z) ≠ 0 →
    (∀ i j (g : β → ℝ), condMean P Z z (fun ω => g (e i ω)) = condMean P Z z fun ω => g (e j ω)) ∧
      ∀ g : ι → β → ℝ,
        condMean P Z z (fun ω => ∏ i, g i (e i ω)) = ∏ i, condMean P Z z fun ω => g i (e i ω)

variable [DecidableEq ι]

/-- [`j ∈ B₂(i)` iff `i` and `j` share a tie or a mutual contact](goal), with the paper's
convention `A_ii = 1` (`A_ij = 1` iff `j ∈ N[i]`). -/
lemma mem_ball_two_iff (G : Graph ι) (i j : ι) :
    j ∈ G.ball 2 i ↔ ∃ k, k ∈ G.cnbhd i ∧ j ∈ G.cnbhd k := by
  rw [Graph.mem_ball_succ, Graph.ball_one]

/-- **(A2b) as printed.** For [a network](hyp:G), [a law](hyp:P) and [unit errors](hyp:e):
[`eᵢ ⊥ eⱼ` whenever `A_ij = 0` and there is exactly one `k` with `A_ik = A_kj = 1`](goal). -/
def UniqueContactIndep (G : Graph ι) (P : FiniteDesign Ω) (e : ι → Ω → β) : Prop :=
  ∀ i j, j ∉ G.cnbhd i → (∃! k, k ∈ G.cnbhd i ∧ j ∈ G.cnbhd k) → PairIndep P (e i) (e j)

/-- **(A2b) with `∄` for `∃!`, pairwise.** [`eᵢ ⊥ eⱼ` whenever `i` and `j` share no tie and no
mutual contact, that is `j ∉ B₂(i)`](goal). -/
def FarPairIndep (G : Graph ι) (P : FiniteDesign Ω) (e : ι → Ω → β) : Prop :=
  ∀ i j, j ∉ G.ball 2 i → PairIndep P (e i) (e j)

/-- **(A2b) and (A3b), repaired.** [For any two sets `I` and `J` of units with no tie and no
mutual contact between them, the errors of `I` are jointly independent of the errors of
`J`](goal). (A2b) asks this of `ε_X` and of `ε_Y`, (A3b) of `ε_C`. -/
def FarIndep (G : Graph ι) (P : FiniteDesign Ω) (e : ι → Ω → β) : Prop :=
  ∀ I J : Finset ι, (∀ i ∈ I, ∀ j ∈ J, j ∉ G.ball 2 i) →
    PairIndep P (fun ω => fun k : I => e k ω) fun ω => fun k : J => e k ω

/-- [The joint form implies the pairwise one](goal). -/
theorem FarIndep.farPairIndep {G : Graph ι} {P : FiniteDesign Ω} {e : ι → Ω → β}
    (h : FarIndep G P e) : FarPairIndep G P e := by
  intro i j hij g g'
  exact h {i} {j} (fun a ha b hb => by
      rw [Finset.mem_singleton] at ha hb; subst ha; subst hb; exact hij)
    (fun f => g (f ⟨i, Finset.mem_singleton_self i⟩))
    (fun f => g' (f ⟨j, Finset.mem_singleton_self j⟩))

end Defs

/-! ### (A1) gives the block form -/

section Block

variable {ΩA ΩY : Type*} [Fintype ΩA] [Fintype ΩY]

/-- [A point probability is the expectation of an indicator](goal). -/
lemma p_eq_E_ite {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (P : FiniteDesign Ω) (x : Ω) :
    P.p x = P.E fun ω => if ω = x then 1 else 0 := by
  simp [FiniteDesign.E]

/-- [If the two coordinates of a law are independent, the law is the product of its
marginals](goal). -/
theorem blockIndep_of_pairIndep (P : FiniteDesign (ΩA × ΩY))
    (h : PairIndep P Prod.fst Prod.snd) : BlockIndep P (P.map Prod.fst) (P.map Prod.snd) := by
  classical
  intro a b
  rw [p_eq_E_ite P, p_eq_E_ite (P.map Prod.fst), p_eq_E_ite (P.map Prod.snd),
    FiniteDesign.E_map, FiniteDesign.E_map]
  rw [← h (fun x => if x = a then 1 else 0) fun y => if y = b then 1 else 0]
  refine P.E_congr fun ω => ?_
  obtain ⟨x, y⟩ := ω
  by_cases h1 : x = a <;> by_cases h2 : y = b <;> simp [h1, h2]

/-- **(A1) in the form identification uses.** For a law of `((ε_C, ε_X, ()), ε_Y)` (no
intervention randomization) satisfying [(A1)](hyp:h), [the pre-outcome errors and the outcome
errors form a product law](goal). -/
theorem blockIndep_of_errorsIndep {ι EC EX EY : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype EC] [Fintype EX] [Fintype EY]
    (P : FiniteDesign (((ι → EC) × (ι → EX) × Unit) × (ι → EY)))
    (h : ErrorsIndep P (fun i ω => ω.1.1 i) (fun i ω => ω.1.2.1 i) fun i ω => ω.2 i) :
    BlockIndep P (P.map Prod.fst) (P.map Prod.snd) := by
  classical
  intro a b
  have h1 := h (fun x => if x = a.1 then 1 else 0) (fun x => if x = a.2.1 then 1 else 0)
    fun y => if y = b then 1 else 0
  have h2 := h (fun x => if x = a.1 then 1 else 0) (fun x => if x = a.2.1 then 1 else 0)
    fun _ => 1
  rw [P.E_const, mul_one] at h2
  rw [p_eq_E_ite P, p_eq_E_ite (P.map Prod.fst), p_eq_E_ite (P.map Prod.snd),
    FiniteDesign.E_map, FiniteDesign.E_map]
  have e1 : P.E (fun ω => if ω = (a, b) then (1 : ℝ) else 0)
      = P.E fun ω => (if (fun i => ω.1.1 i) = a.1 then (1 : ℝ) else 0)
        * (if (fun i => ω.1.2.1 i) = a.2.1 then 1 else 0)
        * if (fun i => ω.2 i) = b then 1 else 0 := by
    refine P.E_congr fun ω => ?_
    obtain ⟨⟨c, x, u⟩, y⟩ := ω
    obtain ⟨c', x', u'⟩ := a
    by_cases hc : c = c' <;> by_cases hx : x = x' <;> by_cases hy : y = b <;>
      simp [hc, hx, hy]
  have e2 : P.E (fun ω => if ω.1 = a then (1 : ℝ) else 0)
      = P.E fun ω => (if (fun i => ω.1.1 i) = a.1 then (1 : ℝ) else 0)
        * (if (fun i => ω.1.2.1 i) = a.2.1 then 1 else 0) * 1 := by
    refine P.E_congr fun ω => ?_
    obtain ⟨⟨c, x, u⟩, y⟩ := ω
    obtain ⟨c', x', u'⟩ := a
    by_cases hc : c = c' <;> by_cases hx : x = x' <;> simp [hc, hx]
  rw [e1, h1, e2, h2]

end Block

/-! ### Constructions that satisfy the assumptions -/

section Idx

variable {ι κ β : Type*} [Fintype κ] [DecidableEq κ] [Fintype β]

/-- [Errors that read different independent coordinates are independent](goal). -/
lemma pairIndep_of_idx_ne (D : κ → FiniteDesign β) (idx : ι → κ) {i j : ι}
    (h : idx i ≠ idx j) :
    PairIndep (prodDesign D) (fun w => w (idx i)) fun w => w (idx j) := by
  intro g g'
  rw [FiniteDesign.E_prod_apply D (idx i) g, FiniteDesign.E_prod_apply D (idx j) g']
  exact FiniteDesign.E_prod_apply₂ D h g g'

/-- **A sufficient condition for the joint form.** If [each error reads one coordinate `idx i` of a
product law](hyp:D,idx) and [two units read the same coordinate only when they are within two
hops](hyp:hidx), then [the errors satisfy `FarIndep`](goal). -/
theorem farIndep_of_idx [DecidableEq ι] (G : Graph ι) (D : κ → FiniteDesign β) (idx : ι → κ)
    (hidx : ∀ i j, idx i = idx j → j ∈ G.ball 2 i) :
    FarIndep G (prodDesign D) fun i w => w (idx i) := by
  intro I J hIJ g h
  refine FiniteDesign.E_prod_block_mul D (I.image idx) _ _ (fun w w' hw => ?_) fun w w' hw => ?_
  · exact congrArg g (funext fun k => hw _ (Finset.mem_image_of_mem idx k.2))
  · refine congrArg h (funext fun k => hw _ fun hk => ?_)
    obtain ⟨i, hi, hik⟩ := Finset.mem_image.mp hk
    exact hIJ i hi k k.2 (hidx i k hik)

/-- [Errors that each read one coordinate of an i.i.d. product are identically
distributed](goal). -/
lemma identDistErr_of_idx (D : FiniteDesign β) (idx : ι → κ) :
    IdentDistErr (prodDesign fun _ => D) fun i w => w (idx i) := by
  intro i j g
  rw [FiniteDesign.E_prod_apply (fun _ => D) (idx i) g,
    FiniteDesign.E_prod_apply (fun _ => D) (idx j) g]

end Idx

section Transfer

variable {ι Ω Ω' β : Type*} [Fintype Ω] [Fintype Ω']
  {P : FiniteDesign Ω} {P' : FiniteDesign Ω'} {e : ι → Ω → β} {e' : ι → Ω' → β}

/-- [Identical distribution depends only on the joint law of the errors](goal). -/
lemma IdentDistErr.transfer (hlaw : ∀ F : (ι → β) → ℝ,
      P.E (fun ω => F fun i => e i ω) = P'.E fun ω => F fun i => e' i ω)
    (h : IdentDistErr P' e') : IdentDistErr P e := fun i j g =>
  (hlaw fun x => g (x i)).trans ((h i j g).trans (hlaw fun x => g (x j)).symm)

/-- [Independence of two errors depends only on the joint law of the errors](goal). -/
lemma PairIndep.transfer (hlaw : ∀ F : (ι → β) → ℝ,
      P.E (fun ω => F fun i => e i ω) = P'.E fun ω => F fun i => e' i ω) {i j : ι}
    (h : PairIndep P' (e' i) (e' j)) : PairIndep P (e i) (e j) := fun g g' =>
  (hlaw fun x => g (x i) * g' (x j)).trans ((h g g').trans
    (congrArg₂ _ (hlaw fun x => g (x i)).symm (hlaw fun x => g' (x j)).symm))

/-- [The joint form depends only on the joint law of the errors](goal). -/
lemma FarIndep.transfer [DecidableEq ι] {G : Graph ι} (hlaw : ∀ F : (ι → β) → ℝ,
      P.E (fun ω => F fun i => e i ω) = P'.E fun ω => F fun i => e' i ω)
    (h : FarIndep G P' e') : FarIndep G P e := fun I J hIJ g g' =>
  (hlaw fun x => g (fun k : I => x k) * g' fun k : J => x k).trans ((h I J hIJ g g').trans
    (congrArg₂ _ (hlaw fun x => g fun k : I => x k).symm
      (hlaw fun x => g' fun k : J => x k).symm))

end Transfer

/-! ### Radius four under the joint form -/

section RadiusFour

variable {ι Ω β : Type*} [Fintype Ω] [DecidableEq ι]

/-- **The dependency radius under (A3b) is four.** Under [the joint form of (A3b)](hyp:he), let
[each `Uᵢ` read the errors of `i`'s closed neighbourhood](hyp:hU), as the covariate component
`f_C,i` of the influence function does through `Wᵢ` under a static intervention. Then
[`Cov(Uᵢ, Uⱼ) = 0` for units more than four hops apart](hyp:hij,goal). -/
theorem cov_eq_zero_of_farIndep (G : Graph ι) (P : FiniteDesign Ω) (e : ι → Ω → β)
    (he : FarIndep G P e) (U : ι → (ι → β) → ℝ)
    (hU : ∀ i x x', (∀ k ∈ G.cnbhd i, x k = x' k) → U i x = U i x') {i j : ι}
    (hij : j ∉ G.ball 4 i) :
    P.Cov (fun ω => U i fun k => e k ω) (fun ω => U j fun k => e k ω) = 0 := by
  obtain ⟨ω₀⟩ : Nonempty Ω := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    simpa using P.p_sum
  have hfar : ∀ a ∈ G.cnbhd i, ∀ b ∈ G.cnbhd j, b ∉ G.ball 2 a := by
    intro a ha b hb hab
    refine hij ?_
    rw [← Graph.ball_one] at ha hb
    exact G.mem_ball_trans (r := 3) (s := 1) (G.mem_ball_trans (r := 1) (s := 2) ha hab)
      (G.mem_ball_comm.mp hb)
  have hrestr : ∀ (l : ι) (ω : Ω), U l (fun k => e k ω)
      = (fun r : (G.cnbhd l) → β => U l fun k => if h : k ∈ G.cnbhd l then r ⟨k, h⟩ else e k ω₀)
        fun k => e k ω := by
    intro l ω
    refine hU l _ _ fun k hk => ?_
    simp [hk]
  rw [FiniteDesign.Cov_eq]
  have key := he (G.cnbhd i) (G.cnbhd j) hfar
    (fun r => U i fun k => if h : k ∈ G.cnbhd i then r ⟨k, h⟩ else e k ω₀)
    (fun r => U j fun k => if h : k ∈ G.cnbhd j then r ⟨k, h⟩ else e k ω₀)
  rw [P.E_congr fun ω => congrArg₂ (· * ·) (hrestr i ω) (hrestr j ω), P.E_congr (hrestr i),
    P.E_congr (hrestr j)]
  exact sub_eq_zero.mpr key

/-- **The variance under (A3b), corrected.** Under [the joint form of (A3b)](hyp:he), for
[statistics that read the errors of closed neighbourhoods](hyp:hU),
[`Var(∑ Uᵢ) = ∑ᵢ ∑_{j ∈ B₄(i)} Cov(Uᵢ, Uⱼ)`](goal). The appendix sums over `B₂(i)`. -/
theorem var_sum_eq_ball_four [Fintype ι] (G : Graph ι) (P : FiniteDesign Ω) (e : ι → Ω → β)
    (he : FarIndep G P e) (U : ι → (ι → β) → ℝ)
    (hU : ∀ i x x', (∀ k ∈ G.cnbhd i, x k = x' k) → U i x = U i x') :
    P.Var (fun ω => ∑ i, U i fun k => e k ω)
      = ∑ i, ∑ j ∈ G.ball 4 i, P.Cov (fun ω => U i fun k => e k ω) fun ω => U j fun k => e k ω :=
  Statistics.DesignBased.Var_sum_eq_sum_nbhd P (fun i ω => U i fun k => e k ω) (G.ball 4)
    fun _ _ hj => cov_eq_zero_of_farIndep G P e he U hU hj

end RadiusFour

end Ogburn
end ExperimentLib
