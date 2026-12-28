/-
Ogburn et al., Theorem 1: a counterexample under (A2) and (A3).

For `D ≥ 1` the network has a core of `D²` units arranged in a rook's graph (two core units are
tied when they share a row or a column) and `D` leaves tied to each core unit, so
`n = D² + D³` and every `Kᵢ ≤ 3D`; `K²/n ≤ 9/(D + 1) → 0`. Any two core units share a tie or two
mutual contacts, so (A3b) lets every core unit have the same covariate `U`. A leaf's only alter is
a core unit, so `Wᵢ = U` for a share `D/(D + 1)` of the units, and the average of `m(1, Wᵢ)` tends
to `1/4 + U/2` while `ψₙ → 1/2`.

* `rookSEM`, `rookLaw`: the model (A6) and the law of its errors.
* `rook_conditions`: (A1), (A2a), (A3a), (A2b) and (A3b) (as printed and in the joint form
  `FarIndep`), (A7), and the closed forms `m(v, w) = 1/4 + w/2`, `h̄*/h̄ = 2·1{v = 1}`.
* `rook_far`: the first-order estimator with the true nuisances, `ψₙ + Dₙ(m, h̄*/h̄)`, satisfies
  `P(|ψ̂ − ψₙ| < 1/8) ≤ 192/n`.
* `rook_no_limit`: so `√Cₙ(ψ̂ − ψₙ)` has no normal limit for any `Cₙ ≥ n/K²`, degenerate or not.

The estimating-equation estimator of §3.3 with the nuisance functions known is `rookEst`. That the
TMLE with fitted nuisances differs from it by `O_p(n^{-1/2})` here is by hand (see the note).
-/
module

public import ExperimentLib.Papers.Ogburn.NetSEM
public import ExperimentLib.Papers.Ogburn.DoubleRobust
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section

open scoped BigOperators
open Finset Filter Topology MeasureTheory ProbabilityTheory
open Causalean.Experimentation.DesignBased

namespace ExperimentLib
namespace Ogburn

/-! ### Laws of independent errors -/

section Laws

variable {ΩA ΩB ΩZ ΩY : Type*} [Fintype ΩA] [Fintype ΩB] [Fintype ΩZ] [Fintype ΩY]
  (A : FiniteDesign ΩA) (B : FiniteDesign ΩB) (Z : FiniteDesign ΩZ) (Q : FiniteDesign ΩY)

/-- [The iterated expectation under a law with four independent blocks](goal). -/
lemma E_prodLaw_four (F : (ΩA × ΩB × ΩZ) × ΩY → ℝ) :
    (prodLaw (prodLaw A (prodLaw B Z)) Q).E F
      = A.E fun a => B.E fun b => Z.E fun z => Q.E fun y => F ((a, b, z), y) := by
  simp only [E_prodLaw]

end Laws

section IID

variable {ι Ω β : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι] [Fintype β]

/-- [Errors whose joint law is i.i.d.](hyp:hlaw) satisfy [(A2) in the printed and in the joint
form](goal), on any network. -/
lemma conditions_of_iid (G : Graph ι) (P : FiniteDesign Ω) (e : ι → Ω → β) (Q : FiniteDesign β)
    (hlaw : ∀ F : (ι → β) → ℝ, P.E (fun ω => F fun i => e i ω)
      = (prodDesign fun _ : ι => Q).E fun w => F fun i => w (id i)) :
    IdentDistErr P e ∧ UniqueContactIndep G P e ∧ FarIndep G P e := by
  refine ⟨(identDistErr_of_idx Q (id : ι → ι)).transfer hlaw, fun i j hij _ => ?_, ?_⟩
  · refine PairIndep.transfer (e' := fun i (w : ι → β) => w (id i)) hlaw
      (pairIndep_of_idx_ne (fun _ => Q) id ?_)
    rintro rfl
    exact hij (G.mem_cnbhd_self _)
  · refine FarIndep.transfer (e' := fun i (w : ι → β) => w (id i)) hlaw
      (farIndep_of_idx G (fun _ => Q) id fun i j h => ?_)
    obtain rfl : i = j := h
    exact G.mem_ball_self 2 i

end IID

/-! ### The network -/

/-- The [core units](goal): the squares of a `D × D` board. -/
abbrev RCore (D : ℕ) := Fin D × Fin D

/-- The [leaves](goal): `D` for each core unit. -/
abbrev RLeaf (D : ℕ) := RCore D × Fin D

/-- The [units](goal). -/
abbrev RUnit (D : ℕ) := RCore D ⊕ RLeaf D

/-- [Ties](goal): two core units in the same row or column, and a core unit and its leaves. -/
def rookAdj {D : ℕ} : RUnit D → RUnit D → Prop
  | .inl p, .inl q => p ≠ q ∧ (p.1 = q.1 ∨ p.2 = q.2)
  | .inl p, .inr l => l.1 = p
  | .inr l, .inl p => l.1 = p
  | .inr _, .inr _ => False

instance {D : ℕ} : DecidableRel (rookAdj (D := D))
  | .inl p, .inl q => inferInstanceAs (Decidable (p ≠ q ∧ (p.1 = q.1 ∨ p.2 = q.2)))
  | .inl p, .inr l => inferInstanceAs (Decidable (l.1 = p))
  | .inr l, .inl p => inferInstanceAs (Decidable (l.1 = p))
  | .inr _, .inr _ => inferInstanceAs (Decidable False)

/-- The [rook's graph with `D` leaves on each core unit](goal). -/
def rook (D : ℕ) : Graph (RUnit D) where
  N i := univ.filter (rookAdj i)
  symm i j := by
    simp only [mem_filter, mem_univ, true_and]
    rcases i with p | l <;> rcases j with q | l' <;> simp only [rookAdj]
    constructor <;> rintro ⟨h, h'⟩ <;>
      exact ⟨h.symm, h'.imp Eq.symm Eq.symm⟩
  irrefl i := by
    simp only [mem_filter, mem_univ, true_and]
    rcases i with p | l <;> simp [rookAdj]

lemma mem_rook_N {D : ℕ} {i j : RUnit D} : j ∈ (rook D).N i ↔ rookAdj i j := by
  simp [rook]

lemma mem_rook_cnbhd {D : ℕ} {i j : RUnit D} : j ∈ (rook D).cnbhd i ↔ j = i ∨ rookAdj i j := by
  rw [Graph.cnbhd, mem_insert, mem_rook_N]

/-- [`n = D² + D³`](goal). -/
lemma card_RUnit (D : ℕ) : (Fintype.card (RUnit D) : ℝ) = (D : ℝ) ^ 2 * (1 + D) := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  push_cast
  ring

/-- [Every `Kᵢ ≤ 3D`](goal). -/
lemma closedDeg_rook_le (D : ℕ) (i : RUnit D) : closedDeg (rook D) i ≤ 3 * D := by
  unfold closedDeg
  rcases i with p | l
  · have hsub : (rook D).cnbhd (.inl p) ⊆
        ((univ : Finset (Fin D)).image (fun k => (.inl (p.1, k) : RUnit D)) ∪
          (univ : Finset (Fin D)).image fun k => (.inl (k, p.2) : RUnit D)) ∪
          (univ : Finset (Fin D)).image fun k => (.inr (p, k) : RUnit D) := by
      intro j hj
      rw [mem_rook_cnbhd] at hj
      simp only [mem_union, mem_image, mem_univ, true_and]
      rcases hj with rfl | hj
      · exact Or.inl (Or.inl ⟨p.2, rfl⟩)
      · rcases j with q | l
        · rcases hj.2 with h | h
          · exact Or.inl (Or.inl ⟨q.2, by rw [h]⟩)
          · exact Or.inl (Or.inr ⟨q.1, by rw [h]⟩)
        · obtain rfl : l.1 = p := hj
          exact Or.inr ⟨l.2, rfl⟩
    refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
    have h1 := card_union_le ((univ : Finset (Fin D)).image fun k => (.inl (p.1, k) : RUnit D))
      ((univ : Finset (Fin D)).image fun k => (.inl (k, p.2) : RUnit D))
    have c1 := card_image_le (s := (univ : Finset (Fin D)))
      (f := fun k => (.inl (p.1, k) : RUnit D))
    have c2 := card_image_le (s := (univ : Finset (Fin D)))
      (f := fun k => (.inl (k, p.2) : RUnit D))
    have c3 := card_image_le (s := (univ : Finset (Fin D)))
      (f := fun k => (.inr (p, k) : RUnit D))
    rw [card_univ, Fintype.card_fin] at c1 c2 c3
    omega
  · have hsub : (rook D).cnbhd (.inr l) ⊆ {.inr l, .inl l.1} := by
      intro j hj
      rw [mem_rook_cnbhd] at hj
      simp only [mem_insert, mem_singleton]
      rcases hj with rfl | hj
      · exact Or.inl rfl
      · rcases j with q | l'
        · obtain rfl : l.1 = q := hj
          exact Or.inr rfl
        · exact hj.elim
    have h1 := (card_le_card hsub).trans card_le_two
    have h2 : 0 < D := Fin.pos l.2
    omega

/-- The paper's [`K = maxᵢ Kᵢ`](goal). -/
def rookK (D : ℕ) : ℕ := univ.sup (closedDeg (rook D))

lemma rookK_le (D : ℕ) : rookK D ≤ 3 * D := Finset.sup_le fun i _ => closedDeg_rook_le D i

lemma rookK_pos (D : ℕ) [NeZero D] : 0 < rookK D := by
  have h : closedDeg (rook D) (.inl (0, 0)) ≤ rookK D := Finset.le_sup (mem_univ _)
  exact lt_of_lt_of_le (card_pos.mpr ⟨_, (rook D).mem_cnbhd_self _⟩) h

/-! ### The model and the law of the errors -/

/-- The [outcome](goal) `Y = 1{a ∨ b}` if `W = 1` and `1{a ∧ b}` if `W = 0`, for two fair coins. -/
noncomputable def rY (w : Bool) (e : Bool × Bool) : ℝ :=
  if (if w then e.1 || e.2 else e.1 && e.2) then 1 else 0

/-- The [regression](goal) `m(v, w) = 1/4 + w/2`. -/
noncomputable def rM (w : Bool) : ℝ := if w then 3 / 4 else 1 / 4

/-- The [model](goal): `Cᵢ = ε_C,i`, `Wᵢ = 1{some alter has Cⱼ = 1}`, `Xᵢ = Vᵢ = ε_X,i`, and
`Yᵢ = rY(Wᵢ, ε_Y,i)`. -/
noncomputable def rookSEM (D : ℕ) :
    NetSEM (rook D) Bool Bool (Bool × Bool) Bool Bool Bool Bool where
  fC _ e := e
  sC i c := decide (∃ j ∈ (rook D).N i, c j = true)
  sC_local i c c' h := by
    have h' : ∀ j ∈ (rook D).N i, c j = c' j := fun j hj => h j (mem_insert_of_mem hj)
    rw [decide_eq_decide]
    exact ⟨fun ⟨j, hj, hc⟩ => ⟨j, hj, (h' j hj) ▸ hc⟩,
      fun ⟨j, hj, hc⟩ => ⟨j, hj, (h' j hj).symm ▸ hc⟩⟩
  fX _ _ e := e
  sX i x := x i
  sX_local i _ _ h := h i ((rook D).mem_cnbhd_self i)
  fY _ _ w e := rY w e

/-- The [latent coin a unit's covariate reads](goal): all core units share one, each leaf has its
own. -/
def rookIdx {D : ℕ} : RUnit D → Option (RLeaf D)
  | .inl _ => none
  | .inr l => some l

/-- The [latent coins](goal), i.i.d. and fair. -/
noncomputable def rookLat (D : ℕ) : FiniteDesign (Option (RLeaf D) → Bool) :=
  prodDesign fun _ => coin

/-- The [covariates given the latent coins](goal). -/
def rookC {D : ℕ} (l : Option (RLeaf D) → Bool) : RUnit D → Bool := fun i => l (rookIdx i)

/-- The [law of the pre-outcome errors](goal): `ε_C` from the latent coins, `ε_X` i.i.d. fair
coins, and no intervention randomization. -/
noncomputable def rookPre (D : ℕ) :
    FiniteDesign ((RUnit D → Bool) × (RUnit D → Bool) × Unit) :=
  prodLaw ((rookLat D).map rookC) (prodLaw (prodDesign fun _ => coin) pointMass)

/-- [Two independent fair coins](goal). -/
noncomputable def twoCoins : FiniteDesign (Bool × Bool) := prodLaw coin coin

/-- The [law of the outcome errors](goal): i.i.d. pairs of fair coins. -/
noncomputable def rookEY (D : ℕ) : FiniteDesign (RUnit D → Bool × Bool) :=
  prodDesign fun _ => twoCoins

/-- The [law of all errors](goal). -/
noncomputable def rookLaw (D : ℕ) :
    FiniteDesign (((RUnit D → Bool) × (RUnit D → Bool) × Unit) × (RUnit D → Bool × Bool)) :=
  prodLaw (rookPre D) (rookEY D)

/-- [The iterated expectation](goal) over the latent coins, `ε_X` and `ε_Y`. -/
lemma E_rookLaw (D : ℕ)
    (F : ((RUnit D → Bool) × (RUnit D → Bool) × Unit) × (RUnit D → Bool × Bool) → ℝ) :
    (rookLaw D).E F = (rookLat D).E fun l => (prodDesign fun _ => coin).E fun x =>
      (rookEY D).E fun y => F ((rookC l, x, ()), y) := by
  unfold rookLaw rookPre
  rw [E_prodLaw_four, FiniteDesign.E_map]
  refine FiniteDesign.E_congr _ fun l => FiniteDesign.E_congr _ fun x => ?_
  rw [FiniteDesign.E_congr _ (Y := fun _ => (rookEY D).E fun y => F ((rookC l, x, ()), y)),
    FiniteDesign.E_const]
  exact fun _ => rfl

/-- [`Wᵢ` as a function of the covariates](goal). -/
noncomputable def rW {D : ℕ} (c : RUnit D → Bool) (i : RUnit D) : Bool := (rookSEM D).sC i c

/-- [A leaf's `W` is the covariate of its core unit](goal). -/
lemma rW_leaf {D : ℕ} (c : RUnit D → Bool) (l : RLeaf D) : rW c (.inr l) = c (.inl l.1) := by
  have h : (∃ j ∈ (rook D).N (.inr l), c j = true) ↔ c (.inl l.1) = true := by
    constructor
    · rintro ⟨j, hj, hc⟩
      rw [mem_rook_N] at hj
      rcases j with q | l'
      · obtain rfl : l.1 = q := hj
        exact hc
      · exact hj.elim
    · exact fun hc => ⟨.inl l.1, mem_rook_N.mpr rfl, hc⟩
  change decide (∃ j ∈ (rook D).N (.inr l), c j = true) = _
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  exact h

/-! ### The assumptions hold -/

/-- [Two units that read the same latent coin are within two hops](goal). -/
lemma rookIdx_near {D : ℕ} (i j : RUnit D) (h : rookIdx i = rookIdx j) :
    j ∈ (rook D).ball 2 i := by
  rw [mem_ball_two_iff]
  rcases i with p | l <;> rcases j with q | l' <;> simp only [rookIdx] at h
  · refine ⟨.inl (p.1, q.2), ?_, ?_⟩ <;> rw [mem_rook_cnbhd]
    · by_cases hpq : p = (p.1, q.2)
      · exact Or.inl (by rw [← hpq])
      · exact Or.inr ⟨hpq, Or.inl rfl⟩
    · by_cases hpq : (p.1, q.2) = q
      · exact Or.inl (by rw [hpq])
      · exact Or.inr ⟨hpq, Or.inr rfl⟩
  · cases h
  · cases h
  · obtain rfl : l = l' := Option.some.inj h
    exact ⟨.inr l, (rook D).mem_cnbhd_self _, (rook D).mem_cnbhd_self _⟩

/-- [Two core units that are not tied have two mutual contacts](goal), so the printed (A3b), which
asks for exactly one, says nothing about them. -/
lemma rook_not_unique {D : ℕ} (p q : RCore D) (h : (.inl q : RUnit D) ∉ (rook D).cnbhd (.inl p)) :
    ¬ ∃! k, k ∈ (rook D).cnbhd (.inl p) ∧ (.inl q : RUnit D) ∈ (rook D).cnbhd k := by
  rintro ⟨k, _, huniq⟩
  rw [mem_rook_cnbhd, not_or] at h
  have hne : q ≠ p := fun e => h.1 (by rw [e])
  have h12 : ¬ (p.1 = q.1 ∨ p.2 = q.2) := fun e => h.2 ⟨hne.symm, e⟩
  rw [not_or] at h12
  have h1 := huniq (.inl (p.1, q.2)) ⟨mem_rook_cnbhd.mpr (Or.inr
      ⟨fun e => h12.2 ((Prod.ext_iff.mp e).2), Or.inl rfl⟩),
    mem_rook_cnbhd.mpr (Or.inr ⟨fun e => h12.1 ((Prod.ext_iff.mp e).1), Or.inr rfl⟩)⟩
  have h2 := huniq (.inl (q.1, p.2)) ⟨mem_rook_cnbhd.mpr (Or.inr
      ⟨fun e => h12.1 ((Prod.ext_iff.mp e).1), Or.inr rfl⟩),
    mem_rook_cnbhd.mpr (Or.inr ⟨fun e => h12.2 ((Prod.ext_iff.mp e).2), Or.inl rfl⟩)⟩
  have h3 := Sum.inl.inj (h1.trans h2.symm)
  exact h12.1 ((Prod.ext_iff.mp h3).1)

/-- [(A1) in block form](goal). -/
lemma rook_blockIndep (D : ℕ) : BlockIndep (rookLaw D) (rookPre D) (rookEY D) :=
  prodLaw_blockIndep _ _

/-- [**(A1)**: the three error vectors are mutually independent](goal). -/
lemma rook_errorsIndep (D : ℕ) : ErrorsIndep (rookLaw D) (fun i ω => ω.1.1 i)
    (fun i ω => ω.1.2.1 i) fun i ω => ω.2 i := by
  intro f g h
  simp only [E_rookLaw, FiniteDesign.E_const_mul, FiniteDesign.E_mul_const,
    FiniteDesign.E_const]

/-- [**(A3)** for `ε_C`: identically distributed, independent for pairs with no tie and exactly
one mutual contact, and jointly independent across sets with no tie and no mutual contact](goal). -/
lemma rook_covariates (D : ℕ) : IdentDistErr (rookLaw D) (fun i ω => ω.1.1 i) ∧
    UniqueContactIndep (rook D) (rookLaw D) (fun i ω => ω.1.1 i) ∧
    FarIndep (rook D) (rookLaw D) fun i ω => ω.1.1 i := by
  have hlaw : ∀ F : (RUnit D → Bool) → ℝ, (rookLaw D).E (fun ω => F fun i => ω.1.1 i)
      = (prodDesign fun _ : Option (RLeaf D) => coin).E fun w => F fun i => w (rookIdx i) := by
    intro F
    simp only [E_rookLaw, FiniteDesign.E_const]
    rfl
  refine ⟨(identDistErr_of_idx coin rookIdx).transfer hlaw, fun i j hij huniq => ?_,
    (farIndep_of_idx (rook D) (fun _ => coin) rookIdx rookIdx_near).transfer hlaw⟩
  refine PairIndep.transfer (e' := fun i (w : Option (RLeaf D) → Bool) => w (rookIdx i)) hlaw
    (pairIndep_of_idx_ne (fun _ => coin) rookIdx ?_)
  rcases i with p | l <;> rcases j with q | l'
  · exact absurd huniq (rook_not_unique p q hij)
  · simp [rookIdx]
  · simp [rookIdx]
  · intro h
    obtain rfl : l = l' := Option.some.inj h
    exact hij ((rook D).mem_cnbhd_self _)

/-- [**(A2)** for `ε_X`](goal), which is i.i.d. -/
lemma rook_treatments (D : ℕ) : IdentDistErr (rookLaw D) (fun i ω => ω.1.2.1 i) ∧
    UniqueContactIndep (rook D) (rookLaw D) (fun i ω => ω.1.2.1 i) ∧
    FarIndep (rook D) (rookLaw D) fun i ω => ω.1.2.1 i :=
  conditions_of_iid _ _ _ coin fun F => by simp only [E_rookLaw, FiniteDesign.E_const]; rfl

/-- [**(A2)** for `ε_Y`](goal), which is i.i.d. -/
lemma rook_outcomes (D : ℕ) : IdentDistErr (rookLaw D) (fun i ω => ω.2 i) ∧
    UniqueContactIndep (rook D) (rookLaw D) (fun i ω => ω.2 i) ∧
    FarIndep (rook D) (rookLaw D) fun i ω => ω.2 i :=
  conditions_of_iid _ _ _ twoCoins fun F => by simp only [E_rookLaw, FiniteDesign.E_const]; rfl

/-! ### The nuisance functions -/

/-- The [observed `V`](goal). -/
noncomputable abbrev rookV (D : ℕ) := fun i a => (rookSEM D).V (Z := Unit) a i

/-- The [observed `W`](goal). -/
noncomputable abbrev rookW (D : ℕ) := fun i a => (rookSEM D).W (Z := Unit) a i

/-- [Treat everyone](goal). -/
noncomputable abbrev rookVs (D : ℕ) : NetSEM.Intervention (RUnit D) Bool Bool Unit Bool :=
  (rookSEM D).staticIntervention fun _ => true

/-- The [observed outcomes](goal). -/
noncomputable abbrev rookY (D : ℕ) := Yobs (rookSEM D).F (rookV D) (rookW D)

lemma E_twoCoins_rY (w : Bool) : twoCoins.E (rY w) = rM w := by
  rw [show twoCoins = prodLaw coin coin from rfl, E_prodLaw]
  cases w <;> simp [FiniteDesign.E, coin, rY, rM] <;> norm_num

lemma muY_rook (D : ℕ) (i : RUnit D) (v w : Bool) :
    muY (rookEY D) (rookSEM D).F i v w = rM w := by
  rw [← E_twoCoins_rY w]
  exact FiniteDesign.E_prod_apply (fun _ => twoCoins) i (rY w)

/-- [The observed cells](goal): `P(Vᵢ = v, Wᵢ = w) = P(Wᵢ = w)/2`. -/
lemma hJoint_rook (D : ℕ) (i : RUnit D) (v w : Bool) :
    hJoint (rookLaw D) (liftA (rookV D)) (liftA (rookW D)) i v w
      = 1 / 2 * (rookLat D).Pr fun l => rW (rookC l) i = w := by
  unfold hJoint FiniteDesign.Pr
  rw [E_rookLaw, ← FiniteDesign.E_const_mul]
  refine FiniteDesign.E_congr _ fun l => ?_
  have h : ∀ x : RUnit D → Bool, (rookEY D).E (fun y => FiniteDesign.ind
        (fun ω => liftA (rookV D) i ω = v ∧ liftA (rookW D) i ω = w) ((rookC l, x, ()), y))
      = (if x i = v then 1 else 0)
        * FiniteDesign.ind (fun l => rW (rookC l) i = w) l := by
    intro x
    rw [FiniteDesign.E_congr _ (Y := fun _ => (if x i = v then 1 else 0)
      * FiniteDesign.ind (fun l => rW (rookC l) i = w) l), FiniteDesign.E_const]
    intro y
    have e1 : liftA (rookV D) i ((rookC l, x, ()), y) = x i := rfl
    have e2 : liftA (rookW D) i ((rookC l, x, ()), y) = rW (rookC l) i := rfl
    simp only [FiniteDesign.ind, e1, e2]
    by_cases h1 : x i = v <;> by_cases h2 : rW (rookC l) i = w <;> simp [h1, h2]
  rw [FiniteDesign.E_congr _ h, FiniteDesign.E_mul_const,
    FiniteDesign.E_prod_apply (fun _ => coin) i fun b => if b = v then 1 else 0]
  congr 1
  cases v <;> simp [FiniteDesign.E, coin]

/-- [The cells under treat-everyone](goal): `P(V*ᵢ = v, Wᵢ = w) = 1{v = 1} P(Wᵢ = w)`. -/
lemma hJoint_rook_star (D : ℕ) (i : RUnit D) (v w : Bool) :
    hJoint (rookLaw D) (liftA (rookVs D)) (liftA (rookW D)) i v w
      = (if v then 1 else 0) * (rookLat D).Pr fun l => rW (rookC l) i = w := by
  unfold hJoint FiniteDesign.Pr
  rw [E_rookLaw, ← FiniteDesign.E_const_mul]
  refine FiniteDesign.E_congr _ fun l => ?_
  rw [FiniteDesign.E_congr _ (Y := fun _ => (if v then 1 else 0)
    * FiniteDesign.ind (fun l => rW (rookC l) i = w) l), FiniteDesign.E_const]
  intro x
  rw [FiniteDesign.E_congr _ (Y := fun _ => (if v then 1 else 0)
    * FiniteDesign.ind (fun l => rW (rookC l) i = w) l), FiniteDesign.E_const]
  intro y
  have e1 : liftA (rookVs D) i ((rookC l, x, ()), y) = true := rfl
  have e2 : liftA (rookW D) i ((rookC l, x, ()), y) = rW (rookC l) i := rfl
  simp only [FiniteDesign.ind, e1, e2]
  cases v <;> by_cases h2 : rW (rookC l) i = w <;> simp [h2]

/-- [A leaf's `W` is a fair coin](goal). -/
lemma Pr_rW_leaf (D : ℕ) (t : RLeaf D) (w : Bool) :
    (rookLat D).Pr (fun l => rW (rookC l) (.inr t) = w) = 1 / 2 := by
  have h : ∀ l : Option (RLeaf D) → Bool, rW (rookC l) (.inr t) = l none := fun l => rW_leaf _ _
  unfold FiniteDesign.Pr FiniteDesign.ind
  simp only [h]
  rw [show rookLat D = prodDesign fun _ => coin from rfl,
    FiniteDesign.E_prod_apply (fun _ => coin) none fun b => if b = w then (1 : ℝ) else 0]
  cases w <;> simp [FiniteDesign.E, coin]

variable (D : ℕ) [NeZero D]

lemma hBar_rook_ne (v w : Bool) :
    hBar (rookLaw D) (liftA (rookV D)) (liftA (rookW D)) v w ≠ 0 := by
  refine hBar_ne_zero _ _ _ (.inr ((0, 0), 0)) v w ?_
  rw [hJoint_rook, Pr_rW_leaf]
  norm_num

/-- [The pooled regression is `m(v, w) = 1/4 + w/2`](goal). -/
lemma mPool_rook (v w : Bool) :
    mPool (rookLaw D) (rookY D) (liftA (rookV D)) (liftA (rookW D)) v w = rM w := by
  have hb := hBar_rook_ne D v w
  unfold mPool qBar
  simp_rw [qJoint_Yobs _ _ _ (rook_blockIndep D), muY_rook]
  rw [← Finset.sum_mul, ← mul_assoc]
  exact mul_div_cancel_left₀ _ hb

/-- [The clever covariate is `2·1{v = 1}`](goal). -/
lemma cleverPool_rook (v w : Bool) :
    cleverPool (rookLaw D) (liftA (rookV D)) (liftA (rookVs D)) (liftA (rookW D)) v w
      = if v then 2 else 0 := by
  have hb := hBar_rook_ne D v w
  unfold cleverPool
  rw [div_eq_iff hb]
  unfold hBar
  simp_rw [hJoint_rook, hJoint_rook_star, ← Finset.mul_sum]
  cases v <;> simp
  ring

omit [NeZero D] in
/-- [**(A7)** for treat-everyone](goal). -/
lemma rook_positivity : Positivity (rookLaw D) (liftA (rookV D)) (liftA (rookVs D))
    (liftA (rookW D)) := by
  intro i v w hw _
  rw [hJoint_rook]
  refine mul_ne_zero (by norm_num) fun h0 => hw ?_
  rw [← h0]
  unfold FiniteDesign.Pr
  simp only [E_rookLaw]
  refine FiniteDesign.E_congr _ fun l => ?_
  refine (FiniteDesign.E_congr _
    (Y := fun _ => FiniteDesign.ind (fun l => rW (rookC l) i = w) l) fun x => ?_).trans
    (FiniteDesign.E_const _ _)
  exact (FiniteDesign.E_congr _
    (Y := fun _ => FiniteDesign.ind (fun l => rW (rookC l) i = w) l) fun y => rfl).trans
    (FiniteDesign.E_const _ _)

/-! ### The estimator -/

omit [NeZero D] in
/-- The [estimand](goal) `ψₙ = E[Ȳ*]` for treat-everyone. -/
noncomputable def rookPsi : ℝ :=
  (rookLaw D).E fun ω => (1 / (Fintype.card (RUnit D) : ℝ)) *
    ∑ i, Ycf (rookSEM D).F (rookVs D) (rookW D) i ω

omit [NeZero D] in
/-- The [first-order estimator with the true nuisance functions](goal): the solution `ψ̂` of
`Dₙ(ψ) = 0` in eq. (5), `ψ̂ = (1/n) ∑ᵢ [m(V*ᵢ, Wᵢ) + (h̄*/h̄)(Vᵢ, Wᵢ){Yᵢ − m(Vᵢ, Wᵢ)}]`. -/
noncomputable def rookEst
    (ω : ((RUnit D → Bool) × (RUnit D → Bool) × Unit) × (RUnit D → Bool × Bool)) : ℝ :=
  eif (rookY D) (liftA (rookV D)) (liftA (rookVs D)) (liftA (rookW D))
    (mPool (rookLaw D) (rookY D) (liftA (rookV D)) (liftA (rookW D)))
    (cleverPool (rookLaw D) (liftA (rookV D)) (liftA (rookVs D)) (liftA (rookW D))) 0 ω

omit [NeZero D] in
/-- The [average of `m(1, Wᵢ)`](goal), the conditional mean of the estimator given `C`. -/
noncomputable def rookAvg (c : RUnit D → Bool) : ℝ :=
  (1 / (Fintype.card (RUnit D) : ℝ)) * ∑ i, rM (rW c i)

omit [NeZero D] in
/-- The [noise](goal) `(1/n) ∑ᵢ 2Xᵢ{Yᵢ − m(Wᵢ)}`. -/
noncomputable def rookNoise (c x : RUnit D → Bool) (y : RUnit D → Bool × Bool) : ℝ :=
  ∑ i, (1 / (Fintype.card (RUnit D) : ℝ) * if x i then 2 else 0)
    * (rY (rW c i) (y i) - rM (rW c i))

/-- [The estimator is the average of `m(1, Wᵢ)` plus noise](goal). -/
lemma rookEst_eq (c x : RUnit D → Bool) (y : RUnit D → Bool × Bool) :
    rookEst D ((c, x, ()), y) = rookAvg D c + rookNoise D c x y := by
  unfold rookEst eif rookAvg rookNoise
  simp only [mPool_rook, cleverPool_rook, sub_zero]
  rw [Finset.sum_add_distrib, mul_add]
  refine congrArg₂ (· + ·) rfl ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc]
  rfl

lemma abs_rM_sub_le (w w' : Bool) : |rM w - rM w'| ≤ 1 / 2 := by
  cases w <;> cases w' <;> norm_num [rM]

lemma card_RUnit_pos : (0 : ℝ) < Fintype.card (RUnit D) := by
  rw [card_RUnit]
  have : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  positivity

/-- **The average follows the shared covariate.** [`|(1/n) ∑ᵢ m(1, Wᵢ) − (1/4 + U/2)| ≤
1/(2(D + 1))`](goal), with `U` the covariate shared by the core. -/
lemma rookAvg_near (l : Option (RLeaf D) → Bool) :
    |rookAvg D (rookC l) - rM (l none)| ≤ 1 / (2 * (1 + D)) := by
  have hn := card_RUnit_pos D
  have hD : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  have h1 : rookAvg D (rookC l) - rM (l none)
      = (1 / (Fintype.card (RUnit D) : ℝ)) *
        ∑ p : RCore D, (rM (rW (rookC l) (.inl p)) - rM (l none)) := by
    have h2 : ∑ i : RUnit D, (rM (rW (rookC l) i) - rM (l none))
        = ∑ p : RCore D, (rM (rW (rookC l) (.inl p)) - rM (l none)) := by
      rw [Fintype.sum_sum_type]
      simp [rW_leaf, rookC, rookIdx]
    rw [← h2, Finset.sum_sub_distrib, Finset.sum_const, card_univ, nsmul_eq_mul]
    unfold rookAvg
    field_simp
  rw [h1, abs_mul, abs_of_pos (by positivity)]
  have h3 : |∑ p : RCore D, (rM (rW (rookC l) (.inl p)) - rM (l none))| ≤
      (D : ℝ) ^ 2 * (1 / 2) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun p _ => abs_rM_sub_le _ _).trans ?_)
    simp [sq]
  refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans (le_of_eq ?_)
  rw [card_RUnit]
  field_simp

omit [NeZero D] in
/-- [`ψₙ` is the mean of the average](goal). -/
lemma rookPsi_eq : rookPsi D = (rookLat D).E fun l => rookAvg D (rookC l) := by
  unfold rookPsi
  rw [E_rookLaw]
  refine FiniteDesign.E_congr _ fun l => ?_
  have h : ∀ x : RUnit D → Bool, (rookEY D).E (fun y => (1 / (Fintype.card (RUnit D) : ℝ)) *
      ∑ i, Ycf (rookSEM D).F (rookVs D) (rookW D) i ((rookC l, x, ()), y))
      = rookAvg D (rookC l) := by
    intro x
    rw [FiniteDesign.E_const_mul, FiniteDesign.E_sum]
    unfold rookAvg
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    exact muY_rook D i true (rW (rookC l) i)
  rw [FiniteDesign.E_congr _ h, FiniteDesign.E_const]

/-- [`|ψₙ − 1/2| ≤ 1/(2(D + 1))`](goal). -/
lemma rookPsi_near : |rookPsi D - 1 / 2| ≤ 1 / (2 * (1 + D)) := by
  have h : (rookLat D).E (fun l => rM (l none)) = 1 / 2 := by
    rw [show rookLat D = prodDesign fun _ => coin from rfl,
      FiniteDesign.E_prod_apply (fun _ => coin) none rM]
    simp [FiniteDesign.E, coin, rM]
    norm_num
  rw [rookPsi_eq, ← h, ← FiniteDesign.E_sub]
  exact FiniteDesign.abs_E_le _ (rookAvg_near D)

lemma Var_rY (w : Bool) : twoCoins.Var (fun e => rY w e - rM w) = 3 / 16 := by
  rw [FiniteDesign.Var_eq, show twoCoins = prodLaw coin coin from rfl, E_prodLaw, E_prodLaw]
  cases w <;> simp [FiniteDesign.E, coin, rY, rM] <;> norm_num

/-- [The noise is small](goal): given `C` and `X`, `P(|noise| ≥ 1/16) ≤ 192/n`. -/
lemma rookNoise_small (c x : RUnit D → Bool) :
    (rookEY D).Pr (fun y => 1 / 16 ≤ |rookNoise D c x y|)
      ≤ 192 / (Fintype.card (RUnit D) : ℝ) := by
  have hn := card_RUnit_pos D
  have hE : (rookEY D).E (rookNoise D c x) = 0 := by
    unfold rookNoise
    rw [FiniteDesign.E_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [FiniteDesign.E_const_mul, show rookEY D = prodDesign fun _ => twoCoins from rfl,
      FiniteDesign.E_prod_apply (fun _ => twoCoins) i fun e => rY (rW c i) e - rM (rW c i),
      FiniteDesign.E_sub, FiniteDesign.E_const, E_twoCoins_rY, sub_self, mul_zero]
  have hV : (rookEY D).Var (rookNoise D c x) ≤ 3 / 4 / (Fintype.card (RUnit D) : ℝ) := by
    have h := FiniteDesign.Var_prod_linear_comb (fun _ : RUnit D => twoCoins)
      (fun i => 1 / (Fintype.card (RUnit D) : ℝ) * if x i then 2 else 0)
      fun i e => rY (rW c i) e - rM (rW c i)
    refine (le_of_eq h).trans ?_
    calc _ ≤ ∑ _i : RUnit D, (1 / (Fintype.card (RUnit D) : ℝ)) ^ 2 * 4 * (3 / 16) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Var_rY, mul_pow]
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
            (by norm_num)
          split_ifs <;> norm_num
      _ = _ := by
          rw [Finset.sum_const, card_univ, nsmul_eq_mul]
          field_simp
          norm_num
  have hc := (rookEY D).chebyshev (rookNoise D c x) (ε := 1 / 16) (by norm_num)
  rw [hE] at hc
  simp only [sub_zero] at hc
  refine hc.trans ?_
  rw [div_le_iff₀ (by norm_num)]
  refine hV.trans (le_of_eq ?_)
  field_simp
  norm_num

/-- **The estimator stays away from the estimand.** For [`D ≥ 15`](hyp:hD),
[`P(|ψ̂ − ψₙ| < 1/8) ≤ 192/n`](goal). -/
theorem rook_far (hD : 15 ≤ D) :
    (rookLaw D).Pr (fun ω => |rookEst D ω - rookPsi D| < 1 / 8)
      ≤ 192 / (Fintype.card (RUnit D) : ℝ) := by
  have hδ : 1 / (2 * (1 + (D : ℝ))) ≤ 1 / 32 := by
    have : (15 : ℝ) ≤ D := by exact_mod_cast hD
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hpsi := abs_le.mp ((rookPsi_near D).trans hδ)
  unfold FiniteDesign.Pr
  rw [E_rookLaw]
  refine (FiniteDesign.E_mono _ fun l => ?_).trans (le_of_eq (FiniteDesign.E_const _ _))
  refine (FiniteDesign.E_mono _ fun x => ?_).trans (le_of_eq (FiniteDesign.E_const _ _))
  refine le_trans ?_ (rookNoise_small D (rookC l) x)
  refine FiniteDesign.E_mono _ fun y => ?_
  unfold FiniteDesign.ind
  have hA := abs_le.mp ((rookAvg_near D l).trans hδ)
  beta_reduce
  rw [rookEst_eq]
  by_cases hN : 1 / 16 ≤ |rookNoise D (rookC l) x y|
  · rw [ite_eq_left hN]; split_ifs <;> norm_num
  · rw [ite_eq_right hN, ite_eq_right]
    rw [not_le, abs_lt] at hN
    rw [abs_lt]
    rintro ⟨h1, h2⟩
    cases hu : l none <;> simp only [hu, rM] at hA <;> norm_num at hA <;> linarith [hA.1, hA.2,
      hpsi.1, hpsi.2, hN.1, hN.2]

/-! ### No normal limit -/

omit [NeZero D] in
/-- [The assumptions of Theorem 1 that the example satisfies](goal), on the network `rook D` with
the intervention treat-everyone: (A1), (A2a) for both errors, (A3a), (A2b) and (A3b) both as
printed and in the joint form, and (A7). (A6) holds because `rookSEM` is a `NetSEM`. -/
def RookConditions : Prop :=
  ErrorsIndep (rookLaw D) (fun i ω => ω.1.1 i) (fun i ω => ω.1.2.1 i) (fun i ω => ω.2 i) ∧
    (IdentDistErr (rookLaw D) (fun i ω => ω.1.1 i) ∧
      UniqueContactIndep (rook D) (rookLaw D) (fun i ω => ω.1.1 i) ∧
      FarIndep (rook D) (rookLaw D) fun i ω => ω.1.1 i) ∧
    (IdentDistErr (rookLaw D) (fun i ω => ω.1.2.1 i) ∧
      UniqueContactIndep (rook D) (rookLaw D) (fun i ω => ω.1.2.1 i) ∧
      FarIndep (rook D) (rookLaw D) fun i ω => ω.1.2.1 i) ∧
    (IdentDistErr (rookLaw D) (fun i ω => ω.2 i) ∧
      UniqueContactIndep (rook D) (rookLaw D) (fun i ω => ω.2 i) ∧
      FarIndep (rook D) (rookLaw D) fun i ω => ω.2 i) ∧
    Positivity (rookLaw D) (liftA (rookV D)) (liftA (rookVs D)) (liftA (rookW D))

omit [NeZero D] in
/-- [Every assumption in `RookConditions` holds](goal). -/
theorem rook_conditions : RookConditions D :=
  ⟨rook_errorsIndep D, rook_covariates D, rook_treatments D, rook_outcomes D, rook_positivity D⟩

lemma rookK_sq_div_le :
    ((rookK D : ℝ) ^ 2) / (Fintype.card (RUnit D) : ℝ) ≤ 9 / (1 + D) := by
  have hD : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  have hK : (rookK D : ℝ) ≤ 3 * D := by exact_mod_cast rookK_le D
  have hK0 : (0 : ℝ) ≤ rookK D := Nat.cast_nonneg _
  rw [card_RUnit, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hK0 hK 2)
    (by positivity : (0 : ℝ) ≤ 1 + D)]

lemma le_card_div_rookK_sq :
    (1 + (D : ℝ)) / 9 ≤ (Fintype.card (RUnit D) : ℝ) / (rookK D : ℝ) ^ 2 := by
  have hD : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  have hK : (rookK D : ℝ) ≤ 3 * D := by exact_mod_cast rookK_le D
  have hK0 : (0 : ℝ) < rookK D := by exact_mod_cast rookK_pos D
  rw [card_RUnit, div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hK0.le hK 2)
    (by positivity : (0 : ℝ) ≤ 1 + D)]

/-- [`K²/n → 0` along the sequence](goal). -/
theorem tendsto_rookK_sq_div :
    Tendsto (fun d : ℕ => ((rookK (d + 1) : ℝ) ^ 2) / (Fintype.card (RUnit (d + 1)) : ℝ)) atTop
      (𝓝 0) := by
  refine squeeze_zero (fun d => by positivity) (fun d => rookK_sq_div_le (d + 1)) ?_
  refine tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ ?_)
  exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)

/-- [`n → ∞` along the sequence](goal). -/
lemma tendsto_card_RUnit :
    Tendsto (fun d : ℕ => (Fintype.card (RUnit (d + 1)) : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono (fun d => ?_)
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  rw [card_RUnit]
  have hd : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 d
  change ((d + 1 : ℕ) : ℝ) ≤ _
  nlinarith [mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hd)]

/-- **The estimator is inconsistent.** [`P(|ψ̂ − ψₙ| < 1/8) → 0`](goal). -/
theorem tendsto_rook_near :
    Tendsto (fun d : ℕ => (rookLaw (d + 1)).Pr
      fun ω => |rookEst (d + 1) ω - rookPsi (d + 1)| < 1 / 8) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun d => FiniteDesign.Pr_nonneg _ _) ?_
    ((tendsto_const_nhds (x := (192 : ℝ))).div_atTop tendsto_card_RUnit)
  filter_upwards [eventually_ge_atTop 14] with d hd
  exact rook_far (d + 1) (by omega)

/-- **Theorem 1 is false under (A2) and (A3): no normal limit at any scaling.** For [any scaling
`Cₙ` with `n/K² ≤ Cₙ`](hyp:hC) and [any probability law `μ` on the line](hyp:μ), [the distribution
functions of `√Cₙ (ψ̂ − ψₙ)` do not converge to that of `μ`, even off zero](goal). A normal law
`N(0, σ²)` with `σ² ≥ 0` is one such `μ`. -/
theorem rook_no_limit (C : ℕ → ℝ)
    (hC : ∀ d, (Fintype.card (RUnit (d + 1)) : ℝ) / (rookK (d + 1) : ℝ) ^ 2 ≤ C d)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ¬ ∀ s : ℝ, s ≠ 0 → Tendsto (fun d : ℕ => (rookLaw (d + 1)).Pr
      fun ω => √(C d) * (rookEst (d + 1) ω - rookPsi (d + 1)) ≤ s) atTop (𝓝 (cdf μ s)) := by
  intro h
  have hCtop : Tendsto (fun d => √(C d)) atTop atTop := by
    refine Real.tendsto_sqrt_atTop.comp (tendsto_atTop_mono (fun d =>
      (le_card_div_rookK_sq (d + 1)).trans (hC d)) ?_)
    refine Tendsto.atTop_div_const (by norm_num) (tendsto_atTop_add_const_left _ _ ?_)
    exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have key : ∀ s : ℝ, 0 < s → cdf μ s - cdf μ (-s) ≤ 0 := by
    intro s hs
    refine le_of_tendsto_of_tendsto ((h s hs.ne').sub (h (-s) (neg_ne_zero.mpr hs.ne')))
      tendsto_rook_near ?_
    filter_upwards [hCtop.eventually_gt_atTop (8 * s)] with d hd
    rw [sub_le_iff_le_add, FiniteDesign.Pr_split _ _
      fun ω => |rookEst (d + 1) ω - rookPsi (d + 1)| < 1 / 8]
    refine add_le_add (FiniteDesign.Pr_mono _ _ _ fun ω hω => hω.2)
      (FiniteDesign.Pr_mono _ _ _ fun ω hω => ?_)
    obtain ⟨h1, h2⟩ := hω
    have hpos : 0 < √(C d) := by linarith
    rw [not_lt, le_abs] at h2
    rcases h2 with h2 | h2
    · nlinarith [mul_le_mul_of_nonneg_left h2 hpos.le]
    · nlinarith [mul_le_mul_of_nonneg_left h2 hpos.le]
  have h1 : Tendsto (fun s : ℝ => cdf μ s - cdf μ (-s)) atTop (𝓝 (1 - 0)) :=
    (tendsto_cdf_atTop μ).sub ((tendsto_cdf_atBot μ).comp tendsto_neg_atTop_atBot)
  have h2 := le_of_tendsto h1 ((eventually_gt_atTop 0).mono key)
  norm_num at h2

/-- **Theorem 1 is false as stated.** On [the networks `rook (d + 1)`](goal), (A1), (A2), (A3),
(A6) and (A7) hold for every `d`, `K²/n → 0`, and the first-order estimator with the true nuisance
functions has no normal limit under any scaling `Cₙ ≥ n/K²`: `√Cₙ(ψ̂ − ψₙ)` does not converge
to `N(0, σ²)` for any finite `σ²`. -/
theorem rook_counterexample :
    (∀ d : ℕ, RookConditions (d + 1)) ∧
      Tendsto (fun d : ℕ => ((rookK (d + 1) : ℝ) ^ 2) / (Fintype.card (RUnit (d + 1)) : ℝ)) atTop
        (𝓝 0) ∧
      Tendsto (fun d : ℕ => (rookLaw (d + 1)).Pr
        fun ω => |rookEst (d + 1) ω - rookPsi (d + 1)| < 1 / 8) atTop (𝓝 0) ∧
      ∀ C : ℕ → ℝ, (∀ d, (Fintype.card (RUnit (d + 1)) : ℝ) / (rookK (d + 1) : ℝ) ^ 2 ≤ C d) →
        ∀ v : NNReal, ¬ ∀ s : ℝ, s ≠ 0 → Tendsto (fun d : ℕ => (rookLaw (d + 1)).Pr
          fun ω => √(C d) * (rookEst (d + 1) ω - rookPsi (d + 1)) ≤ s) atTop
          (𝓝 (cdf (gaussianReal 0 v) s)) :=
  ⟨fun d => rook_conditions (d + 1), tendsto_rookK_sq_div, tendsto_rook_near,
    fun C hC v => rook_no_limit C hC (gaussianReal 0 v)⟩

/-- **A witness for eq. (2) with a common `m`.** [`ogburn_identification_static_pooled` applies to
the example](goal), whose covariates are dependent across units. -/
theorem rook_identification : rookPsi D = (1 / (Fintype.card (RUnit D) : ℝ)) *
    ∑ i, (rookLaw D).E fun ω => mPool (rookLaw D) (rookY D) (liftA (rookV D)) (liftA (rookW D))
      ((rookSEM D).sX i fun _ => true) ((rookSEM D).W ω.1 i) :=
  (rookSEM D).ogburn_identification_static_pooled (rookLaw D) (rookPre D) (rookEY D)
    (rook_blockIndep D) (fun _ => true) (fun i j v w => by rw [muY_rook, muY_rook])
    fun _ w _ => hBar_rook_ne D _ w

end Ogburn
end ExperimentLib
