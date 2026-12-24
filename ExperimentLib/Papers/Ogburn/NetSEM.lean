/-
Ogburn et al., eq. (1), (A6), (A7) and §4: the network structural equation model.

`NetworkModel` is eq. (1) on a network; `NetSEM` is the summary form (A6), `C = f_C(ε_C)`,
`X = f_X(W, ε_X)`, `Y = f_Y(V, W, ε_Y)`, with summaries `Wᵢ` and `Vᵢ` that read only units with
`A_ij = 1`. The equations may depend on the degree `Kᵢ` (`closedDeg`, which counts the unit), as the
text after eq. (1) says. An `Intervention` replaces the treatment summary: static, dynamic,
stochastic (through its own randomization `ζ`), eq. (6) (`summaryIntervention`, with user-specified
`s*_C,X` and `s*_X`), and interventions on ties (§4.3).

`Positivity` is (A7). `ogburn_identification` is the g-formula for any intervention under (A1) and
positivity; `ogburn_identification_static` and `ogburn_identification_static_pooled` are eq. (2)
with unit-specific and common regressions. `homogeneous_of_identical` gives the common regression
when the outcome errors are identically distributed (A2a) and `f_Y` does not depend on `Kᵢ`.
-/
module

public import ExperimentLib.Papers.Ogburn.Errors

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib
namespace Ogburn

/-! ### Positivity -/

section Positivity

variable {Ω : Type*} [Fintype Ω] (P : FiniteDesign Ω)
variable {ι 𝒱 𝒲 : Type*} [DecidableEq 𝒱] [DecidableEq 𝒲]

/-- **(A7).** [For every unit `i`, every `w` in the support of `Wᵢ` and every `v` in the range of
`V*ᵢ`, `P(Vᵢ = v | Wᵢ = w) > 0`](goal), stated as `P(Vᵢ = v, Wᵢ = w) ≠ 0`. -/
def Positivity (V Vs : ι → Ω → 𝒱) (W : ι → Ω → 𝒲) : Prop :=
  ∀ i v w, P.Pr (fun ω => W i ω = w) ≠ 0 → P.Pr (fun ω => Vs i ω = v) ≠ 0 →
    hJoint P V W i v w ≠ 0

/-- [(A7)](hyp:h) gives [the support-inclusion form that the identification theorems use](goal),
which is weaker. -/
theorem Positivity.support {V Vs : ι → Ω → 𝒱} {W : ι → Ω → 𝒲} (h : Positivity P V Vs W) :
    ∀ i v w, hJoint P Vs W i v w ≠ 0 → hJoint P V W i v w ≠ 0 := by
  intro i v w hs
  have hle : ∀ (A : Ω → Prop) [DecidablePred A], (∀ ω, Vs i ω = v ∧ W i ω = w → A ω) →
      P.Pr A ≠ 0 := by
    intro A _ hA h0
    exact hs (le_antisymm ((P.Pr_mono _ A hA).trans h0.le) (P.Pr_nonneg _))
  exact h i v w (hle _ fun ω hω => hω.2) (hle _ fun ω hω => hω.1)

end Positivity

/-! ### The network structural model and its interventions -/

section NetSEM

/-- The paper's degree `Kᵢ = ∑ⱼ A_ij`, with `A_ii = 1`: [the number of units in the closed
neighbourhood](goal), so a unit counts itself. -/
def closedDeg {ι : Type*} [DecidableEq ι] (G : Graph ι) (i : ι) : ℕ := (G.cnbhd i).card

/-- **The structural model of eq. (1)** on [a network](hyp:G): [covariates `Cᵢ = f_C(ε_C,i)`,
treatments `Xᵢ = f_X({Cⱼ : A_ij = 1}, ε_X,i)` and outcomes
`Yᵢ = f_Y({Xⱼ : A_ij = 1}, {Cⱼ : A_ij = 1}, ε_Y,i)`](goal). The locality fields say that unit `i`
reads only the values of units with `A_ij = 1` (itself and its alters). `f_C` depends on the unit
through `Kᵢ`, as the paper allows; `f_X` and `f_Y` carry the unit, because which alter sent which
value is part of their argument. -/
structure NetworkModel {ι : Type*} [DecidableEq ι] (G : Graph ι) (EC EX EY 𝒞 𝒳 : Type*) where
  /-- Covariate equation, which may depend on the degree. -/
  fC : ℕ → EC → 𝒞
  /-- Treatment equation. -/
  fX : ι → (ι → 𝒞) → EX → 𝒳
  /-- The treatment of `i` depends only on covariates of units with `A_ij = 1`. -/
  fX_local : ∀ i c c' e, (∀ j ∈ G.cnbhd i, c j = c' j) → fX i c e = fX i c' e
  /-- Outcome equation. -/
  fY : ι → (ι → 𝒳) → (ι → 𝒞) → EY → ℝ
  /-- The outcome of `i` depends only on treatments and covariates of units with `A_ij = 1`. -/
  fY_local : ∀ i x x' c c' e, (∀ j ∈ G.cnbhd i, x j = x' j) → (∀ j ∈ G.cnbhd i, c j = c' j) →
    fY i x c e = fY i x' c' e

/-- **The structural model in summary form (A6)** on [a network](hyp:G): [covariates
`Cᵢ = f_C(ε_C,i)`, summaries `Wᵢ = s_C,i({Cⱼ : A_ij = 1})`, treatments `Xᵢ = f_X(Wᵢ, ε_X,i)`,
summaries `Vᵢ = s_X,i({Xⱼ : A_ij = 1})` and outcomes `Yᵢ = f_Y(Vᵢ, Wᵢ, ε_Y,i)`](goal). The summaries
of every unit take values in the same two types, and the locality fields say they read only units
with `A_ij = 1`. The equations are common to all units except that they "may depend on `Kᵢ`"
(text after eq. 1): their first argument is the degree `Kᵢ`. -/
structure NetSEM {ι : Type*} [DecidableEq ι] (G : Graph ι) (EC EX EY 𝒞 𝒳 𝒱 𝒲 : Type*) where
  /-- Covariate equation. -/
  fC : ℕ → EC → 𝒞
  /-- Covariate summary `s_C`. -/
  sC : ι → (ι → 𝒞) → 𝒲
  /-- `s_C,i` reads only units with `A_ij = 1`. -/
  sC_local : ∀ i c c', (∀ j ∈ G.cnbhd i, c j = c' j) → sC i c = sC i c'
  /-- Treatment equation. -/
  fX : ℕ → 𝒲 → EX → 𝒳
  /-- Treatment summary `s_X`. -/
  sX : ι → (ι → 𝒳) → 𝒱
  /-- `s_X,i` reads only units with `A_ij = 1`. -/
  sX_local : ∀ i x x', (∀ j ∈ G.cnbhd i, x j = x' j) → sX i x = sX i x'
  /-- Outcome equation. -/
  fY : ℕ → 𝒱 → 𝒲 → EY → ℝ

namespace NetSEM

variable {ι EC EX EY Z 𝒞 𝒳 𝒱 𝒲 : Type*} [DecidableEq ι] {G : Graph ι}
variable (S : NetSEM G EC EX EY 𝒞 𝒳 𝒱 𝒲)

/-- [A model in summary form is a model of eq. (1)](goal). -/
def toNetworkModel : NetworkModel G EC EX EY 𝒞 𝒳 where
  fC := S.fC
  fX i c e := S.fX (closedDeg G i) (S.sC i c) e
  fX_local i c c' e h := by rw [S.sC_local i c c' h]
  fY i x c e := S.fY (closedDeg G i) (S.sX i x) (S.sC i c) e
  fY_local i x x' c c' e hx hc := by rw [S.sX_local i x x' hx, S.sC_local i c c' hc]

/-- The [covariate vector](goal) `C` at [covariate errors](hyp:eC). -/
def cov (eC : ι → EC) : ι → 𝒞 := fun j =>
  S.fC (closedDeg G j) (eC j)

/-- The [covariate summaries](goal) `Wᵢ = s_C,i(C)` at [pre-outcome randomness](hyp:a)
`a = (ε_C, ε_X, ζ)`. -/
def W (a : (ι → EC) × (ι → EX) × Z) (i : ι) : 𝒲 := S.sC i (S.cov a.1)

/-- The [treatment vector](goal) `Xⱼ = f_X,j(Wⱼ, ε_X,j)`. -/
def X (a : (ι → EC) × (ι → EX) × Z) : ι → 𝒳 := fun j =>
  S.fX (closedDeg G j) (S.W a j) (a.2.1 j)

/-- The [treatment summaries](goal) `Vᵢ = s_X,i(X)`. -/
def V (a : (ι → EC) × (ι → EX) × Z) (i : ι) : 𝒱 := S.sX i (S.X a)

/-- The [outcome model read on the outcome-error vector](goal):
`Fᵢ(v, w, ε_Y) = f_Y(v, w, ε_Y,i)`, with `f_Y` at the degree `Kᵢ`. -/
def F (i : ι) (v : 𝒱) (w : 𝒲) (eY : ι → EY) : ℝ :=
  S.fY (closedDeg G i) v w (eY i)

/-- An [intervention](goal): the counterfactual summary `V*ᵢ` as a known function of the
pre-outcome randomness `a = (ε_C, ε_X, ζ)`, where `ζ` is the intervention's own randomization. -/
abbrev Intervention (ι EC EX Z 𝒱 : Type*) := ι → (ι → EC) × (ι → EX) × Z → 𝒱

/-- A [static intervention](goal) `X = x*`: `V*ᵢ = s_X,i(x*)`. -/
def staticIntervention (xs : ι → 𝒳) : Intervention ι EC EX Z 𝒱 := fun i _ => S.sX i xs

/-- A [dynamic intervention](goal) `X = d(C)`. -/
def dynamicIntervention (d : (ι → 𝒞) → ι → 𝒳) : Intervention ι EC EX Z 𝒱 :=
  fun i a => S.sX i (d (S.cov a.1))

/-- A [stochastic intervention](goal) `X* = r(C, ζ)`, drawn from a user-specified kernel through
the intervention's randomization `ζ` (§4.1). -/
def stochasticIntervention (r : (ι → 𝒞) → Z → ι → 𝒳) : Intervention ι EC EX Z 𝒱 :=
  fun i a => S.sX i (r (S.cov a.1) a.2.2)

/-- The [counterfactual treatments of eq. (6)](goal): `X*ⱼ = f_X(W*_X,j, ε_X,j)` with [the
user-specified covariate summary `W*_X,j = s*_C,X,j(C)`](hyp:sCXs), and the model's own treatment
equation and errors. -/
def Xstar (sCXs : ι → (ι → 𝒞) → 𝒲) (a : (ι → EC) × (ι → EX) × Z) : ι → 𝒳 :=
  fun j => S.fX (closedDeg G j) (sCXs j (S.cov a.1)) (a.2.1 j)

/-- **The intervention of eq. (6).** [Replace `s_C` in the treatment equation by a user-specified
`s*_C,X` and `s_X` by a user-specified `s*_X`](hyp:sCXs,sXs): [`V*ᵢ = s*_X,i(X*)` with
`X*ⱼ = f_X(s*_C,X,j(C), ε_X,j)`](goal). The outcome is `Y*ᵢ = f_Y(V*ᵢ, Wᵢ, ε_Y,i)` (`Ycf`). -/
def summaryIntervention (sCXs : ι → (ι → 𝒞) → 𝒲) (sXs : ι → (ι → 𝒳) → 𝒱) :
    Intervention ι EC EX Z 𝒱 :=
  fun i a => sXs i (S.Xstar sCXs a)

/-- The [summary of the values of `i`'s alters in an adjacency matrix `A`](goal), for [a
summary of the masked vector](hyp:g): `s^A_i(x) = gᵢ((xⱼ if A i j)ⱼ)`. -/
def localSummary {ι α σ : Type*} (g : ι → (ι → Option α) → σ) (A : ι → ι → Bool) (i : ι)
    (x : ι → α) : σ :=
  g i (fun j => if A i j then some (x j) else none)

/-- **An intervention on ties (§4.3).** [Replace the adjacency matrix in `s_X` by
`A*`](goal), keeping the natural treatments: `V*ᵢ = s^{A*}_X,i(X)`. -/
def tieIntervention (g : ι → (ι → Option 𝒳) → 𝒱) (As : ι → ι → Bool) :
    Intervention ι EC EX Z 𝒱 :=
  fun i a => localSummary g As i (S.X a)

/-- **An intervention on the ties in `s_C,X` (§4.3).** [Treatments respond to the covariates of
the units tied to `j` in `A*`](goal): eq. (6) with `s*_C,X = s^{A*}_C,X` and the model's `s_X`. -/
def covTieIntervention (g : ι → (ι → Option 𝒞) → 𝒲) (As : ι → ι → Bool) :
    Intervention ι EC EX Z 𝒱 :=
  S.summaryIntervention (localSummary g As) S.sX

/-- **An intervention on network features (§4.3).** [Draw `A*` from a class of adjacency
matrices through `ζ`](goal) and use it in `s_X`. -/
def randomTieIntervention (g : ι → (ι → Option 𝒳) → 𝒱) (As : Z → ι → ι → Bool) :
    Intervention ι EC EX Z 𝒱 :=
  fun i a => localSummary g (As a.2.2) i (S.X a)

variable [Fintype ι] [Fintype EC] [Fintype EX] [Fintype EY] [Fintype Z]
variable [Fintype 𝒱] [Fintype 𝒲] [DecidableEq 𝒱] [DecidableEq 𝒲]

/-- **Identification (eq. 3, §4.1, §4.3).** For [the network SEM](hyp:S) with [a joint law of
the pre-outcome randomness `(ε_C, ε_X, ζ)` and the outcome errors `ε_Y`](hyp:P) satisfying
[(A1)](hyp:h), [any intervention `φ`](hyp:φ), and [positivity:
`P(V*ᵢ = v, Wᵢ = w) ≠ 0 → P(Vᵢ = v, Wᵢ = w) ≠ 0`](hyp:hpos), [the expected average
counterfactual outcome is `(1/n) ∑ᵢ ∑_{v,w} h*ᵢ(v, w) mᵢ(v, w)`](goal). `mᵢ` is a functional of
the law of the observed data. `h*ᵢ` is the law of `(V*ᵢ, Wᵢ)`; that it too is known from the
observed data (through `g`, `p_C` and the intervention) is not part of the statement. -/
theorem ogburn_identification (P : FiniteDesign (((ι → EC) × (ι → EX) × Z) × (ι → EY)))
    (PA : FiniteDesign ((ι → EC) × (ι → EX) × Z)) (PY : FiniteDesign (ι → EY))
    (h : BlockIndep P PA PY) (φ : Intervention ι EC EX Z 𝒱)
    (hpos : ∀ i v w, hJoint P (liftA φ) (liftA (fun i a => S.W a i))
        i v w ≠ 0 → hJoint P (liftA (fun i a => S.V a i)) (liftA (fun i a => S.W a i)) i v w ≠ 0) :
    P.E (fun ω => (1 / (Fintype.card ι : ℝ)) *
        ∑ i, Ycf S.F φ (fun i a => S.W a i) i ω)
      = (1 / (Fintype.card ι : ℝ)) * ∑ i, ∑ v, ∑ w,
          hJoint P (liftA φ) (liftA (fun i a => S.W a i)) i v w
          * mReg P (Yobs S.F (fun i a => S.V a i) (fun i a => S.W a i))
              (liftA (fun i a => S.V a i)) (liftA (fun i a => S.W a i)) i v w :=
  gFormula P PA PY h S.F _ _ _ hpos

omit [Fintype 𝒱] [Fintype 𝒲] in
/-- Under a static intervention, [a non-null cell `(v, w)` of `(V*ᵢ, Wᵢ)`](hyp:hs) has
[`v = s_X,i(x*)` and `P(Wᵢ = w) ≠ 0`](goal). -/
lemma static_support (P : FiniteDesign (((ι → EC) × (ι → EX) × Z) × (ι → EY))) (xs : ι → 𝒳)
    {i : ι} {v : 𝒱} {w : 𝒲}
    (hs : hJoint P (liftA (S.staticIntervention (Z := Z) xs))
      (liftA (fun i a => S.W a i)) i v w ≠ 0) :
    v = S.sX i xs ∧ P.Pr (fun ω => S.W ω.1 i = w) ≠ 0 := by
  constructor
  · by_contra hne
    apply hs
    have hfalse : ∀ ω : ((ι → EC) × (ι → EX) × Z) × (ι → EY),
        ¬ (liftA (S.staticIntervention (Z := Z) xs) i ω = v ∧
          liftA (fun i a => S.W a i) i ω = w) := fun ω hω => hne hω.1.symm
    simp [hJoint, FiniteDesign.Pr, FiniteDesign.E, FiniteDesign.ind, hfalse]
  · refine fun hw => hs ?_
    unfold hJoint
    refine le_antisymm ?_ (P.Pr_nonneg _)
    refine (P.Pr_mono
      (fun ω => liftA (S.staticIntervention (Z := Z) xs) i ω
          = v ∧ liftA (fun i a => S.W a i) i ω = w)
      (fun ω => S.W ω.1 i = w) fun ω hω => hω.2).trans (le_of_eq hw)

/-- **Identification of a static intervention (eq. 2), per unit.** Under [(A1)](hyp:h) and
[positivity of `s_X,i(x*)` in every `Wᵢ`-stratum](hyp:hpos), [`E[Ȳ*] = (1/n) ∑ᵢ E[mᵢ(s_X,i(x*),
Wᵢ)]`](goal), i.e. `(1/n) ∑ᵢ ∑_c mᵢ{s_X,i(x*), s_C,i(c)} p_C(c)`, with `mᵢ` unit `i`'s own
regression. -/
theorem ogburn_identification_static
    (P : FiniteDesign (((ι → EC) × (ι → EX) × Z) × (ι → EY)))
    (PA : FiniteDesign ((ι → EC) × (ι → EX) × Z)) (PY : FiniteDesign (ι → EY))
    (h : BlockIndep P PA PY) (xs : ι → 𝒳)
    (hpos : ∀ i w, P.Pr (fun ω => S.W ω.1 i = w) ≠ 0 →
      hJoint P (liftA (fun i a => S.V a i)) (liftA (fun i a => S.W a i)) i (S.sX i xs) w ≠ 0) :
    P.E (fun ω => (1 / (Fintype.card ι : ℝ)) *
        ∑ i, Ycf S.F (S.staticIntervention (Z := Z) xs)
          (fun i a => S.W a i) i ω)
      = (1 / (Fintype.card ι : ℝ)) * ∑ i, P.E (fun ω =>
          mReg P (Yobs S.F (fun i a => S.V a i) (fun i a => S.W a i))
            (liftA (fun i a => S.V a i)) (liftA (fun i a => S.W a i)) i (S.sX i xs)
            (S.W ω.1 i)) := by
  rw [ogburn_identification S P PA PY h]
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    exact sum_hJoint_mul P _ _ i _
  · intro i v w hs
    obtain ⟨rfl, hw⟩ := S.static_support P xs hs
    exact hpos i w hw

/-- **Eq. (2) with the printed common `m`.** Under [(A1)](hyp:h), [outcome means that agree
across units](hyp:hhom) and [positivity in the pooled sample](hyp:hpos),
[`E[Ȳ*] = (1/n) ∑ᵢ ∑_c m{s_X,i(x*), s_C,i(c)} p_C(c)`](goal), with one pooled regression `m`.
`homogeneous_of_identical` gives the second hypothesis from (A2a) when `f_Y` does not depend on
`Kᵢ`; `degree_pooled_counterexample` shows it can't be dropped. -/
theorem ogburn_identification_static_pooled
    (P : FiniteDesign (((ι → EC) × (ι → EX) × Z) × (ι → EY)))
    (PA : FiniteDesign ((ι → EC) × (ι → EX) × Z)) (PY : FiniteDesign (ι → EY))
    (h : BlockIndep P PA PY) (xs : ι → 𝒳)
    (hhom : ∀ i j v w, muY PY S.F i v w = muY PY S.F j v w)
    (hpos : ∀ i w, P.Pr (fun ω => S.W ω.1 i = w) ≠ 0 →
      hBar P (liftA (fun i a => S.V a i)) (liftA (fun i a => S.W a i)) (S.sX i xs) w ≠ 0) :
    P.E (fun ω => (1 / (Fintype.card ι : ℝ)) *
        ∑ i, Ycf S.F (S.staticIntervention (Z := Z) xs)
          (fun i a => S.W a i) i ω)
      = (1 / (Fintype.card ι : ℝ)) * ∑ i, P.E (fun ω =>
          mPool P (Yobs S.F (fun i a => S.V a i) (fun i a => S.W a i))
            (liftA (fun i a => S.V a i)) (liftA (fun i a => S.W a i)) (S.sX i xs)
            (S.W ω.1 i)) := by
  rw [gFormula_pooled P PA PY h S.F (fun i a => S.V a i) _ _ hhom fun i v w hs => by
    obtain ⟨rfl, hw⟩ := S.static_support P xs hs
    exact hpos i w hw]
  unfold psiPool
  rw [← avg_sum_hJoint]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  exact sum_hJoint_mul P _ _ i _

/-- **Eq. (3) and the §4.1 display with the printed common `m`.** For [any intervention](hyp:φ),
under [(A1)](hyp:h), [outcome means that agree across units](hyp:hhom) and [positivity in the pooled
sample](hyp:hpos), [`E[Ȳ*] = (1/n) ∑ᵢ ∑_{v,w} m(v, w) h*ᵢ(v, w)`](goal) with one pooled regression
`m`. -/
theorem ogburn_identification_pooled
    (P : FiniteDesign (((ι → EC) × (ι → EX) × Z) × (ι → EY)))
    (PA : FiniteDesign ((ι → EC) × (ι → EX) × Z)) (PY : FiniteDesign (ι → EY))
    (h : BlockIndep P PA PY) (φ : Intervention ι EC EX Z 𝒱)
    (hhom : ∀ i j v w, muY PY S.F i v w = muY PY S.F j v w)
    (hpos : ∀ i v w, hJoint P (liftA φ) (liftA (fun i a => S.W a i)) i v w ≠ 0 →
      hBar P (liftA (fun i a => S.V a i)) (liftA (fun i a => S.W a i)) v w ≠ 0) :
    P.E (fun ω => (1 / (Fintype.card ι : ℝ)) * ∑ i, Ycf S.F φ (fun i a => S.W a i) i ω)
      = (1 / (Fintype.card ι : ℝ)) * ∑ i, ∑ v, ∑ w,
        hJoint P (liftA φ) (liftA (fun i a => S.W a i)) i v w
          * mPool P (Yobs S.F (fun i a => S.V a i) (fun i a => S.W a i))
            (liftA (fun i a => S.V a i)) (liftA (fun i a => S.W a i)) v w := by
  rw [gFormula_pooled P PA PY h S.F (fun i a => S.V a i) _ _ hhom hpos, avg_sum_hJoint]
  rfl

omit [Fintype EC] [Fintype EX] [Fintype 𝒱] [Fintype 𝒲] [DecidableEq 𝒱] [DecidableEq 𝒲] in
/-- **Homogeneity from (A2a).** If [`f_Y` is the same at every unit's degree](hyp:hcommon) and [the
outcome errors are identically distributed](hyp:hid), then [the outcome-error means `μᵢ` agree
across units](goal), so `mReg_eq_mPool` and `gFormula_pooled` apply. -/
theorem homogeneous_of_identical (PY : FiniteDesign (ι → EY))
    (hcommon : ∀ i j, S.fY (closedDeg G i) = S.fY (closedDeg G j))
    (hid : IdentDistErr PY fun i e => e i) :
    ∀ i j v w, muY PY S.F i v w = muY PY S.F j v w := by
  intro i j v w
  unfold muY F
  rw [hcommon i j]
  exact hid i j (S.fY (closedDeg G j) v w)

end NetSEM

end NetSEM

end Ogburn
end ExperimentLib
