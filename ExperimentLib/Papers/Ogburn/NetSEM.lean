/-
Ogburn et al., eq. (1) and §4: the network structural equation model.

`NetSEM` is the paper's model `C = f_C(ε_C)`, `X = f_X(W, ε_X)`, `Y = f_Y(V, W, ε_Y)` with summaries
`Wᵢ = s_W(C, A)ᵢ` and `Vᵢ = s_X(X, A)ᵢ` of fixed dimension (A6). An `Intervention` replaces the
treatment equation: static, dynamic (a function of `C`), stochastic (eq. 6, through the
intervention's own randomization `ζ`) and interventions on ties (§4.3, a new adjacency matrix, fixed
or random).

`ogburn_identification` is the g-formula for any intervention under (A1) and positivity (A7);
`homogeneous_of_identical` gives the common regression when the outcome errors are identically
distributed (A2a) and `f_Y` does not depend on the unit.
-/
module

public import ExperimentLib.Papers.Ogburn.Identification

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib
namespace Ogburn

/-! ### The network structural model and its interventions -/

section NetSEM

/-- **The structural model of eq. (1) in summary form (A6).** Units `ι`; [covariates
`Cᵢ = f_C,i(ε_C,i)`, summaries `Wᵢ = s_C,i(C)`, treatments `Xᵢ = f_X,i(Wᵢ, ε_X,i)`, summaries
`Vᵢ = s_X,i(X)` and outcomes `Yᵢ = f_Y,i(Vᵢ, Wᵢ, ε_Y,i)`](goal). The structural functions are
indexed by the unit because the paper lets them depend on the degree `Kᵢ`. -/
structure NetSEM (ι EC EX EY 𝒞 𝒳 𝒱 𝒲 : Type*) where
  /-- Covariate equation. -/
  fC : ι → EC → 𝒞
  /-- Covariate summary `s_C`. -/
  sC : ι → (ι → 𝒞) → 𝒲
  /-- Treatment equation. -/
  fX : ι → 𝒲 → EX → 𝒳
  /-- Treatment summary `s_X`. -/
  sX : ι → (ι → 𝒳) → 𝒱
  /-- Outcome equation. -/
  fY : ι → 𝒱 → 𝒲 → EY → ℝ

namespace NetSEM

variable {ι EC EX EY Z 𝒞 𝒳 𝒱 𝒲 : Type*}
variable (S : NetSEM ι EC EX EY 𝒞 𝒳 𝒱 𝒲)

/-- The [covariate vector](goal) `C` at [covariate errors](hyp:eC). -/
def cov (eC : ι → EC) : ι → 𝒞 := fun j => S.fC j (eC j)

/-- The [covariate summaries](goal) `Wᵢ = s_C,i(C)` at [pre-outcome randomness](hyp:a)
`a = (ε_C, ε_X, ζ)`. -/
def W (a : (ι → EC) × (ι → EX) × Z) (i : ι) : 𝒲 := S.sC i (S.cov a.1)

/-- The [treatment vector](goal) `Xⱼ = f_X,j(Wⱼ, ε_X,j)`. -/
def X (a : (ι → EC) × (ι → EX) × Z) : ι → 𝒳 := fun j => S.fX j (S.W a j) (a.2.1 j)

/-- The [treatment summaries](goal) `Vᵢ = s_X,i(X)`. -/
def V (a : (ι → EC) × (ι → EX) × Z) (i : ι) : 𝒱 := S.sX i (S.X a)

/-- The [outcome model read on the outcome-error vector](goal):
`Fᵢ(v, w, ε_Y) = f_Y,i(v, w, ε_Y,i)`. -/
def F (i : ι) (v : 𝒱) (w : 𝒲) (eY : ι → EY) : ℝ := S.fY i v w (eY i)

/-- An [intervention](goal): the counterfactual summary `V*ᵢ` as a known function of the
observed covariates, the observed treatments and the intervention's own randomization `ζ`. -/
def Intervention (ι 𝒞 𝒳 𝒱 Z : Type*) := ι → (ι → 𝒞) → (ι → 𝒳) → Z → 𝒱

/-- The [counterfactual summaries](goal) `V*ᵢ` under [an intervention](hyp:φ). -/
def Vstar (φ : Intervention ι 𝒞 𝒳 𝒱 Z) (a : (ι → EC) × (ι → EX) × Z) (i : ι) : 𝒱 :=
  φ i (S.cov a.1) (S.X a) a.2.2

/-- A [static intervention](goal) `X = x*`: `V*ᵢ = s_X,i(x*)`. -/
def staticIntervention (xs : ι → 𝒳) : Intervention ι 𝒞 𝒳 𝒱 Z := fun i _ _ _ => S.sX i xs

/-- A [dynamic intervention](goal) `X = d(C)`. -/
def dynamicIntervention (d : (ι → 𝒞) → ι → 𝒳) : Intervention ι 𝒞 𝒳 𝒱 Z :=
  fun i c _ _ => S.sX i (d c)

/-- A [stochastic intervention](goal) `X* = r(C, ζ)`, drawn from a user-specified kernel through
the intervention's randomization `ζ` (§4.1). -/
def stochasticIntervention (r : (ι → 𝒞) → Z → ι → 𝒳) : Intervention ι 𝒞 𝒳 𝒱 Z :=
  fun i c _ z => S.sX i (r c z)

/-- The [summary of the treatments of `i`'s alters in an adjacency matrix `A`](goal), for [a
summary of the masked treatment vector](hyp:g): `s^A_X,i(x) = gᵢ((xⱼ if A i j)ⱼ)`. -/
def localSummary (g : ι → (ι → Option 𝒳) → 𝒱) (A : ι → ι → Bool) (i : ι) (x : ι → 𝒳) : 𝒱 :=
  g i (fun j => if A i j then some (x j) else none)

/-- **An intervention on ties (§4.3).** [Replace the adjacency matrix in `s_X` by
`A*`](goal), keeping the natural treatments: `V*ᵢ = s^{A*}_X,i(X)`. -/
def tieIntervention (g : ι → (ι → Option 𝒳) → 𝒱) (As : ι → ι → Bool) :
    Intervention ι 𝒞 𝒳 𝒱 Z :=
  fun i _ x _ => localSummary g As i x

/-- **An intervention on network features (§4.3).** [Draw `A*` from a class of adjacency
matrices through `ζ`](goal) and use it in `s_X`. -/
def randomTieIntervention (g : ι → (ι → Option 𝒳) → 𝒱) (As : Z → ι → ι → Bool) :
    Intervention ι 𝒞 𝒳 𝒱 Z :=
  fun i _ x z => localSummary g (As z) i x

variable [Fintype ι] [DecidableEq ι] [Fintype EC] [Fintype EX] [Fintype EY] [Fintype Z]
variable [Fintype 𝒱] [Fintype 𝒲] [DecidableEq 𝒱] [DecidableEq 𝒲]

/-- **Identification (eq. 3, §4.1, §4.3).** For [the network SEM](hyp:S) with [a joint law of
the pre-outcome randomness `(ε_C, ε_X, ζ)` and the outcome errors `ε_Y`](hyp:P) satisfying
[(A1)](hyp:h), [any intervention `φ`](hyp:φ), and [positivity:
`P(V*ᵢ = v, Wᵢ = w) ≠ 0 → P(Vᵢ = v, Wᵢ = w) ≠ 0`](hyp:hpos), [the expected average
counterfactual outcome is `(1/n) ∑ᵢ ∑_{v,w} h*ᵢ(v, w) mᵢ(v, w)`](goal). Both factors are
functionals of the joint law of the observed `(C, X, Y)` and the intervention's randomization. -/
theorem ogburn_identification (P : FiniteDesign (((ι → EC) × (ι → EX) × Z) × (ι → EY)))
    (PA : FiniteDesign ((ι → EC) × (ι → EX) × Z)) (PY : FiniteDesign (ι → EY))
    (h : BlockIndep P PA PY) (φ : Intervention ι 𝒞 𝒳 𝒱 Z)
    (hpos : ∀ i v w, hJoint P (liftA (fun i a => S.Vstar φ a i)) (liftA (fun i a => S.W a i))
        i v w ≠ 0 → hJoint P (liftA (fun i a => S.V a i)) (liftA (fun i a => S.W a i)) i v w ≠ 0) :
    P.E (fun ω => (1 / (Fintype.card ι : ℝ)) *
        ∑ i, Ycf S.F (fun i a => S.Vstar φ a i) (fun i a => S.W a i) i ω)
      = (1 / (Fintype.card ι : ℝ)) * ∑ i, ∑ v, ∑ w,
          hJoint P (liftA (fun i a => S.Vstar φ a i)) (liftA (fun i a => S.W a i)) i v w
          * mReg P (Yobs S.F (fun i a => S.V a i) (fun i a => S.W a i))
              (liftA (fun i a => S.V a i)) (liftA (fun i a => S.W a i)) i v w :=
  gFormula P PA PY h S.F _ _ _ hpos

/-- **Identification of a static intervention (eq. 2).** Under [(A1)](hyp:h) and [positivity of
`s_X,i(x*)` in every `Wᵢ`-stratum](hyp:hpos), [`E[Ȳ*] = (1/n) ∑ᵢ E[mᵢ(s_X,i(x*), Wᵢ)]`](goal),
i.e. `(1/n) ∑ᵢ ∑_c m{s_X,i(x*), s_C,i(c)} p_C(c)`. -/
theorem ogburn_identification_static
    (P : FiniteDesign (((ι → EC) × (ι → EX) × Z) × (ι → EY)))
    (PA : FiniteDesign ((ι → EC) × (ι → EX) × Z)) (PY : FiniteDesign (ι → EY))
    (h : BlockIndep P PA PY) (xs : ι → 𝒳)
    (hpos : ∀ i w, P.Pr (fun ω => S.W ω.1 i = w) ≠ 0 →
      hJoint P (liftA (fun i a => S.V a i)) (liftA (fun i a => S.W a i)) i (S.sX i xs) w ≠ 0) :
    P.E (fun ω => (1 / (Fintype.card ι : ℝ)) *
        ∑ i, Ycf S.F (fun i a => S.Vstar (S.staticIntervention (Z := Z) xs) a i)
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
    have hv : v = S.sX i xs := by
      by_contra hne
      apply hs
      have hfalse : ∀ ω : ((ι → EC) × (ι → EX) × Z) × (ι → EY),
          ¬ (liftA (fun i a => S.Vstar (S.staticIntervention (Z := Z) xs) a i) i ω = v ∧
            liftA (fun i a => S.W a i) i ω = w) := fun ω hω => hne hω.1.symm
      simp [hJoint, FiniteDesign.Pr, FiniteDesign.E, FiniteDesign.ind, hfalse]
    subst hv
    refine hpos i w fun hw => hs ?_
    unfold hJoint
    refine le_antisymm ?_ (P.Pr_nonneg _)
    refine (P.Pr_mono
      (fun ω => liftA (fun i a => S.Vstar (S.staticIntervention (Z := Z) xs) a i) i ω
          = S.sX i xs ∧ liftA (fun i a => S.W a i) i ω = w)
      (fun ω => S.W ω.1 i = w) fun ω hω => hω.2).trans (le_of_eq hw)

omit [Fintype EC] [Fintype EX] [Fintype 𝒱] [Fintype 𝒲] [DecidableEq 𝒱] [DecidableEq 𝒲] in
/-- **Homogeneity from (A2a).** If [`f_Y` does not depend on the unit](hyp:hcommon) and [the
outcome errors are identically distributed](hyp:hid), then [the outcome-error means `μᵢ` agree
across units](goal), so `mReg_eq_mPool` and `gFormula_pooled` apply. -/
theorem homogeneous_of_identical (PY : FiniteDesign (ι → EY))
    (hcommon : ∀ i j, S.fY i = S.fY j)
    (hid : ∀ i j (g : EY → ℝ), PY.E (fun e => g (e i)) = PY.E (fun e => g (e j))) :
    ∀ i j v w, muY PY S.F i v w = muY PY S.F j v w := by
  intro i j v w
  unfold muY F
  rw [hcommon i j]
  exact hid i j (S.fY j v w)

end NetSEM

end NetSEM

end Ogburn
end ExperimentLib
