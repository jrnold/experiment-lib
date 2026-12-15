/-
Ogburn et al., moments of the unit summaries.

On a finite law, `hJoint P V W i v w = P(Vᵢ = v, Wᵢ = w)` and
`qJoint P Y V W i v w = E[Yᵢ 1{Vᵢ = v, Wᵢ = w}]` are the joint probability and the joint first
moment of unit `i`'s summaries, and `mReg = qJoint / hJoint` is unit `i`'s regression
`mᵢ(v, w) = E[Yᵢ | Vᵢ = v, Wᵢ = w]`. `sum_hJoint_mul` and `sum_qJoint_mul` turn an expectation of a
function of `(Vᵢ, Wᵢ)` into a sum over cells, which every identification proof uses. The file also
holds the fair coin and the point mass used by the examples.
-/
module

public import ExperimentLib.Statistics.DesignBased.Designs
public import Causalean.Experimentation.DesignBased.ProductBlock

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib
namespace Ogburn

/-! ### Joint probabilities, moments and regressions of summaries -/

section Moments

variable {Ω : Type*} [Fintype Ω] (P : FiniteDesign Ω)
variable {ι 𝒱 𝒲 : Type*} [Fintype ι] [Fintype 𝒱] [Fintype 𝒲] [DecidableEq 𝒱] [DecidableEq 𝒲]

/-- For [a finite law](hyp:P), [summaries `V`, `W`](hyp:V,W), [a unit](hyp:i) and [values](hyp:v,w),
the [joint probability](goal) `hᵢ(v, w) = P(Vᵢ = v, Wᵢ = w)`. -/
noncomputable def hJoint (V : ι → Ω → 𝒱) (W : ι → Ω → 𝒲) (i : ι) (v : 𝒱) (w : 𝒲) : ℝ :=
  P.Pr (fun ω => V i ω = v ∧ W i ω = w)

/-- For [a finite law](hyp:P), [outcomes `Y`](hyp:Y) and [summaries `V`, `W`](hyp:V,W), the
[joint moment](goal) `qᵢ(v, w) = E[Yᵢ 1{Vᵢ = v, Wᵢ = w}]`. -/
noncomputable def qJoint (Y : ι → Ω → ℝ) (V : ι → Ω → 𝒱) (W : ι → Ω → 𝒲) (i : ι) (v : 𝒱)
    (w : 𝒲) : ℝ :=
  P.E (fun ω => Y i ω * FiniteDesign.ind (fun ω => V i ω = v ∧ W i ω = w) ω)

/-- The [regression of `Yᵢ` on `(Vᵢ, Wᵢ)`](goal) `mᵢ(v, w) = qᵢ(v, w)/hᵢ(v, w)` for [a finite
law](hyp:P), [outcomes](hyp:Y) and [summaries](hyp:V,W) (`0` off the support). -/
noncomputable def mReg (Y : ι → Ω → ℝ) (V : ι → Ω → 𝒱) (W : ι → Ω → 𝒲) (i : ι) (v : 𝒱)
    (w : 𝒲) : ℝ :=
  qJoint P Y V W i v w / hJoint P V W i v w

omit [Fintype ι] in
/-- **Partition of an expectation by the values of `(Vᵢ, Wᵢ)`.** For [a finite law](hyp:P),
[any statistic `X`](hyp:X) and [any function `g` of the summaries](hyp:g),
[`∑_{v,w} E[X 1{Vᵢ = v, Wᵢ = w}] g(v, w) = E[X g(Vᵢ, Wᵢ)]`](goal). -/
lemma sum_moment_mul (X : Ω → ℝ) (V : ι → Ω → 𝒱) (W : ι → Ω → 𝒲) (i : ι)
    (g : 𝒱 → 𝒲 → ℝ) :
    ∑ v, ∑ w, P.E (fun ω => X ω * FiniteDesign.ind (fun ω => V i ω = v ∧ W i ω = w) ω)
        * g v w
      = P.E (fun ω => X ω * g (V i ω) (W i ω)) := by
  have h : ∀ ω, X ω * g (V i ω) (W i ω)
      = ∑ v, ∑ w, (X ω * FiniteDesign.ind (fun ω => V i ω = v ∧ W i ω = w) ω) * g v w := by
    intro ω
    rw [Finset.sum_eq_single (V i ω), Finset.sum_eq_single (W i ω)]
    · simp [FiniteDesign.ind]
    · intro w _ hw; simp [FiniteDesign.ind, Ne.symm hw]
    · simp
    · intro v _ hv
      refine Finset.sum_eq_zero fun w _ => ?_
      simp [FiniteDesign.ind, Ne.symm hv]
    · simp
  rw [P.E_congr h, P.E_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [P.E_sum]
  exact Finset.sum_congr rfl fun w _ => (P.E_mul_const _ _).symm

omit [Fintype ι] in
/-- The partition with `X = 1`: [`∑_{v,w} hᵢ(v, w) g(v, w) = E[g(Vᵢ, Wᵢ)]`](goal) for [a finite
law](hyp:P), [summaries](hyp:V,W) and [any `g`](hyp:g). -/
lemma sum_hJoint_mul (V : ι → Ω → 𝒱) (W : ι → Ω → 𝒲) (i : ι) (g : 𝒱 → 𝒲 → ℝ) :
    ∑ v, ∑ w, hJoint P V W i v w * g v w = P.E (fun ω => g (V i ω) (W i ω)) := by
  have := sum_moment_mul P (fun _ => 1) V W i g
  simp only [one_mul] at this
  exact this

omit [Fintype ι] in
/-- The partition with `X = Yᵢ`: [`∑_{v,w} qᵢ(v, w) g(v, w) = E[Yᵢ g(Vᵢ, Wᵢ)]`](goal). -/
lemma sum_qJoint_mul (Y : ι → Ω → ℝ) (V : ι → Ω → 𝒱) (W : ι → Ω → 𝒲) (i : ι)
    (g : 𝒱 → 𝒲 → ℝ) :
    ∑ v, ∑ w, qJoint P Y V W i v w * g v w = P.E (fun ω => Y i ω * g (V i ω) (W i ω)) :=
  sum_moment_mul P (Y i) V W i g

omit [Fintype ι] [Fintype 𝒱] [Fintype 𝒲] in
lemma hJoint_nonneg (V : ι → Ω → 𝒱) (W : ι → Ω → 𝒲) (i : ι) (v : 𝒱) (w : 𝒲) :
    0 ≤ hJoint P V W i v w :=
  P.Pr_nonneg _

omit [Fintype ι] [Fintype 𝒱] [Fintype 𝒲] in
/-- On a [null cell `hᵢ(v, w) = 0`](hyp:h), [the joint moment vanishes](goal). -/
lemma qJoint_eq_zero (Y : ι → Ω → ℝ) (V : ι → Ω → 𝒱) (W : ι → Ω → 𝒲) (i : ι) (v : 𝒱)
    (w : 𝒲) (h : hJoint P V W i v w = 0) : qJoint P Y V W i v w = 0 := by
  unfold hJoint FiniteDesign.Pr FiniteDesign.E at h
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun ω _ =>
    mul_nonneg (P.p_nonneg ω) (FiniteDesign.ind_nonneg _ ω)).mp h
  unfold qJoint FiniteDesign.E
  refine Finset.sum_eq_zero fun ω hω => ?_
  have := hz ω hω
  calc P.p ω * (Y i ω * FiniteDesign.ind (fun ω => V i ω = v ∧ W i ω = w) ω)
      = Y i ω * (P.p ω * FiniteDesign.ind (fun ω => V i ω = v ∧ W i ω = w) ω) := by ring
    _ = 0 := by rw [this, mul_zero]

omit [Fintype ι] [Fintype 𝒱] [Fintype 𝒲] in
/-- [`qᵢ(v, w) = hᵢ(v, w) mᵢ(v, w)` on every cell](goal), including null cells. -/
lemma qJoint_eq_mul (Y : ι → Ω → ℝ) (V : ι → Ω → 𝒱) (W : ι → Ω → 𝒲) (i : ι) (v : 𝒱)
    (w : 𝒲) : qJoint P Y V W i v w = hJoint P V W i v w * mReg P Y V W i v w := by
  by_cases h : hJoint P V W i v w = 0
  · rw [qJoint_eq_zero P Y V W i v w h, h, zero_mul]
  · unfold mReg; field_simp

end Moments

/-! ### Small laws used by the examples -/

/-- A [fair coin](goal) on `Bool`. -/
noncomputable abbrev coin : FiniteDesign Bool :=
  ExperimentLib.Statistics.DesignBased.fairCoin

/-- The [point mass](goal) on `Unit`. -/
noncomputable abbrev pointMass : FiniteDesign Unit :=
  ExperimentLib.Statistics.DesignBased.pointDesign ()

end Ogburn
end ExperimentLib
