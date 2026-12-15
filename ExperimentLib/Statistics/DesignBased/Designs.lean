module

public import Causalean.Experimentation.DesignBased.Designs.BernoulliMoments

/-!
# Small finite designs

Designs used across the library: the constant-probability Bernoulli design, the fair coin, the
uniform design on a finite type or a finite set, and the point mass. Their moments come from
Causalean (`bernoulliDesign_*`, `coinDesign_E`) or are proved here.

## Main definitions

* `bernUniform`: the Bernoulli design with the same probability `p` for every unit
  (`bernoulliDesign (fun _ => p)`).
* `fairCoin`: the fair coin on `Bool` as a `FiniteDesign`.
* `uniformDesign`: the uniform design on a finite type or on a finite set.
* `pointDesign`: the point mass at one assignment.

## Implementation notes

Before this file, each was defined again in several paper folders:

* constant-`p` Bernoulli: `bern` in ParkWager, WangBakhitovCoey, DifferencesInNeighbors and
  PapadogeorgouSongImbensMealli, `bernC` in LiWager, `bd` in WangSamiiChangAronow;
* the fair coin: `coin` in Ogburn, Bipartite and DengXuKohaviWalker, `coinDesign` in JiangWang;
* the uniform design: `uniformDesign` in Core/Design/MixtureDesign and WeinsteinNevo,
  `uniformDesignOfCard` in HuLiWager, `unif3` in Bipartite, EcklesKarrerUgander, JiangWang and
  PapadogeorgouSongImbensMealli, `uniformOn` (on a finite set) in MissaultEtAl;
* the point mass: `pointDesign` in ParkWager and SpilloverHeterogeneity, `pointMass` in Ogburn.

Those names are now abbreviations of the definitions here.
-/

@[expose] public section

open scoped BigOperators
open Finset Causalean.Experimentation.DesignBased

namespace ExperimentLib.Statistics.DesignBased

/-! ### Constant-probability Bernoulli design -/

section Bernoulli

variable (U : Type*) [Fintype U] [DecidableEq U] (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)

/-- The [Bernoulli design](goal) on [a finite set of units](hyp:U) that treats each unit
independently with [a common probability `p ∈ [0, 1]`](hyp:p,hp0,hp1). -/
noncomputable abbrev bernUniform : FiniteDesign (U → Bool) :=
  bernoulliDesign (fun _ : U => p) (fun _ => hp0) (fun _ => hp1)

variable {U}

/-- Under [`bernUniform p`](hyp:p,hp0,hp1), [a function of one unit's assignment has mean
`p g(true) + (1 − p) g(false)`](goal). -/
theorem bernUniform_E_eval (i : U) (g : Bool → ℝ) :
    (bernUniform U p hp0 hp1).E (fun z => g (z i)) = p * g true + (1 - p) * g false :=
  bernoulliDesign_E_treatInd _ _ _ i g

/-- Under [`bernUniform p`](hyp:p,hp0,hp1), [each treatment indicator has mean `p`](goal). -/
theorem bernUniform_E_treatInd (i : U) : (bernUniform U p hp0 hp1).E (treatInd i) = p :=
  bernoulliDesign_E_treat _ _ _ i

/-- Under [`bernUniform p`](hyp:p,hp0,hp1), [treatment indicators are uncorrelated, each with
variance `p(1 − p)`](goal). -/
theorem bernUniform_Cov_treatInd (i j : U) :
    (bernUniform U p hp0 hp1).Cov (treatInd i) (treatInd j) =
      if i = j then p * (1 - p) else 0 := by
  split_ifs with h
  · subst h
    rw [FiniteDesign.Cov_self]
    exact bernoulliDesign_Var_treatInd _ _ _ i
  · exact bernoulliDesign_Cov_treatInd _ _ _ h

/-- Under [`bernUniform p`](hyp:p,hp0,hp1), [a product of per-unit factors has mean
`∏ᵢ (p gᵢ(true) + (1 − p) gᵢ(false))`](goal). -/
theorem bernUniform_E_prod (g : U → Bool → ℝ) :
    (bernUniform U p hp0 hp1).E (fun z => ∏ i, g i (z i)) =
      ∏ i, (p * g i true + (1 - p) * g i false) :=
  bernoulliDesign_E_prod _ _ _ g

end Bernoulli

/-! ### Fair coin -/

/-- The [fair coin](goal) on `Bool`: Causalean's `coinDesign (1/2)`. -/
noncomputable abbrev fairCoin : FiniteDesign Bool :=
  coinDesign (1 / 2) (by norm_num) (by norm_num)

/-- Each side of [the fair coin](goal) has [probability `1/2`](hyp:b). -/
@[simp] theorem fairCoin_p (b : Bool) : fairCoin.p b = 1 / 2 := by
  cases b <;> norm_num [coinDesign]

/-- Under [the fair coin](hyp:g), [`E g = (g true + g false)/2`](goal). -/
theorem fairCoin_E (g : Bool → ℝ) : fairCoin.E g = (g true + g false) / 2 := by
  rw [coinDesign_E]; ring

/-! ### Uniform designs -/

/-- The [uniform design](goal) on [a nonempty finite type](hyp:Ω). -/
noncomputable def uniformDesign (Ω : Type*) [Fintype Ω] [Nonempty Ω] : FiniteDesign Ω where
  p _ := 1 / (Fintype.card Ω : ℝ)
  p_nonneg _ := by positivity
  p_sum := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp

/-- Every outcome of [the uniform design](hyp:Ω) has [probability `1/|Ω|`](goal). -/
@[simp] theorem uniformDesign_p {Ω : Type*} [Fintype Ω] [Nonempty Ω] (ω : Ω) :
    (uniformDesign Ω).p ω = 1 / (Fintype.card Ω : ℝ) := rfl

/-- Under [the uniform design](hyp:Ω), [`E X` is the average of `X`](goal). -/
theorem E_uniformDesign {Ω : Type*} [Fintype Ω] [Nonempty Ω] (X : Ω → ℝ) :
    (uniformDesign Ω).E X = (1 / (Fintype.card Ω : ℝ)) * ∑ ω, X ω := by
  unfold FiniteDesign.E uniformDesign
  rw [Finset.mul_sum]

/-- **Invariance of the uniform design** under [a bijection](hyp:e): [`E[X ∘ e] = E[X]`](goal). -/
theorem E_uniformDesign_comp {Ω : Type*} [Fintype Ω] [Nonempty Ω] (e : Ω ≃ Ω) (X : Ω → ℝ) :
    (uniformDesign Ω).E (fun ω => X (e ω)) = (uniformDesign Ω).E X := by
  rw [E_uniformDesign, E_uniformDesign, Equiv.sum_comp e X]

/-- Under [the uniform design](hyp:Ω), [the probability of an event is its share of
outcomes](goal). -/
theorem uniformDesign_Pr {Ω : Type*} [Fintype Ω] [Nonempty Ω] (A : Ω → Prop) [DecidablePred A] :
    (uniformDesign Ω).Pr A = (univ.filter A).card / Fintype.card Ω := by
  unfold FiniteDesign.Pr FiniteDesign.E FiniteDesign.ind uniformDesign
  simp only
  rw [← Finset.mul_sum, Finset.sum_boole]
  ring

/-- The [uniform design on a nonempty finite set](goal) [`A`](hyp:A,hA): every outcome in `A` has
probability `1/|A|`, every other outcome probability `0`. -/
noncomputable def uniformOn {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (A : Finset Ω)
    (hA : A.Nonempty) : FiniteDesign Ω where
  p z := if z ∈ A then 1 / (A.card : ℝ) else 0
  p_nonneg z := by split_ifs <;> positivity
  p_sum := by
    rw [Finset.sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    have : (A.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.2 hA).ne'
    field_simp

/-- Under [the uniform design on `A`](hyp:A,hA), [`E X` is the average of `X` over `A`](goal). -/
theorem E_uniformOn {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (A : Finset Ω) (hA : A.Nonempty)
    (X : Ω → ℝ) : (uniformOn A hA).E X = (1 / (A.card : ℝ)) * ∑ z ∈ A, X z := by
  unfold FiniteDesign.E uniformOn
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_mem, univ_inter, Finset.mul_sum]

/-! ### Point mass -/

/-- The [point mass](goal) at [an outcome `z₀`](hyp:z0). -/
noncomputable def pointDesign {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (z0 : Ω) :
    FiniteDesign Ω where
  p z := if z = z0 then 1 else 0
  p_nonneg z := by split_ifs <;> norm_num
  p_sum := by simp

/-- [The point mass at `z₀`](hyp:z0) [puts all its weight on `z₀`](goal). -/
@[simp] theorem pointDesign_p {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (z0 z : Ω) :
    (pointDesign z0).p z = if z = z0 then 1 else 0 := rfl

/-- Under [the point mass at `z₀`](hyp:z0), [`E X = X z₀`](goal). -/
@[simp] theorem E_pointDesign {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (z0 : Ω) (X : Ω → ℝ) :
    (pointDesign z0).E X = X z0 := by
  unfold FiniteDesign.E pointDesign
  simp

end ExperimentLib.Statistics.DesignBased


/-! ### Deprecated names from the former `Foundations/` folder -/

namespace ExperimentLib.Foundations.DesignBased

@[deprecated (since := "2026-12-13")]
alias bernUniform := ExperimentLib.Statistics.DesignBased.bernUniform
@[deprecated (since := "2026-12-13")]
alias bernUniform_E_eval := ExperimentLib.Statistics.DesignBased.bernUniform_E_eval
@[deprecated (since := "2026-12-13")]
alias bernUniform_E_treatInd := ExperimentLib.Statistics.DesignBased.bernUniform_E_treatInd
@[deprecated (since := "2026-12-13")]
alias bernUniform_Cov_treatInd := ExperimentLib.Statistics.DesignBased.bernUniform_Cov_treatInd
@[deprecated (since := "2026-12-13")]
alias bernUniform_E_prod := ExperimentLib.Statistics.DesignBased.bernUniform_E_prod
@[deprecated (since := "2026-12-13")]
alias fairCoin := ExperimentLib.Statistics.DesignBased.fairCoin
@[deprecated (since := "2026-12-13")]
alias fairCoin_p := ExperimentLib.Statistics.DesignBased.fairCoin_p
@[deprecated (since := "2026-12-13")]
alias fairCoin_E := ExperimentLib.Statistics.DesignBased.fairCoin_E
@[deprecated (since := "2026-12-13")]
alias uniformDesign := ExperimentLib.Statistics.DesignBased.uniformDesign
@[deprecated (since := "2026-12-13")]
alias uniformDesign_p := ExperimentLib.Statistics.DesignBased.uniformDesign_p
@[deprecated (since := "2026-12-13")]
alias E_uniformDesign := ExperimentLib.Statistics.DesignBased.E_uniformDesign
@[deprecated (since := "2026-12-13")]
alias E_uniformDesign_comp := ExperimentLib.Statistics.DesignBased.E_uniformDesign_comp
@[deprecated (since := "2026-12-13")]
alias uniformDesign_Pr := ExperimentLib.Statistics.DesignBased.uniformDesign_Pr
@[deprecated (since := "2026-12-13")]
alias uniformOn := ExperimentLib.Statistics.DesignBased.uniformOn
@[deprecated (since := "2026-12-13")]
alias E_uniformOn := ExperimentLib.Statistics.DesignBased.E_uniformOn
@[deprecated (since := "2026-12-13")]
alias pointDesign := ExperimentLib.Statistics.DesignBased.pointDesign
@[deprecated (since := "2026-12-13")]
alias pointDesign_p := ExperimentLib.Statistics.DesignBased.pointDesign_p
@[deprecated (since := "2026-12-13")]
alias E_pointDesign := ExperimentLib.Statistics.DesignBased.E_pointDesign

end ExperimentLib.Foundations.DesignBased
