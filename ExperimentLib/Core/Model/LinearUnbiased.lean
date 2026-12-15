/-
Linear unbiased estimation under a finite design (paper-independent; used by M20).

A *linear estimator* weights each unit's observed outcome, `τ̂(ω) = ∑ᵢ wᵢ(ω) Yᵢ(a(ω))`, with
weights that may depend on the whole assignment `ω`. It is a *linear unbiased estimator* (LUE)
of a target `τ` over a model class `M` (a set of potential-outcome functions) when its design
expectation equals `τ(μ)` for every `μ ∈ M`. This is the framework of Sussman & Airoldi
(arXiv:1702.03578, §5), stated for any finite design and any model class.

* `IsLUE.target_eq_zero`: an LUE exists only if the target is identified on the design's
  support (outcomes that vanish wherever the design puts mass have target zero).
* `exists_isLUE_iff`: for a model class that is a linear subspace and a linear target, that
  identification condition is also sufficient (finite-dimensional duality). So "an unbiased
  linear estimator exists" and "the target is identified on the support" are the same thing.
* `ivar`: the integrated mean squared error of a linear estimator with respect to a finite
  nonnegative weighting `q` of outcome functions `Y s` (a finite prior, S&A §6).
  `ivar_le_of_kkt` is a Gauss–Markov criterion: if `w` is an LUE and the `q`-weighted cross
  moment `∑ₛ qₛ Yₛᵢ(a(ω)) τ̂ₛ(ω)` is, on the support, an outcome function `ν` in the model,
  then `w` has the smallest integrated MSE among all LUEs. `ivar_eq_add` gives the exact gap.
-/
module

public import ExperimentLib.Statistics.DesignBased.Variance
public import ExperimentLib.Core.Estimator
@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased
open ExperimentLib.Statistics.DesignBased (E_congr_supp)

namespace ExperimentLib

variable {U Ω : Type*} [Fintype U] [Fintype Ω]

/-- For [an assignment map](hyp:a) from design outcomes to unit-level assignments,
[estimator weights](hyp:w) and [potential outcomes](hyp:μ), the [linear estimate](goal)
`∑ᵢ wᵢ(ω) μᵢ(a(ω))` at [a design outcome](hyp:ω). -/
def linEst (a : Ω → U → Bool) (w : Ω → U → ℝ) (μ : U → (U → Bool) → ℝ) (ω : Ω) : ℝ :=
  ∑ i, w ω i * μ i (a ω)

/-- The weights [`w`](hyp:w) define a [linear unbiased estimator](goal) of [a target](hyp:τ)
over [a model class](hyp:M) under [a design](hyp:D) with [assignment map](hyp:a): the design
expectation of the linear estimate equals the target for every outcome function in the
class. -/
def IsLUE (D : FiniteDesign Ω) (a : Ω → U → Bool) (M : (U → (U → Bool) → ℝ) → Prop)
    (τ : (U → (U → Bool) → ℝ) → ℝ) (w : Ω → U → ℝ) : Prop :=
  ∀ μ, M μ → D.E (linEst a w μ) = τ μ

/-- For [a design](hyp:D), [an assignment map](hyp:a), [a finite nonnegative weighting](hyp:q)
of [outcome functions](hyp:Y) (a finite prior), [a target](hyp:τ) and [weights](hyp:w), the
[integrated mean squared error](goal) `∑ₛ qₛ E_D[(τ̂ₛ − τ(Yₛ))²]`. For an LUE and draws in
the model it is the integrated variance of Sussman & Airoldi §6. -/
noncomputable def ivar {S : Type*} [Fintype S] (D : FiniteDesign Ω) (a : Ω → U → Bool)
    (q : S → ℝ) (Y : S → U → (U → Bool) → ℝ) (τ : (U → (U → Bool) → ℝ) → ℝ)
    (w : Ω → U → ℝ) : ℝ :=
  ∑ s, q s * D.E (fun ω => (linEst a w (Y s) ω - τ (Y s)) ^ 2)

section Basic

variable (a : Ω → U → Bool)

omit [Fintype Ω] in
lemma linEst_add_weights (w w' : Ω → U → ℝ) (μ : U → (U → Bool) → ℝ) (ω : Ω) :
    linEst a (fun ω i => w ω i + w' ω i) μ ω = linEst a w μ ω + linEst a w' μ ω := by
  simp only [linEst, add_mul, Finset.sum_add_distrib]

omit [Fintype Ω] in
lemma linEst_sub_weights (w w' : Ω → U → ℝ) (μ : U → (U → Bool) → ℝ) (ω : Ω) :
    linEst a (fun ω i => w ω i - w' ω i) μ ω = linEst a w μ ω - linEst a w' μ ω := by
  simp only [linEst, sub_mul, Finset.sum_sub_distrib]

end Basic

/-! ### Identification and existence of LUEs -/

section Existence

variable (D : FiniteDesign Ω) (a : Ω → U → Bool)

/-- **An LUE forces identification.** If [`w` is an LUE of `τ` over `M`](hyp:hw) and [`μ` is
in the model](hyp:hμ) with [outcomes that vanish at every assignment the design can
produce](hyp:h0), then [`τ(μ) = 0`](goal). -/
theorem IsLUE.target_eq_zero {M : (U → (U → Bool) → ℝ) → Prop}
    {τ : (U → (U → Bool) → ℝ) → ℝ} {w : Ω → U → ℝ} (hw : IsLUE D a M τ w)
    {μ : U → (U → Bool) → ℝ} (hμ : M μ) (h0 : ∀ ω, D.p ω ≠ 0 → ∀ i, μ i (a ω) = 0) :
    τ μ = 0 := by
  rw [← hw μ hμ]
  rw [E_congr_supp D (Y := fun _ => 0) fun ω hω => by simp [linEst, h0 ω hω]]
  simp [FiniteDesign.E]

/-- The observation map `μ ↦ (p(ω) μᵢ(a(ω)))_{ω,i}` restricted to a model subspace. -/
noncomputable def obsMap (V : Submodule ℝ (U → (U → Bool) → ℝ)) :
    V →ₗ[ℝ] (Ω × U → ℝ) where
  toFun μ x := D.p x.1 * (μ : U → (U → Bool) → ℝ) x.2 (a x.1)
  map_add' μ ν := by ext x; simp [mul_add]
  map_smul' c μ := by ext x; simp; ring

/-- **LUEs exist iff the target is identified on the support.** For [a model class that is a
linear subspace `V`](hyp:V) and [a linear target](hyp:τ), [some weights are an LUE of `τ` over
`V`](goal) exactly when every outcome function in `V` that vanishes on the support of the design
has target zero. -/
theorem exists_isLUE_iff [DecidableEq Ω] [DecidableEq U]
    (V : Submodule ℝ (U → (U → Bool) → ℝ)) (τ : (U → (U → Bool) → ℝ) →ₗ[ℝ] ℝ) :
    (∃ w, IsLUE D a (· ∈ V) τ w) ↔
      ∀ μ ∈ V, (∀ ω, D.p ω ≠ 0 → ∀ i, μ i (a ω) = 0) → τ μ = 0 := by
  constructor
  · rintro ⟨w, hw⟩ μ hμ h0
    exact hw.target_eq_zero D a hμ h0
  · intro hid
    let O := obsMap D a V
    let τV : V →ₗ[ℝ] ℝ := τ ∘ₗ V.subtype
    have hker : LinearMap.ker O ≤ LinearMap.ker τV := by
      intro μ hμ
      rw [LinearMap.mem_ker] at hμ ⊢
      refine hid μ μ.2 fun ω hω i => ?_
      have := congrFun hμ (ω, i)
      simp only [O, obsMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
      exact (mul_eq_zero.mp this).resolve_left hω
    let h₀ : (V ⧸ LinearMap.ker O) →ₗ[ℝ] ℝ := (LinearMap.ker O).liftQ τV hker
    let f₀ : LinearMap.range O →ₗ[ℝ] ℝ := h₀ ∘ₗ (O.quotKerEquivRange).symm.toLinearMap
    obtain ⟨ℓ, hℓ⟩ := LinearMap.exists_extend f₀
    have hfac : ∀ μ : V, ℓ (O μ) = τ μ := by
      intro μ
      have h1 : ℓ (O μ) = f₀ ⟨O μ, LinearMap.mem_range_self O μ⟩ := by
        rw [← hℓ]; rfl
      rw [h1]
      simp only [f₀, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
      have h2 : (O.quotKerEquivRange).symm ⟨O μ, LinearMap.mem_range_self O μ⟩
          = (LinearMap.ker O).mkQ μ := by
        rw [LinearEquiv.symm_apply_eq]
        rfl
      rw [h2]
      rfl
    refine ⟨fun ω i => ℓ (fun x => if (ω, i) = x then 1 else 0), fun μ hμ => ?_⟩
    have hsum := LinearMap.pi_apply_eq_sum_univ ℓ (O ⟨μ, hμ⟩)
    rw [hfac] at hsum
    change D.E (linEst a _ μ) = τ μ
    rw [hsum, Fintype.sum_prod_type]
    unfold FiniteDesign.E linEst
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [O, obsMap, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
    ring

end Existence

/-! ### Integrated variance and a Gauss–Markov criterion -/

section IVar

variable {S : Type*} [Fintype S] (D : FiniteDesign Ω) (a : Ω → U → Bool)

/-- **Exact gap in integrated MSE between two LUEs.** For [a model class](hyp:M) containing
[every prior draw](hyp:hY), [two LUEs `w` and `w'`](hyp:hw,hw'), and [an outcome function `ν`
in the model](hyp:hν) that equals, on the support, [the prior-weighted cross moment of the
outcomes with `w`'s estimate](hyp:hkkt), [the integrated MSE of `w'` is that of `w` plus the
integrated second moment of the difference estimator](goal). -/
theorem ivar_eq_add {M : (U → (U → Bool) → ℝ) → Prop} {τ : (U → (U → Bool) → ℝ) → ℝ}
    (q : S → ℝ) (Y : S → U → (U → Bool) → ℝ) (hY : ∀ s, M (Y s))
    {w w' : Ω → U → ℝ} (hw : IsLUE D a M τ w) (hw' : IsLUE D a M τ w')
    {ν : U → (U → Bool) → ℝ} (hν : M ν)
    (hkkt : ∀ ω, D.p ω ≠ 0 → ∀ i, ∑ s, q s * Y s i (a ω) * linEst a w (Y s) ω = ν i (a ω)) :
    ivar D a q Y τ w' = ivar D a q Y τ w
      + ∑ s, q s * D.E (fun ω => (linEst a (fun ω i => w' ω i - w ω i) (Y s) ω) ^ 2) := by
  set Δ : Ω → U → ℝ := fun ω i => w' ω i - w ω i with hΔ
  -- the difference estimator has mean zero on every model outcome
  have hmean : ∀ μ, M μ → D.E (linEst a Δ μ) = 0 := by
    intro μ hμ
    rw [D.E_congr (linEst_sub_weights a w' w μ), FiniteDesign.E_sub, hw' μ hμ, hw μ hμ,
      sub_self]
  -- the cross term vanishes
  have hcross : ∑ s, q s * D.E (fun ω => (linEst a w (Y s) ω - τ (Y s)) * linEst a Δ (Y s) ω)
      = 0 := by
    have h1 : ∀ s, D.E (fun ω => (linEst a w (Y s) ω - τ (Y s)) * linEst a Δ (Y s) ω)
        = D.E (fun ω => linEst a w (Y s) ω * linEst a Δ (Y s) ω) := by
      intro s
      have : (fun ω => (linEst a w (Y s) ω - τ (Y s)) * linEst a Δ (Y s) ω)
          = fun ω => linEst a w (Y s) ω * linEst a Δ (Y s) ω
              - τ (Y s) * linEst a Δ (Y s) ω := by
        funext ω; ring
      rw [this, FiniteDesign.E_sub, FiniteDesign.E_const_mul, hmean _ (hY s), mul_zero,
        sub_zero]
    simp only [h1]
    have h2 : ∑ s, q s * D.E (fun ω => linEst a w (Y s) ω * linEst a Δ (Y s) ω)
        = D.E (linEst a Δ ν) := by
      unfold FiniteDesign.E
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases hp : D.p ω = 0
      · simp [hp]
      · have hΔe : ∀ s, linEst a Δ (Y s) ω = ∑ i, Δ ω i * Y s i (a ω) := fun s => rfl
        calc ∑ s, q s * (D.p ω * (linEst a w (Y s) ω * linEst a Δ (Y s) ω))
            = ∑ s, ∑ i, D.p ω * Δ ω i * (q s * Y s i (a ω) * linEst a w (Y s) ω) := by
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [hΔe, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by ring
          _ = ∑ i, D.p ω * Δ ω i * ∑ s, q s * Y s i (a ω) * linEst a w (Y s) ω := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
          _ = D.p ω * linEst a Δ ν ω := by
              rw [show linEst a Δ ν ω = ∑ i, Δ ω i * ν i (a ω) from rfl, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by rw [hkkt ω hp i]; ring
    rw [h2, hmean ν hν]
  unfold ivar
  have hsq : ∀ s, D.E (fun ω => (linEst a w' (Y s) ω - τ (Y s)) ^ 2)
      = D.E (fun ω => (linEst a w (Y s) ω - τ (Y s)) ^ 2)
        + 2 * D.E (fun ω => (linEst a w (Y s) ω - τ (Y s)) * linEst a Δ (Y s) ω)
        + D.E (fun ω => (linEst a Δ (Y s) ω) ^ 2) := by
    intro s
    have hw'e : ∀ ω, linEst a w' (Y s) ω = linEst a w (Y s) ω + linEst a Δ (Y s) ω := by
      intro ω
      rw [linEst_sub_weights a w' w]; ring
    rw [← FiniteDesign.E_const_mul, ← FiniteDesign.E_add, ← FiniteDesign.E_add]
    exact D.E_congr fun ω => by rw [hw'e ω]; ring
  simp only [hsq, mul_add, Finset.sum_add_distrib]
  have : ∑ s, q s * (2 * D.E (fun ω => (linEst a w (Y s) ω - τ (Y s)) * linEst a Δ (Y s) ω))
      = 2 * ∑ s, q s * D.E (fun ω => (linEst a w (Y s) ω - τ (Y s)) * linEst a Δ (Y s) ω) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
  rw [this, hcross]
  ring

/-- **Gauss–Markov criterion for the minimum integrated variance LUE.** Under the hypotheses of
`ivar_eq_add` and [a nonnegative weighting](hyp:hq), [`w` has integrated MSE no larger than any
other LUE `w'`](goal). -/
theorem ivar_le_of_kkt {M : (U → (U → Bool) → ℝ) → Prop} {τ : (U → (U → Bool) → ℝ) → ℝ}
    (q : S → ℝ) (hq : ∀ s, 0 ≤ q s) (Y : S → U → (U → Bool) → ℝ) (hY : ∀ s, M (Y s))
    {w w' : Ω → U → ℝ} (hw : IsLUE D a M τ w) (hw' : IsLUE D a M τ w')
    {ν : U → (U → Bool) → ℝ} (hν : M ν)
    (hkkt : ∀ ω, D.p ω ≠ 0 → ∀ i, ∑ s, q s * Y s i (a ω) * linEst a w (Y s) ω = ν i (a ω)) :
    ivar D a q Y τ w ≤ ivar D a q Y τ w' := by
  rw [ivar_eq_add D a q Y hY hw hw' hν hkkt]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun s _ => mul_nonneg (hq s) ?_)
  exact Finset.sum_nonneg fun ω _ => mul_nonneg (D.p_nonneg ω) (sq_nonneg _)

omit [Fintype Ω] in
/-- With [cross-unit second moments equal to zero](hyp:hunc) at an assignment, the cross moment
in the Gauss–Markov criterion is [the unit's own second moment times its weight](goal). -/
lemma crossMoment_of_uncorr (q : S → ℝ)
    (Y : S → U → (U → Bool) → ℝ) (w : Ω → U → ℝ) (ω : Ω)
    (hunc : ∀ i j, i ≠ j → ∑ s, q s * Y s i (a ω) * Y s j (a ω) = 0) (i : U) :
    ∑ s, q s * Y s i (a ω) * linEst a w (Y s) ω
      = w ω i * ∑ s, q s * Y s i (a ω) ^ 2 := by
  simp only [linEst, Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun s _ => by ring
  · intro j _ hj
    have := hunc i j (Ne.symm hj)
    calc ∑ s, q s * Y s i (a ω) * (w ω j * Y s j (a ω))
        = w ω j * ∑ s, q s * Y s i (a ω) * Y s j (a ω) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
      _ = 0 := by rw [this, mul_zero]
  · simp

end IVar

end ExperimentLib

/-! ### Deprecated names

These names were `export`ed here before JRN-696. They are `protected`, so a bare name inside
`namespace ExperimentLib` resolves to the canonical declaration when that is opened. -/

namespace ExperimentLib

@[deprecated (since := "2026-12-13")]
protected alias E_congr_supp := Statistics.DesignBased.E_congr_supp

end ExperimentLib
