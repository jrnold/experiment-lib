module

/-
The exact (non-asymptotic) results of Munro, Kuang and Wager, "Treatment Effects in Market
Equilibrium" (arXiv 2109.11647): interference through a market-clearing price.

Population market (§2.1). Treatment arms are `Bool` (`true` = treated). For an arm-indexed map
`f(w, p)` (expected net demand `z(w, p)` in a normed space `F`, or expected outcome `y(w, p)`)
the population map at treated share `π` is `mix f π p = π f(1, p) + (1 − π) f(0, p)`. Prices live
in a normed space `E` (`E = ℝ^J` in the paper), `p*_π` clears `z_π(p*_π) = 0`, and the policy value
is `value y p* π = y_π(p*_π)`. The derivatives `ξ_z`, `ξ_y` are `π`-mixtures of the per-arm
Fréchet derivatives (`mixCLM`); `ξ_z` is a continuous linear equivalence `E ≃L[ℝ] F`.

* `ade`, `adeZ`, `aie`: eq. (10), `τ*_ADE = y(1, p*) − y(0, p*)` and
  `τ*_AIE = −ξ_yᵀ ξ_z⁻¹ [z(1, p*) − z(0, p*)]`.
* `hasDerivAt_pstar_eq`: differentiating the clearing identity,
  `dp*/dπ = −ξ_z⁻¹ [z(1, p*) − z(0, p*)]`.
* `exists_hasDerivAt_pstar`: the implicit-function step (Assumption 3 with strict
  differentiability, Mathlib's `HasStrictFDerivAt.implicitFunctionOfProdDomain`): a locally
  unique clearing price with invertible `ξ_z` is differentiable in `π`.
* `hasDerivAt_value`, `hasDerivAt_value_of_unique`: Theorem 2 read as the population form of
  eq. (4), `V'(π) = τ*_ADE + τ*_AIE` (vector prices), assuming or deriving the differentiability
  of `p*`. `hasDerivAt_value_scalar`, `aie_scalar`: the one-good case,
  `τ*_AIE = −ξ_y [z(1, p*) − z(0, p*)] / ξ_z`.
* `aie_matrix`, `matrix_transpose_mulVec_gamma`: eq. (10) in coordinates for `J` goods, and the
  form `τ*_AIE = −γᵀ τ^z` with `γ = (ξ_zᵀ)⁻¹ ξ_y`, the population target of `γ̂` in eq. (19).
* `tot_not_identified`: the remark after eq. (2). Two markets agreeing near `p*_{1/2}` (net demand,
  outcomes, hence `p*`, `ξ_z`, `ξ_y`, `τ_ADE`, `τ_AIE` and `τ_MPE`) have total effects
  `V(1) − V(0)` equal to `1` and `5/4`.

Finite sample (eqs. (3)–(5), Proposition 9 without covariates). `expect π f` is the Bernoulli
design expectation `E_π[f(W)]` with the sample held fixed; potential outcomes `Y i w` allow
arbitrary interference.

* `hasDerivAt_expect_dir`, `hasDerivAt_expect_update`: Hu et al. (2022, Thm. 1), used in the proof
  of Proposition 9: `∂/∂π_k E_π[f(W)] = E_π[f(1; W_{−k}) − f(0; W_{−k})]`, and the derivative in
  any direction `v` is `∑ₖ vₖ` times these.
* `hasDerivAt_sampleValue`: eqs. (4)–(5), `τ_MPE = τ_ADE + τ_AIE` in the sample.

Proposition 6 (`sigmaD2_sub_sigmaBarD2`, `sigmaBarD2_le_sigmaD2`): `σ̄_D² ≤ σ_D²`, with the exact
gap `σ_D² − σ̄_D² = E[(a(1) − a(0))²]`, `a(1) = ε(1) − π Δ(1)`, `a(0) = ε(0) + (1 − π) Δ(0)`.

Equilibrium-stable targeting (§4.2) on a finite covariate space with weights `q`:
`policyMix_eq_add`, `policyMix_eq_base`, `stable_iff` (Proposition 12: with unique clearing
prices, `p*_ν = p*_π` iff `E[(ν − π) τ*,z_CADE] = 0`, and the objective is
`E[Y(0, p*_π)] + E[ν τ*_CADE]`), `threshold_optimal` (Theorem 13, sufficiency: a stable threshold
rule `ν = 1{τ*_CADE > cᵀ τ*,z_CADE}` maximizes `E[ν τ*_CADE]` among stable policies in `[0, 1]`),
and `stable_policy_optimal` (the two combined).

Discrepancies with the paper.

* Theorem 2 is stated in the paper as the limits `τ*_ADE = lim E[τ_ADE]`, `τ*_AIE = lim E[τ_AIE]`
  of finite-market quantities. Those limits are not formalized; what is proved is that the
  closed forms (10) sum to the derivative of the population value `π ↦ y_π(p*_π)`, which is the
  population version of `τ_MPE = τ_ADE + τ_AIE` and the content of the formulas.
* The derivative of `p*` needs `p*_π` in the interior of the price set and `ξ_z` invertible
  (Assumption 3), plus strict differentiability of `z(w, ·)` at `p*` (implied by the paper's
  `C²` Assumption 6.3). Uniqueness is only needed locally.
* In eq. (16) `W` is independent of `(ε, Δ)`; `sigmaD2` averages it out explicitly. The proof
  in App. B.4 uses AM–GM and Cauchy–Schwarz; the gap is in fact exactly `E[(a(1) − a(0))²]`.
* Proposition 9 is formalized without conditioning on `X_k = x` (the conditional version only
  averages the same identity over units with `X_k = x`).
* Proposition 12 and Theorem 13 use a finite covariate space and population moments at the
  limit price; the asymptotic equivalence and the existence part of Theorem 13 (Dantzig–Wald,
  which needs a non-atomic law) are not formalized, only the sufficiency of a stable threshold
  rule.

Not formalized: Theorem 1 (asymptotic linearity and CLT of `P_n`), the limit statements of
Theorems 2 and 10, Theorems 3–5, 7–8 and 11 (CLTs and consistency), Theorem 4, the
price-shifter IV asymptotics (eq. (21)), Proposition 18 and Lemmas 14–22 (empirical-process
arguments), Proposition 23 (sufficient conditions for Assumption 2).
-/
public import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

open Filter Topology

@[expose] public section

namespace ExperimentLib.MunroKuangWager

/-! ### The population market, Theorem 2 and eq. (4) -/

section Population

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The [`π`-mixture](goal) `π f(1, p) + (1 − π) f(0, p)` of an arm-indexed map
[`f`](hyp:f) (`true` = treated): the population net demand `z(p)` or outcome `y(p)` when a
[share `π`](hyp:π) of units is treated. -/
def mix {G : Type*} [AddCommGroup G] [Module ℝ G] (f : Bool → E → G) (π : ℝ) (p : E) : G :=
  π • f true p + (1 - π) • f false p

/-- The [`π`-mixture of the per-arm price derivatives](goal) [`D`](hyp:D) at
[share `π`](hyp:π): `ξ = π D(1) + (1 − π) D(0)`. -/
def mixCLM {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (D : Bool → E →L[ℝ] G) (π : ℝ) :
    E →L[ℝ] G :=
  π • D true + (1 - π) • D false

/-- The [policy value](goal) `V(π) = π y(1, p*_π) + (1 − π) y(0, p*_π)` for
[outcomes `y`](hyp:y) and [clearing prices `p*`](hyp:pstar). -/
def value (y : Bool → E → ℝ) (pstar : ℝ → E) (π : ℝ) : ℝ := mix y π (pstar π)

/-- The [direct effect](goal) `y(1, p) − y(0, p)` of [outcomes `y`](hyp:y) at
[price `p`](hyp:p) (eq. (10), first line, at `p = p*_π`). -/
def ade (y : Bool → E → ℝ) (p : E) : ℝ := y true p - y false p

/-- The [direct effect on net demand](goal) `τ^z = z(1, p) − z(0, p)` of
[net demand `z`](hyp:z) at [price `p`](hyp:p). -/
def adeZ (z : Bool → E → F) (p : E) : F := z true p - z false p

/-- The [indirect effect](goal) `−ξ_yᵀ ξ_z⁻¹ [z(1, p) − z(0, p)]` (eq. (10), second line) for
[outcome price gradient `ξ_y`](hyp:ξy), [invertible net-demand Jacobian `ξ_z`](hyp:ξz),
[net demand `z`](hyp:z) and [price `p`](hyp:p). -/
def aie (ξy : E →L[ℝ] ℝ) (ξz : E ≃L[ℝ] F) (z : Bool → E → F) (p : E) : ℝ :=
  -ξy (ξz.symm (adeZ z p))

variable {z : Bool → E → F} {y : Bool → E → ℝ} {Dz : Bool → E →L[ℝ] F} {Dy : Bool → E →L[ℝ] ℝ}
  {pstar : ℝ → E} {d : E} {π₀ : ℝ} {ξz : E ≃L[ℝ] F}

/-- [Chain rule for a mixture along a price path](goal): if [`p*` has derivative `d` at
`π₀`](hyp:hp) and [each arm `f(w, ·)` has derivative `D w` at `p*_π₀`](hyp:hf), then
`π ↦ f_π(p*_π)` has derivative `f(1, p*) − f(0, p*) + ξ d` with `ξ = π₀ D(1) + (1 − π₀) D(0)`. -/
theorem hasDerivAt_mix_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : Bool → E → G} {D : Bool → E →L[ℝ] G}
    (hp : HasDerivAt pstar d π₀) (hf : ∀ w, HasFDerivAt (f w) (D w) (pstar π₀)) :
    HasDerivAt (fun π => mix f π (pstar π))
      (f true (pstar π₀) - f false (pstar π₀) + mixCLM D π₀ d) π₀ := by
  have h1 : HasDerivAt (fun π => f true (pstar π)) (D true d) π₀ :=
    (hf true).comp_hasDerivAt π₀ hp
  have h0 : HasDerivAt (fun π => f false (pstar π)) (D false d) π₀ :=
    (hf false).comp_hasDerivAt π₀ hp
  have hπ' : HasDerivAt (fun π : ℝ => 1 - π) (-1) π₀ := by
    simpa using (hasDerivAt_id π₀).const_sub 1
  have := ((hasDerivAt_id π₀).smul h1).add (hπ'.smul h0)
  convert this using 1
  · funext π
    simp [mix]
  · simp [mixCLM]
    module

/-- **Price response (Theorem 2 proof step).** If the [clearing condition
`z_π(p*_π) = 0` holds near `π₀`](hyp:hclear), [`p*` has derivative `d` at `π₀`](hyp:hp),
[each arm's net demand has derivative `Dz w` at `p*_π₀`](hyp:hz) and [their mixture is the
invertible Jacobian `ξ_z`](hyp:hξ), then [`dp*/dπ = −ξ_z⁻¹ [z(1, p*) − z(0, p*)]`](goal). -/
theorem hasDerivAt_pstar_eq (hclear : ∀ᶠ π in 𝓝 π₀, mix z π (pstar π) = 0)
    (hp : HasDerivAt pstar d π₀) (hz : ∀ w, HasFDerivAt (z w) (Dz w) (pstar π₀))
    (hξ : mixCLM Dz π₀ = ξz) :
    d = -ξz.symm (adeZ z (pstar π₀)) := by
  have h0 : HasDerivAt (fun π => mix z π (pstar π)) 0 π₀ :=
    (hasDerivAt_const π₀ (0 : F)).congr_of_eventuallyEq hclear
  have h := (hasDerivAt_mix_comp hp hz).unique h0
  rw [hξ] at h
  have h2 : ξz d = -adeZ z (pstar π₀) := eq_neg_of_add_eq_zero_right h
  rw [← map_neg, ← h2, ContinuousLinearEquiv.symm_apply_apply]

/-- **Theorem 2 and eq. (4), population form.** Under the hypotheses of
`hasDerivAt_pstar_eq` and [each arm's outcome having price derivative `Dy w` at
`p*_π₀`](hyp:hy), [the policy value has derivative `τ_ADE + τ_AIE` at `π₀`](goal):
`V'(π₀) = y(1, p*) − y(0, p*) − ξ_yᵀ ξ_z⁻¹ [z(1, p*) − z(0, p*)]`, with
`ξ_y = π₀ ∇y(1, p*) + (1 − π₀) ∇y(0, p*)`. -/
theorem hasDerivAt_value (hclear : ∀ᶠ π in 𝓝 π₀, mix z π (pstar π) = 0)
    (hp : HasDerivAt pstar d π₀) (hz : ∀ w, HasFDerivAt (z w) (Dz w) (pstar π₀))
    (hξ : mixCLM Dz π₀ = ξz) (hy : ∀ w, HasFDerivAt (y w) (Dy w) (pstar π₀)) :
    HasDerivAt (value y pstar)
      (ade y (pstar π₀) + aie (mixCLM Dy π₀) ξz z (pstar π₀)) π₀ := by
  have hd := hasDerivAt_pstar_eq hclear hp hz hξ
  have := hasDerivAt_mix_comp hp hy
  rw [hd, map_neg] at this
  exact this

/-- **Implicit function step (Assumption 3).** If [each arm's net demand is strictly
differentiable at `p*_π₀`](hyp:hz) with [invertible mixed Jacobian `ξ_z`](hyp:hξ),
[`p*_π₀` clears the market](hyp:hclear₀), and [near `π₀`, `p*_π` is the only clearing price in a
neighbourhood `S` of `p*_π₀`](hyp:hS,huniq), then [`p*` is differentiable at `π₀`](goal). -/
theorem exists_hasDerivAt_pstar [CompleteSpace E] [CompleteSpace F] {S : Set E}
    (hz : ∀ w, HasStrictFDerivAt (z w) (Dz w) (pstar π₀)) (hξ : mixCLM Dz π₀ = ξz)
    (hclear₀ : mix z π₀ (pstar π₀) = 0) (hS : S ∈ 𝓝 (pstar π₀))
    (huniq : ∀ᶠ π in 𝓝 π₀, ∀ p ∈ S, mix z π p = 0 → p = pstar π) :
    ∃ d, HasDerivAt pstar d π₀ := by
  set u : ℝ × E := (π₀, pstar π₀)
  have hfst : HasStrictFDerivAt (fun v : ℝ × E => v.1) (ContinuousLinearMap.fst ℝ ℝ E) u :=
    hasStrictFDerivAt_fst
  have h1 : HasStrictFDerivAt (fun v : ℝ × E => z true v.2)
      ((Dz true).comp (ContinuousLinearMap.snd ℝ ℝ E)) u :=
    (hz true).comp u hasStrictFDerivAt_snd
  have h0 : HasStrictFDerivAt (fun v : ℝ × E => z false v.2)
      ((Dz false).comp (ContinuousLinearMap.snd ℝ ℝ E)) u :=
    (hz false).comp u hasStrictFDerivAt_snd
  have hΦ := (hfst.smul h1).add ((hfst.const_sub 1).smul h0)
  have hinv : (((π₀ • (Dz true).comp (ContinuousLinearMap.snd ℝ ℝ E) +
      (ContinuousLinearMap.fst ℝ ℝ E).smulRight (z true (pstar π₀))) +
      ((1 - π₀) • (Dz false).comp (ContinuousLinearMap.snd ℝ ℝ E) +
      (-ContinuousLinearMap.fst ℝ ℝ E).smulRight (z false (pstar π₀)))) ∘L
        ContinuousLinearMap.inr ℝ ℝ E).IsInvertible := by
    refine ⟨ξz, ?_⟩
    rw [← hξ]
    ext x
    simp [mixCLM]
  set φ := hΦ.implicitFunctionOfProdDomain hinv
  have hφ := hΦ.hasStrictFDerivAt_implicitFunctionOfProdDomain hinv
  have happ := hΦ.eventually_apply_implicitFunctionOfProdDomain hinv
  have htend := hΦ.tendsto_implicitFunctionOfProdDomain hinv
  have heq : φ =ᶠ[𝓝 π₀] pstar := by
    filter_upwards [happ, htend hS, huniq] with π hπ hπS hπu
    refine hπu _ hπS ?_
    simp only [mix] at hclear₀ ⊢
    have h' : π • z true (φ π) + (1 - π) • z false (φ π) =
        π₀ • z true (pstar π₀) + (1 - π₀) • z false (pstar π₀) := by simpa [u] using hπ
    rw [h', hclear₀]
  exact ⟨_, hφ.hasFDerivAt.hasDerivAt.congr_of_eventuallyEq heq.symm⟩

/-- **Theorem 2 and eq. (4), with the implicit function theorem.** If [each arm's net demand is
strictly differentiable at `p*_π₀`](hyp:hz) with [invertible mixed Jacobian `ξ_z`](hyp:hξ),
[`p*_π` clears the market near `π₀`](hyp:hclear) and is [locally the unique clearing
price](hyp:hS,huniq), and [each arm's outcome has price derivative `Dy w`](hyp:hy), then
[`V'(π₀) = τ_ADE + τ_AIE`](goal), with no differentiability assumed for `p*`. -/
theorem hasDerivAt_value_of_unique [CompleteSpace E] [CompleteSpace F] {S : Set E}
    (hz : ∀ w, HasStrictFDerivAt (z w) (Dz w) (pstar π₀)) (hξ : mixCLM Dz π₀ = ξz)
    (hclear : ∀ᶠ π in 𝓝 π₀, mix z π (pstar π) = 0) (hS : S ∈ 𝓝 (pstar π₀))
    (huniq : ∀ᶠ π in 𝓝 π₀, ∀ p ∈ S, mix z π p = 0 → p = pstar π)
    (hy : ∀ w, HasFDerivAt (y w) (Dy w) (pstar π₀)) :
    HasDerivAt (value y pstar)
      (ade y (pstar π₀) + aie (mixCLM Dy π₀) ξz z (pstar π₀)) π₀ := by
  obtain ⟨d, hd⟩ := exists_hasDerivAt_pstar hz hξ hclear.self_of_nhds hS huniq
  exact hasDerivAt_value hclear hd (fun w => (hz w).hasFDerivAt) hξ hy

end Population

/-! ### The scalar-price case (`J = 1`) -/

section Scalar

/-- [Multiplication by `a ≠ 0`](goal) as a continuous linear automorphism of `ℝ`
([`a ≠ 0`](hyp:ha)). -/
noncomputable def scalarEquiv (a : ℝ) (ha : a ≠ 0) : ℝ ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 a ha)

/-- [In one good, `τ_AIE = −ξ_y [z(1, p) − z(0, p)] / ξ_z`](goal), for [outcome slope
`ξ_y`](hyp:ξy) and [net-demand slope `ξ_z ≠ 0`](hyp:hξ). -/
theorem aie_scalar (ξy ξz : ℝ) (hξ : ξz ≠ 0) (z : Bool → ℝ → ℝ) (p : ℝ) :
    aie (ContinuousLinearMap.toSpanSingleton ℝ ξy) (scalarEquiv ξz hξ) z p =
      -(ξy * (z true p - z false p) / ξz) := by
  simp [aie, adeZ, scalarEquiv, ContinuousLinearEquiv.unitsEquivAut_apply_symm]
  ring

variable {z y : Bool → ℝ → ℝ} {dz dy : Bool → ℝ} {pstar : ℝ → ℝ} {d π₀ : ℝ}

/-- **Theorem 2 and eq. (4), one good.** If [the market clears near `π₀`](hyp:hclear),
[`p*` is differentiable at `π₀`](hyp:hp), [net demand](hyp:hz) and [outcomes](hyp:hy) in each arm
have price slopes `dz w`, `dy w` at `p* = p*_π₀`, and
[`ξ_z = π₀ dz(1) + (1 − π₀) dz(0) ≠ 0`](hyp:hξ),
then [`V'(π₀) = y(1, p*) − y(0, p*) − ξ_y [z(1, p*) − z(0, p*)] / ξ_z`](goal) with
`ξ_y = π₀ dy(1) + (1 − π₀) dy(0)`. -/
theorem hasDerivAt_value_scalar (hclear : ∀ᶠ π in 𝓝 π₀, mix z π (pstar π) = 0)
    (hp : HasDerivAt pstar d π₀) (hz : ∀ w, HasDerivAt (z w) (dz w) (pstar π₀))
    (hy : ∀ w, HasDerivAt (y w) (dy w) (pstar π₀))
    (hξ : π₀ * dz true + (1 - π₀) * dz false ≠ 0) :
    HasDerivAt (value y pstar)
      (y true (pstar π₀) - y false (pstar π₀) -
        (π₀ * dy true + (1 - π₀) * dy false) * (z true (pstar π₀) - z false (pstar π₀)) /
          (π₀ * dz true + (1 - π₀) * dz false)) π₀ := by
  have hmz : mixCLM (fun w => ContinuousLinearMap.toSpanSingleton ℝ (dz w)) π₀ =
      (scalarEquiv _ hξ : ℝ →L[ℝ] ℝ) := by
    ext
    simp [mixCLM, scalarEquiv]
  have hmy : mixCLM (fun w => ContinuousLinearMap.toSpanSingleton ℝ (dy w)) π₀ =
      ContinuousLinearMap.toSpanSingleton ℝ (π₀ * dy true + (1 - π₀) * dy false) := by
    ext
    simp [mixCLM]
  have h := hasDerivAt_value hclear hp (fun w => (hz w).hasFDerivAt) hmz
    (fun w => (hy w).hasFDerivAt)
  rw [hmy, aie_scalar] at h
  convert h using 1
  simp only [ade]
  ring

end Scalar

/-! ### Matrix form for `J` goods and the estimand of eq. (19) -/

section Matrix

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- [The automorphism `x ↦ M x`](goal) of `ℝⁿ` for a [matrix `M`](hyp:M) with
[invertible determinant](hyp:hM). -/
noncomputable def matrixEquiv (M : Matrix n n ℝ) (hM : IsUnit M.det) : (n → ℝ) ≃L[ℝ] (n → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => M *ᵥ x
      invFun := fun x => M⁻¹ *ᵥ x
      map_add' := Matrix.mulVec_add M
      map_smul' := fun c x => Matrix.mulVec_smul M c x
      left_inv := fun x => by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM]
      right_inv := fun x => by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM] }

@[simp] theorem matrixEquiv_apply (M : Matrix n n ℝ) (hM : IsUnit M.det) (x : n → ℝ) :
    matrixEquiv M hM x = M *ᵥ x := rfl

@[simp] theorem matrixEquiv_symm_apply (M : Matrix n n ℝ) (hM : IsUnit M.det) (x : n → ℝ) :
    (matrixEquiv M hM).symm x = M⁻¹ *ᵥ x := rfl

/-- **Eq. (10) in coordinates and the target of eq. (19).** With [`ξ_y` the gradient `g`](hyp:hg)
and the [Jacobian matrix `M = ξ_z`](hyp:hM),
[`τ_AIE = −gᵀ M⁻¹ τ^z = −γᵀ τ^z`](goal) where `γ = (Mᵀ)⁻¹ g` is the population value of the
IV coefficient `γ̂ = (UᵀZ)⁻¹ UᵀY` (it solves `Mᵀ γ = g`, `matrix_transpose_mulVec_gamma`). -/
theorem aie_matrix (M : Matrix n n ℝ) (hM : IsUnit M.det) (ξy : (n → ℝ) →L[ℝ] ℝ) (g : n → ℝ)
    (hg : ∀ x, ξy x = g ⬝ᵥ x) (z : Bool → (n → ℝ) → (n → ℝ)) (p : n → ℝ) :
    aie ξy (matrixEquiv M hM) z p = -(g ⬝ᵥ (M⁻¹ *ᵥ adeZ z p)) ∧
      aie ξy (matrixEquiv M hM) z p = -((Mᵀ⁻¹ *ᵥ g) ⬝ᵥ adeZ z p) := by
  refine ⟨by simp [aie, hg], ?_⟩
  simp only [aie, hg, matrixEquiv_symm_apply, Matrix.dotProduct_mulVec,
    ← Matrix.transpose_nonsing_inv, Matrix.mulVec_transpose]

/-- [`γ = (Mᵀ)⁻¹ g` solves `Mᵀ γ = g`](goal) for [invertible `M`](hyp:hM). -/
theorem matrix_transpose_mulVec_gamma (M : Matrix n n ℝ) (hM : IsUnit M.det) (g : n → ℝ) :
    Mᵀ *ᵥ (Mᵀ⁻¹ *ᵥ g) = g := by
  have : IsUnit Mᵀ.det := by rwa [Matrix.det_transpose]
  simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ this]

end Matrix

/-! ### `τ_TOT` is not identified from local behaviour (remark after eq. (2)) -/

section TotalEffect

/-- [Net demand `z(w, p) = 𝟙{w} − p`](goal): the clearing price is `p*_π = π`. -/
def totZ : Bool → ℝ → ℝ := fun w p => (if w then 1 else 0) - p

/-- [Outcome `y(w, p) = p`](goal) in the first market. -/
def totYA : Bool → ℝ → ℝ := fun _ p => p

/-- [Outcome `y(w, p) = p + max(p − 3/4, 0)`](goal) in the second market: equal to `totYA`
for every price below `3/4`. -/
noncomputable def totYB : Bool → ℝ → ℝ := fun _ p => p + max (p - 3 / 4) 0

/-- **Remark after eq. (2) (`τ_TOT` is not identified).** Two markets with [the same net demand,
whose unique clearing price is `p*_π = π`](goal), whose [outcome functions agree on a
neighbourhood of `p*_{1/2} = 1/2`](goal) (so every local quantity at `π = 1/2`, including
`p*`, `ξ_z`, `ξ_y`, `τ_ADE`, `τ_AIE`, agrees), and whose [policy values agree near
`π = 1/2`](goal) (so `τ_MPE` agrees), yet [the total effects `V(1) − V(0)` are `1` and
`5/4`](goal). -/
theorem tot_not_identified :
    (∀ π p : ℝ, mix totZ π p = 0 ↔ p = π) ∧
    (∀ w, totYA w =ᶠ[𝓝 (1 / 2)] totYB w) ∧
    value totYA id =ᶠ[𝓝 (1 / 2)] value totYB id ∧
    value totYA id 1 - value totYA id 0 = 1 ∧
    value totYB id 1 - value totYB id 0 = 5 / 4 := by
  have hnhds : Set.Iio (3 / 4 : ℝ) ∈ 𝓝 (1 / 2 : ℝ) := Iio_mem_nhds (by norm_num)
  refine ⟨fun π p => ?_, fun w => ?_, ?_, ?_, ?_⟩
  · simp only [mix, totZ, smul_eq_mul, ite_true, Bool.false_eq_true, ite_false]
    constructor
    · intro h
      linear_combination -h
    · rintro rfl
      ring
  · filter_upwards [hnhds] with p hp
    simp only [totYA, totYB, Set.mem_Iio] at hp ⊢
    rw [max_eq_right (by linarith)]
    ring
  · filter_upwards [hnhds] with π hπ
    simp only [value, mix, totYA, totYB, id, smul_eq_mul, Set.mem_Iio] at hπ ⊢
    rw [max_eq_right (by linarith)]
    ring
  · simp [value, mix, totYA]
  · simp only [value, mix, totYB, id, smul_eq_mul]
    norm_num

end TotalEffect

/-! ### Finite-sample marginal policy effect, eq. (5) and Proposition 9 -/

section FiniteSample

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The [Bernoulli assignment probability](goal) `∏ᵢ πᵢ^{wᵢ} (1 − πᵢ)^{1−wᵢ}` of
[assignment `w`](hyp:w) under [probabilities `π`](hyp:π). -/
def assignProb (π : ι → ℝ) (w : ι → Bool) : ℝ := ∏ i, if w i then π i else 1 - π i

/-- The [design expectation `E_π[f(W)]`](goal) of [`f`](hyp:f) over Bernoulli assignment with
[probabilities `π`](hyp:π), holding the sample fixed. -/
def expect (π : ι → ℝ) (f : (ι → Bool) → ℝ) : ℝ := ∑ w, assignProb π w * f w

/-- The [effect of switching unit `k` on](goal): `f(w_k = 1; w_{−k}) − f(w_k = 0; w_{−k})` for
[`f`](hyp:f), [unit `k`](hyp:k), [assignment `w`](hyp:w). -/
def flipEffect (f : (ι → Bool) → ℝ) (k : ι) (w : ι → Bool) : ℝ :=
  f (Function.update w k true) - f (Function.update w k false)

omit [Fintype ι] in
private theorem update_funSplitAt_symm (k : ι) (b c : Bool) (r : {j // j ≠ k} → Bool) :
    Function.update ((Equiv.funSplitAt k Bool).symm (b, r)) k c =
      (Equiv.funSplitAt k Bool).symm (c, r) := by
  ext j
  by_cases h : j = k
  · subst h; simp [Equiv.funSplitAt, Equiv.piSplitAt]
  · simp [Equiv.funSplitAt, Equiv.piSplitAt, Function.update, h]

private theorem sum_split (k : ι) (g : (ι → Bool) → ℝ) :
    ∑ w, g w = ∑ r : {j // j ≠ k} → Bool,
      (g ((Equiv.funSplitAt k Bool).symm (true, r)) +
        g ((Equiv.funSplitAt k Bool).symm (false, r))) := by
  rw [← (Equiv.funSplitAt k Bool).symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
    Finset.sum_add_distrib]

private theorem prod_erase_split (π : ι → ℝ) (k : ι) (b : Bool) (r : {j // j ≠ k} → Bool) :
    ∏ j ∈ Finset.univ.erase k,
        (if (Equiv.funSplitAt k Bool).symm (b, r) j then π j else 1 - π j) =
      ∏ j : {j // j ≠ k}, (if r j then π j else 1 - π j) := by
  rw [Finset.prod_subtype (Finset.univ.erase k) (p := fun j => j ≠ k) (by simp)]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [Equiv.funSplitAt, Equiv.piSplitAt, j.2]

private theorem assignProb_split (π : ι → ℝ) (k : ι) (b : Bool) (r : {j // j ≠ k} → Bool) :
    assignProb π ((Equiv.funSplitAt k Bool).symm (b, r)) =
      (if b then π k else 1 - π k) * ∏ j : {j // j ≠ k}, (if r j then π j else 1 - π j) := by
  rw [assignProb, Fintype.prod_eq_mul_prod_subtype_ne _ k]
  congr 1
  · simp [Equiv.funSplitAt, Equiv.piSplitAt]
  · refine Finset.prod_congr rfl fun j _ => ?_
    simp [Equiv.funSplitAt, Equiv.piSplitAt, j.2]

/-- [The `k`-th partial-derivative sum equals the expected switching effect](goal): summing
`f(w)` against `∏_{j ≠ k} P_j(w_j)` with sign `+` when `w_k = 1` and `−` when `w_k = 0` gives
`E_π[f(1; W_{−k}) − f(0; W_{−k})]`. -/
theorem sum_prodErase_sign (π : ι → ℝ) (k : ι) (f : (ι → Bool) → ℝ) :
    ∑ w, (∏ j ∈ Finset.univ.erase k, (if w j then π j else 1 - π j)) *
        ((if w k then 1 else -1) * f w) = expect π (flipEffect f k) := by
  rw [expect, sum_split k, sum_split k]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [prod_erase_split, assignProb_split, flipEffect, update_funSplitAt_symm]
  simp [Equiv.funSplitAt, Equiv.piSplitAt]
  ring

/-- **Directional derivative of the design expectation (Hu et al. 2022, Thm. 1 proof).** For
[any `f`](hyp:f), [base probabilities `π`](hyp:π) and [direction `v`](hyp:v),
[`d/dε E_{π+εv}[f(W)] at ε = 0 equals ∑ₖ vₖ E_π[f(1; W_{−k}) − f(0; W_{−k})]`](goal).
No assumption on interference is needed. -/
theorem hasDerivAt_expect_dir (π v : ι → ℝ) (f : (ι → Bool) → ℝ) :
    HasDerivAt (fun ε : ℝ => expect (π + ε • v) f)
      (∑ k, v k * expect π (flipEffect f k)) 0 := by
  have hfac : ∀ w : ι → Bool, ∀ i ∈ (Finset.univ : Finset ι),
      HasDerivAt (fun ε : ℝ => if w i then (π + ε • v) i else 1 - (π + ε • v) i)
        ((if w i then 1 else -1) * v i) 0 := by
    intro w i _
    have hl : HasDerivAt (fun ε : ℝ => π i + ε * v i) (v i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (π i)
    cases w i
    · simpa using (hl.const_sub 1)
    · simpa using hl
  have hw : ∀ w : ι → Bool, HasDerivAt (fun ε : ℝ => assignProb (π + ε • v) w * f w)
      ((∑ i, (∏ j ∈ Finset.univ.erase i, (if w j then π j else 1 - π j)) •
        ((if w i then 1 else -1) * v i)) * f w) 0 := by
    intro w
    have := (HasDerivAt.fun_finsetProd (hfac w)).mul_const (f w)
    simpa [assignProb] using this
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun w _ => hw w)
  simp only [expect]
  convert hsum using 1
  simp_rw [smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := sum_prodErase_sign π k f
  rw [expect] at h
  rw [← h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  ring

/-- **Hu et al. (2022), Thm. 1.** [The partial derivative of `E_π[f(W)]` in `π_k`](goal) is
[the expected effect of switching unit `k`](goal), for [any `f`](hyp:f). -/
theorem hasDerivAt_expect_update (π : ι → ℝ) (k : ι) (f : (ι → Bool) → ℝ) :
    HasDerivAt (fun t : ℝ => expect (Function.update π k t) f)
      (expect π (flipEffect f k)) (π k) := by
  have hd := hasDerivAt_expect_dir π (Pi.single k (1 : ℝ)) f
  have hs : HasDerivAt (fun t : ℝ => t - π k) 1 (π k) := by
    simpa using (hasDerivAt_id (π k)).sub_const (π k)
  have hd' : HasDerivAt (fun ε : ℝ => expect (π + ε • (Pi.single k (1 : ℝ) : ι → ℝ)) f)
      (∑ j, (Pi.single k (1 : ℝ) : ι → ℝ) j * expect π (flipEffect f j)) (π k - π k) := by
    rw [sub_self]; exact hd
  have hc := HasDerivAt.comp (h := fun t : ℝ => t - π k) (π k) hd' hs
  convert hc using 1
  · funext t
    simp only [Function.comp_apply]
    congr 1
    ext j
    by_cases h : j = k
    · subst h; simp
    · simp [Function.update, h]
  · simp [Pi.single_apply]

/-- The [sample policy value](goal) `V_n(π) = E_π[(1/n) ∑ᵢ Yᵢ(W)]` (eq. (3)) for
[potential outcomes `Y i w`](hyp:Y) of unit `i` under the full assignment `w`. -/
noncomputable def sampleValue (Y : ι → (ι → Bool) → ℝ) (π : ι → ℝ) : ℝ :=
  expect π (fun w => (Fintype.card ι : ℝ)⁻¹ * ∑ i, Y i w)

/-- The [sample average direct effect](goal) `τ_ADE` of eq. (5) for
[potential outcomes `Y`](hyp:Y) and [probabilities `π`](hyp:π). -/
noncomputable def sampleADE (Y : ι → (ι → Bool) → ℝ) (π : ι → ℝ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i, expect π (flipEffect (Y i) i)

/-- The [sample average indirect effect](goal) `τ_AIE` of eq. (5) for
[potential outcomes `Y`](hyp:Y) and [probabilities `π`](hyp:π). -/
noncomputable def sampleAIE (Y : ι → (ι → Bool) → ℝ) (π : ι → ℝ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i, ∑ j ∈ Finset.univ.erase i, expect π (flipEffect (Y j) i)

/-- [The design expectation is additive](goal) over a [finite sum](hyp:s) of
[functions `g`](hyp:g). -/
theorem expect_sum (π : ι → ℝ) {κ : Type*} (s : Finset κ) (g : κ → (ι → Bool) → ℝ) :
    expect π (fun w => ∑ i ∈ s, g i w) = ∑ i ∈ s, expect π (g i) := by
  simp only [expect, Finset.mul_sum]
  exact Finset.sum_comm

/-- **Eq. (4)–(5) (Hu et al. 2022).** For [arbitrary potential outcomes
`Y i w`](hyp:Y) (any interference pattern) and [probabilities `π`](hyp:π),
[`τ_MPE = d/dε V_n(π + ε 1)|_{ε=0} = τ_ADE + τ_AIE`](goal). -/
theorem hasDerivAt_sampleValue (Y : ι → (ι → Bool) → ℝ) (π : ι → ℝ) :
    HasDerivAt (fun ε : ℝ => sampleValue Y (fun i => π i + ε))
      (sampleADE Y π + sampleAIE Y π) 0 := by
  have h := hasDerivAt_expect_dir π 1 (fun w => (Fintype.card ι : ℝ)⁻¹ * ∑ i, Y i w)
  convert h using 1
  · funext ε
    simp only [sampleValue]
    congr 1
    ext i
    simp
  · have hflip : ∀ k, flipEffect (fun w => (Fintype.card ι : ℝ)⁻¹ * ∑ i, Y i w) k =
        fun w => (Fintype.card ι : ℝ)⁻¹ * ∑ i, flipEffect (Y i) k w := by
      intro k
      funext w
      simp [flipEffect, Finset.sum_sub_distrib, mul_sub]
    have hlin : ∀ (c : ℝ) (g : (ι → Bool) → ℝ), expect π (fun w => c * g w) = c * expect π g := by
      intro c g
      simp only [expect, Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ => by ring
    simp only [Pi.one_apply, one_mul, hflip, hlin, expect_sum, sampleADE, sampleAIE, ← mul_add,
      ← Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    exact Finset.add_sum_erase _ (fun i => expect π (flipEffect (Y i) k)) (Finset.mem_univ k)

end FiniteSample

/-! ### Proposition 6: the Neyman-type variance bound -/

section Variance

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The [asymptotic variance `σ_D²` of eq. (16)](goal), with `W ~ Bernoulli(π)` independent of
the unit's draw averaged out explicitly:
`π E[(ε(1)/π − Δ(1))²] + (1 − π) E[(−ε(0)/(1 − π) − Δ(0))²]`, for [the law `μ`](hyp:μ),
[`π`](hyp:π), [residuals `ε(1)`, `ε(0)`](hyp:ε1,ε0) and [price terms `Δ(1, p*)`,
`Δ(0, p*)`](hyp:Δ1,Δ0). -/
noncomputable def sigmaD2 (μ : Measure Ω) (π : ℝ) (ε1 ε0 Δ1 Δ0 : Ω → ℝ) : ℝ :=
  π * ∫ ω, (ε1 ω / π - Δ1 ω) ^ 2 ∂μ + (1 - π) * ∫ ω, (-(ε0 ω / (1 - π)) - Δ0 ω) ^ 2 ∂μ

/-- The [asymptotic variance `σ̄_D²` of eq. (18)](goal):
`π (1 − π) E[(ε(1)/π + ε(0)/(1 − π) − (Δ(1) − Δ(0)))²]`. -/
noncomputable def sigmaBarD2 (μ : Measure Ω) (π : ℝ) (ε1 ε0 Δ1 Δ0 : Ω → ℝ) : ℝ :=
  π * (1 - π) * ∫ ω, (ε1 ω / π + ε0 ω / (1 - π) - (Δ1 ω - Δ0 ω)) ^ 2 ∂μ

variable {μ : Measure Ω} {π : ℝ} {ε1 ε0 Δ1 Δ0 : Ω → ℝ}

/-- **Proposition 6, exact gap.** For [`0 < π < 1`](hyp:hπ0,hπ1) and [square-integrable
`ε(1)`, `ε(0)`, `Δ(1)`, `Δ(0)`](hyp:h1,h0,hΔ1,hΔ0), [`σ_D² − σ̄_D² = E[(a(1) − a(0))²]`](goal)
with `a(1) = ε(1) − π Δ(1)` and `a(0) = ε(0) + (1 − π) Δ(0)`. -/
theorem sigmaD2_sub_sigmaBarD2 (hπ0 : 0 < π) (hπ1 : π < 1) (h1 : MemLp ε1 2 μ)
    (h0 : MemLp ε0 2 μ) (hΔ1 : MemLp Δ1 2 μ) (hΔ0 : MemLp Δ0 2 μ) :
    sigmaD2 μ π ε1 ε0 Δ1 Δ0 - sigmaBarD2 μ π ε1 ε0 Δ1 Δ0 =
      ∫ ω, ((ε1 ω - π * Δ1 ω) - (ε0 ω + (1 - π) * Δ0 ω)) ^ 2 ∂μ := by
  have hπ1' : (1 - π) ≠ 0 := by linarith
  have hA : Integrable (fun ω => (ε1 ω / π - Δ1 ω) ^ 2) μ := by
    have := ((h1.const_mul π⁻¹).sub hΔ1).integrable_sq
    refine this.congr (ae_of_all _ fun ω => ?_)
    simp [div_eq_inv_mul]
  have hB : Integrable (fun ω => (-(ε0 ω / (1 - π)) - Δ0 ω) ^ 2) μ := by
    have := (((h0.const_mul (1 - π)⁻¹).neg).sub hΔ0).integrable_sq
    refine this.congr (ae_of_all _ fun ω => ?_)
    simp [div_eq_inv_mul]
  have hC : Integrable (fun ω => (ε1 ω / π + ε0 ω / (1 - π) - (Δ1 ω - Δ0 ω)) ^ 2) μ := by
    have := (((h1.const_mul π⁻¹).add (h0.const_mul (1 - π)⁻¹)).sub (hΔ1.sub hΔ0)).integrable_sq
    refine this.congr (ae_of_all _ fun ω => ?_)
    simp [div_eq_inv_mul]
  rw [sigmaD2, sigmaBarD2, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hA.const_mul _) (hB.const_mul _)]
  have hAB : Integrable (fun ω => π * (ε1 ω / π - Δ1 ω) ^ 2 +
      (1 - π) * (-(ε0 ω / (1 - π)) - Δ0 ω) ^ 2) μ := (hA.const_mul _).add (hB.const_mul _)
  rw [← integral_sub hAB (hC.const_mul _)]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  field_simp
  ring

/-- **Proposition 6.** Under the hypotheses of `sigmaD2_sub_sigmaBarD2`,
[`σ̄_D² ≤ σ_D²`](goal). -/
theorem sigmaBarD2_le_sigmaD2 (hπ0 : 0 < π) (hπ1 : π < 1) (h1 : MemLp ε1 2 μ)
    (h0 : MemLp ε0 2 μ) (hΔ1 : MemLp Δ1 2 μ) (hΔ0 : MemLp Δ0 2 μ) :
    sigmaBarD2 μ π ε1 ε0 Δ1 Δ0 ≤ sigmaD2 μ π ε1 ε0 Δ1 Δ0 := by
  have h := sigmaD2_sub_sigmaBarD2 hπ0 hπ1 h1 h0 hΔ1 hΔ0
  have : 0 ≤ ∫ ω, ((ε1 ω - π * Δ1 ω) - (ε0 ω + (1 - π) * Δ0 ω)) ^ 2 ∂μ :=
    integral_nonneg fun ω => sq_nonneg _
  linarith

end Variance

/-! ### Proposition 12 and Theorem 13: equilibrium-stable targeting -/

section Targeting

variable {X P G : Type*} [Fintype X] [AddCommGroup G] [Module ℝ G]

/-- The [population mean under a targeting policy](goal)
`E[ν(X) f(1, p, X) + (1 − ν(X)) f(0, p, X)] = ∑ₓ q(x) (ν(x) f(1, p, x) + (1 − ν(x)) f(0, p, x))`
for a [covariate distribution `q`](hyp:q) on a finite covariate space, [conditional means
`f(w, p, x)`](hyp:f), [policy `ν`](hyp:ν) and [price `p`](hyp:p). -/
def policyMix (q : X → ℝ) (f : Bool → P → X → G) (ν : X → ℝ) (p : P) : G :=
  ∑ x, q x • (ν x • f true p x + (1 - ν x) • f false p x)

/-- The [conditional direct effect](goal) `f(1, p, x) − f(0, p, x)` (`τ*_CADE(x)` for outcomes,
`τ*,z_CADE(x)` for net demand, eqs. (29)–(30)) of [`f`](hyp:f) at [price `p`](hyp:p). -/
def cade (f : Bool → P → X → G) (p : P) (x : X) : G := f true p x - f false p x

/-- [Changing the policy from `π` to `ν` shifts the mean by `E[(ν − π) τ_CADE]`](goal) at
any [price `p`](hyp:p). -/
theorem policyMix_eq_add (q : X → ℝ) (f : Bool → P → X → G) (ν π : X → ℝ) (p : P) :
    policyMix q f ν p = policyMix q f π p + ∑ x, (q x * (ν x - π x)) • cade f p x := by
  rw [policyMix, policyMix, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [cade]
  module

/-- [The mean under `ν` is the control mean plus `E[ν τ_CADE]`](goal) (the objective in the
proof of Proposition 12). -/
theorem policyMix_eq_base (q : X → ℝ) (f : Bool → P → X → G) (ν : X → ℝ) (p : P) :
    policyMix q f ν p = ∑ x, q x • f false p x + ∑ x, (q x * ν x) • cade f p x := by
  rw [policyMix, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [cade]
  module

/-- **Proposition 12, constraint.** If [`p₀` clears the market under `π`](hyp:hπ) and
[`pν` is the unique clearing price under `ν`](hyp:hν,huniq), then [`ν` is equilibrium-stable,
`pν = p₀`, iff `E[(ν(X) − π(X)) τ*,z_CADE(X)] = 0`](goal). -/
theorem stable_iff {q : X → ℝ} {z : Bool → P → X → G} {ν π : X → ℝ} {p₀ pν : P}
    (hπ : policyMix q z π p₀ = 0) (hν : policyMix q z ν pν = 0)
    (huniq : ∀ p, policyMix q z ν p = 0 → p = pν) :
    pν = p₀ ↔ ∑ x, (q x * (ν x - π x)) • cade z p₀ x = 0 := by
  constructor
  · rintro rfl
    have h := policyMix_eq_add q z ν π pν
    rw [hν, hπ, zero_add] at h
    exact h.symm
  · intro h
    have h' := policyMix_eq_add q z ν π p₀
    rw [hπ, h, add_zero] at h'
    exact (huniq p₀ h').symm

/-- **Theorem 13, sufficiency (Dantzig–Wald).** Let [`q ≥ 0`](hyp:hq), let [`ν` be a policy
in `[0, 1]`](hyp:hν), let `ν` and `ν'` [both satisfy the stability constraint
`E[(· − π) τ^z] = 0`](hyp:hfeas,hfeas'), and let `ν'` be a [threshold rule for a shadow price
`c`: `ν' = 1` where `τ > c(τ^z)`](hyp:hpos) and [`ν' = 0` where `τ < c(τ^z)`](hyp:hneg). Then
[`E[ν τ] ≤ E[ν' τ]`](goal). -/
theorem threshold_optimal (c : G →ₗ[ℝ] ℝ) {q : X → ℝ} (hq : ∀ x, 0 ≤ q x) {τ : X → ℝ}
    {τz : X → G} {π ν ν' : X → ℝ} (hν : ∀ x, 0 ≤ ν x ∧ ν x ≤ 1)
    (hfeas : ∑ x, (q x * (ν x - π x)) • τz x = 0)
    (hfeas' : ∑ x, (q x * (ν' x - π x)) • τz x = 0)
    (hpos : ∀ x, c (τz x) < τ x → ν' x = 1) (hneg : ∀ x, τ x < c (τz x) → ν' x = 0) :
    ∑ x, q x * ν x * τ x ≤ ∑ x, q x * ν' x * τ x := by
  have hdiff : ∑ x, (q x * (ν' x - ν x)) • τz x = 0 := by
    have : ∑ x, (q x * (ν' x - ν x)) • τz x =
        ∑ x, (q x * (ν' x - π x)) • τz x - ∑ x, (q x * (ν x - π x)) • τz x := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      module
    rw [this, hfeas, hfeas', sub_zero]
  have hc : ∑ x, q x * (ν' x - ν x) * c (τz x) = 0 := by
    have := congrArg c hdiff
    simpa [map_sum, map_smul, mul_assoc] using this
  have e : ∑ x, q x * ν' x * τ x - ∑ x, q x * ν x * τ x =
      ∑ x, q x * (ν' x - ν x) * (τ x - c (τz x)) + ∑ x, q x * (ν' x - ν x) * c (τz x) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  have hnn : 0 ≤ ∑ x, q x * (ν' x - ν x) * (τ x - c (τz x)) := by
    refine Finset.sum_nonneg fun x _ => ?_
    rcases lt_trichotomy (c (τz x)) (τ x) with h | h | h
    · rw [hpos x h]
      exact mul_nonneg (mul_nonneg (hq x) (by linarith [(hν x).2])) (by linarith)
    · rw [h, sub_self, mul_zero]
    · rw [hneg x h]
      have : q x * (0 - ν x) * (τ x - c (τz x)) = q x * ν x * (c (τz x) - τ x) := by ring
      rw [this]
      exact mul_nonneg (mul_nonneg (hq x) (hν x).1) (by linarith)
  linarith

/-- **Proposition 12 with Theorem 13.** Let [`p*_ν` clear the market for every
policy](hyp:hclear) and be [the unique clearing price](hyp:huniq), let [`q ≥ 0`](hyp:hq), and let
`ν'` be [equilibrium-stable](hyp:hstab') and [a threshold rule for a shadow price
`c`](hyp:hpos,hneg) with `τ = τ*_CADE(·)` and `τ^z = τ*,z_CADE(·)` at `p*_π`. Then
[every equilibrium-stable policy `ν ∈ [0, 1]`](hyp:hν,hstab) has [mean outcome no larger
than `ν'`](goal): `E[ν Y(1, p*_ν) + (1 − ν) Y(0, p*_ν)] ≤ E[ν' Y(1, p*_ν') + …]`. -/
theorem stable_policy_optimal (c : G →ₗ[ℝ] ℝ) {q : X → ℝ} (hq : ∀ x, 0 ≤ q x)
    {z : Bool → P → X → G} {y : Bool → P → X → ℝ} {pstar : (X → ℝ) → P} {π ν ν' : X → ℝ}
    (hclear : ∀ ν, policyMix q z ν (pstar ν) = 0)
    (huniq : ∀ ν p, policyMix q z ν p = 0 → p = pstar ν)
    (hν : ∀ x, 0 ≤ ν x ∧ ν x ≤ 1) (hstab : pstar ν = pstar π) (hstab' : pstar ν' = pstar π)
    (hpos : ∀ x, c (cade z (pstar π) x) < cade y (pstar π) x → ν' x = 1)
    (hneg : ∀ x, cade y (pstar π) x < c (cade z (pstar π) x) → ν' x = 0) :
    policyMix q y ν (pstar ν) ≤ policyMix q y ν' (pstar ν') := by
  have hf := (stable_iff (hclear π) (hclear ν) (huniq ν)).1 hstab
  have hf' := (stable_iff (hclear π) (hclear ν') (huniq ν')).1 hstab'
  rw [hstab, hstab', policyMix_eq_base, policyMix_eq_base]
  simp only [smul_eq_mul, add_le_add_iff_left]
  exact threshold_optimal c hq hν hf hf' hpos hneg

end Targeting

end ExperimentLib.MunroKuangWager
