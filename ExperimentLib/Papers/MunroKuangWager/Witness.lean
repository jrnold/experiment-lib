module

/-
Witnesses for `ExperimentLib.MunroKuangWager`.

* `witness_pstar`, `witness_decomposition`, `witness_value`: a one-good market with linear net
  demand `z(1, p) = 1 − p`, `z(0, p) = −p` (so `p*_π = π`) and outcomes `y(1, p) = 1 + 2p`,
  `y(0, p) = p`. Every hypothesis of `exists_hasDerivAt_pstar` (the implicit-function step) and
  of `hasDerivAt_value_scalar` (Theorem 2 / eq. (4)) is discharged at `π = 1/2`, where
  `τ_ADE = 3/2` and `τ_AIE = 3/2 ≠ 0`; the value `V(π) = 2π + π²` has `V'(1/2) = 3` computed
  directly. `witness_aie` evaluates the coordinate-free `aie` on the same market.
* `witness_sample`: two units whose outcome is the number of treated units. Then `τ_ADE = 1`,
  `τ_AIE = 1` and `τ_MPE = 2` (eq. (5)).
* `witness_variance_gap`: a one-point law with `π = 1/2`, `ε(1) = 1`, `ε(0) = Δ = 0`, where
  `σ_D² − σ̄_D² = 1 > 0`, so Proposition 6 can be strict.
* `witness_targeting`: two covariate cells with weight `1/2`, `τ^z = (1, 2)`, `τ = (1, 1)`,
  `π = (1/2, 1/2)`, and shadow price `c = 1/2`. The threshold rule `ν' = (1, 1/4)` is
  equilibrium-stable, every hypothesis of `stable_policy_optimal` is discharged, and `ν'` raises
  the mean outcome from `1/2` (under `π`) to `5/8`.
-/
public import ExperimentLib.Papers.MunroKuangWager.MarketEquilibrium
public import Mathlib.Algebra.BigOperators.Pi

open Filter Topology ExperimentLib.MunroKuangWager

@[expose] public section

namespace ExperimentLib.MunroKuangWager.Witness

/-! ### A linear one-good market -/

/-- [Net demand `z(1, p) = 1 − p`, `z(0, p) = −p`](goal). -/
def wz : Bool → ℝ → ℝ := fun w p => (if w then 1 else 0) - p

/-- [Outcomes `y(1, p) = 1 + 2p`, `y(0, p) = p`](goal). -/
def wy : Bool → ℝ → ℝ := fun w p => if w then 1 + 2 * p else p

/-- [The clearing price `p*_π = π`](goal). -/
def wpstar : ℝ → ℝ := id

/-- [`p*_π = π` is the unique clearing price](goal) for every `π`. -/
theorem wz_clear_iff (π p : ℝ) : mix wz π p = 0 ↔ p = wpstar π := by
  simp only [mix, wz, wpstar, id, smul_eq_mul, ite_true, Bool.false_eq_true, ite_false]
  constructor
  · intro h
    linear_combination -h
  · rintro rfl
    ring

/-- [The implicit-function step applies](goal): every hypothesis of
`exists_hasDerivAt_pstar` holds at `π = 1/2` with `ξ_z = −1` and `S = ℝ`. -/
theorem witness_pstar : ∃ d, HasDerivAt wpstar d (1 / 2) := by
  have hne : (-1 : ℝ) ≠ 0 := by norm_num
  refine exists_hasDerivAt_pstar (z := wz)
    (Dz := fun _ => ContinuousLinearMap.toSpanSingleton ℝ (-1)) (ξz := scalarEquiv (-1) hne)
    (S := Set.univ) (fun w => ?_) ?_ ?_ Filter.univ_mem ?_
  · have : HasStrictDerivAt (wz w) (-1) (wpstar (1 / 2)) := by
      cases w <;> exact (hasStrictDerivAt_id _).const_sub _
    exact this
  · ext
    simp [mixCLM, scalarEquiv]
  · exact (wz_clear_iff _ _).2 rfl
  · exact Filter.Eventually.of_forall fun π p _ h => (wz_clear_iff π p).1 h

/-- **Theorem 2 / eq. (4) on the linear market.** At `π = 1/2`, [`V'(1/2) = τ_ADE + τ_AIE`
with `τ_ADE = 3/2` and `τ_AIE = −ξ_y τ^z / ξ_z = 3/2 ≠ 0`](goal), from
`hasDerivAt_value_scalar` with every hypothesis discharged. -/
theorem witness_decomposition :
    HasDerivAt (value wy wpstar) (3 / 2 + 3 / 2) (1 / 2) ∧
      ade wy (wpstar (1 / 2)) = 3 / 2 ∧
      -((1 / 2 * 2 + (1 - 1 / 2) * 1) * (wz true (wpstar (1 / 2)) - wz false (wpstar (1 / 2))) /
        (1 / 2 * (-1) + (1 - 1 / 2) * (-1))) = (3 / 2 : ℝ) := by
  have hz : ∀ w, HasDerivAt (wz w) (-1) (wpstar (1 / 2)) := fun w => by
    cases w <;> exact (hasDerivAt_id' _).const_sub _
  have hy : ∀ w, HasDerivAt (wy w) (if w then 2 else 1) (wpstar (1 / 2)) := fun w => by
    cases w
    · exact hasDerivAt_id' _
    · show HasDerivAt (fun p : ℝ => 1 + 2 * p) 2 _
      simpa using ((hasDerivAt_id' (wpstar (1 / 2))).const_mul (2 : ℝ)).const_add 1
  have hclear : ∀ᶠ π in 𝓝 (1 / 2 : ℝ), mix wz π (wpstar π) = 0 :=
    Filter.Eventually.of_forall fun π => (wz_clear_iff π _).2 rfl
  have h := hasDerivAt_value_scalar (dz := fun _ => -1) (dy := fun w => if w then 2 else 1)
    hclear (hasDerivAt_id (1 / 2 : ℝ)) hz hy (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · convert h using 1
    simp [wy, wz, wpstar]
    norm_num
  · simp [ade, wy, wpstar]
    norm_num
  · simp [wz, wpstar]
    norm_num

/-- [The policy value is `V(π) = 2π + π²`, so `V'(1/2) = 3`](goal), computed directly. -/
theorem witness_value :
    value wy wpstar = (fun π => 2 * π + π ^ 2) ∧
      HasDerivAt (value wy wpstar) 3 (1 / 2) := by
  have hV : value wy wpstar = (fun π => 2 * π + π ^ 2) := by
    funext π
    simp only [value, mix, wy, wpstar, id, smul_eq_mul, ite_true, Bool.false_eq_true, ite_false]
    ring
  refine ⟨hV, ?_⟩
  rw [hV]
  have := ((hasDerivAt_id' (1 / 2 : ℝ)).const_mul 2).add
    ((hasDerivAt_id' (1 / 2 : ℝ)).mul (hasDerivAt_id' (1 / 2 : ℝ)))
  convert this using 1
  · funext π; simp only [Pi.add_apply, Pi.mul_apply]; ring
  · norm_num

/-- [The coordinate-free `aie` on the linear market is `3/2`](goal) with
`ξ_y = 3/2` and `ξ_z = −1`. -/
theorem witness_aie :
    aie (ContinuousLinearMap.toSpanSingleton ℝ (3 / 2)) (scalarEquiv (-1) (by norm_num)) wz
      (1 / 2) = 3 / 2 := by
  rw [aie_scalar]
  simp [wz]
  norm_num

/-! ### Eq. (5) with two units -/

/-- [Each unit's outcome is the number of treated units](goal). -/
def wY : Fin 2 → (Fin 2 → Bool) → ℝ := fun _ w => ∑ j, if w j then 1 else 0

/-- [Switching any unit on raises any unit's outcome by `1`](goal). -/
theorem wY_flip (i k : Fin 2) (w : Fin 2 → Bool) : flipEffect (wY i) k w = 1 := by
  simp only [flipEffect, wY, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    simp [Function.update, hj]
  · simp

/-- [Assignment probabilities sum to one](goal) for [any `π`](hyp:π). -/
theorem sum_assignProb {ι : Type*} [Fintype ι] [DecidableEq ι] (π : ι → ℝ) :
    ∑ w, assignProb π w = 1 := by
  simp only [assignProb]
  rw [← Fintype.prod_sum (fun i (b : Bool) => if b then π i else 1 - π i)]
  simp

/-- **Eq. (5) with two units.** [`τ_ADE = 1`, `τ_AIE = 1`, and `τ_MPE = 2`](goal) for
[any `π`](hyp:π). -/
theorem witness_sample (π : Fin 2 → ℝ) :
    sampleADE wY π = 1 ∧ sampleAIE wY π = 1 ∧
      HasDerivAt (fun ε : ℝ => sampleValue wY (fun i => π i + ε)) 2 0 := by
  have hE : ∀ i k, expect π (flipEffect (wY i) k) = 1 := fun i k => by
    simp only [expect, wY_flip, mul_one, sum_assignProb]
  have hA : sampleADE wY π = 1 := by
    simp only [sampleADE, hE]
    norm_num
  have hI : sampleAIE wY π = 1 := by
    simp only [sampleAIE, hE]
    simp
  refine ⟨hA, hI, ?_⟩
  have := hasDerivAt_sampleValue wY π
  rw [hA, hI] at this
  convert this using 1
  norm_num

/-! ### Proposition 6 can be strict -/

/-- [`σ_D² − σ̄_D² = 1`](goal) for a one-point law with `π = 1/2`, `ε(1) = 1`, `ε(0) = 0` and
`Δ = 0`. -/
theorem witness_variance_gap :
    sigmaD2 (MeasureTheory.Measure.dirac ()) (1 / 2) (fun _ => 1) (fun _ => 0) (fun _ => 0)
        (fun _ => 0) -
      sigmaBarD2 (MeasureTheory.Measure.dirac ()) (1 / 2) (fun _ => 1) (fun _ => 0)
        (fun _ => 0) (fun _ => 0) = 1 := by
  rw [sigmaD2_sub_sigmaBarD2 (by norm_num) (by norm_num) (MeasureTheory.memLp_const _)
    (MeasureTheory.memLp_const _) (MeasureTheory.memLp_const _) (MeasureTheory.memLp_const _)]
  simp

/-! ### Theorem 13 with two covariate cells -/

/-- [Cell weights `1/2`](goal). -/
noncomputable def wq : Bool → ℝ := fun _ => 1 / 2

/-- [Net demand `z(1, p, x) = a(x) − p`, `z(0, p, x) = −p`](goal) with `a = (1, 2)`
(`x = true` first). -/
def wzx : Bool → ℝ → Bool → ℝ := fun w p x => if w then (if x then 1 else 2) - p else -p

/-- [Outcomes `y(1, p, x) = 1`, `y(0, p, x) = 0`](goal). -/
def wyx : Bool → ℝ → Bool → ℝ := fun w _ _ => if w then 1 else 0

/-- [The clearing price under policy `ν`](goal): `p*_ν = (ν(true) + 2 ν(false)) / 2`. -/
noncomputable def wpx (ν : Bool → ℝ) : ℝ := (ν true + 2 * ν false) / 2

theorem wzx_mix (ν : Bool → ℝ) (p : ℝ) : policyMix wq wzx ν p = wpx ν - p := by
  simp only [policyMix, wq, wzx, wpx, Fintype.sum_bool, smul_eq_mul, ite_true,
    Bool.false_eq_true, ite_false]
  ring

/-- **Theorem 13 on two cells.** The threshold rule [`ν' = (1, 1/4)` for shadow price
`c = 1/2`](goal) is equilibrium-stable, is optimal among [stable policies in
`[0, 1]`](hyp:hν,hstab), and [raises the mean outcome from `1/2` to `5/8`](goal). -/
theorem witness_targeting (ν : Bool → ℝ) (hν : ∀ x, 0 ≤ ν x ∧ ν x ≤ 1)
    (hstab : wpx ν = wpx (fun _ => 1 / 2)) :
    wpx (fun x => if x then 1 else 1 / 4) = wpx (fun _ => 1 / 2) ∧
      policyMix wq wyx ν (wpx ν) ≤
        policyMix wq wyx (fun x => if x then 1 else 1 / 4)
          (wpx (fun x => if x then 1 else 1 / 4)) ∧
      policyMix wq wyx (fun _ => 1 / 2) (wpx (fun _ => 1 / 2)) = 1 / 2 ∧
      policyMix wq wyx (fun x => if x then 1 else 1 / 4)
        (wpx (fun x => if x then 1 else 1 / 4)) = 5 / 8 := by
  have hstab' : wpx (fun x => if x then 1 else 1 / 4) = wpx (fun _ => 1 / 2) := by
    simp [wpx]; norm_num
  refine ⟨hstab', ?_, ?_, ?_⟩
  · refine stable_policy_optimal ((1 / 2 : ℝ) • LinearMap.id) (fun _ => by norm_num [wq])
      (z := wzx) (pstar := wpx) (π := fun _ => 1 / 2)
      (fun ν => by rw [wzx_mix, sub_self])
      (fun ν p h => by rw [wzx_mix] at h; linarith) hν hstab hstab' ?_ ?_
    · intro x hx
      cases x
      · simp [cade, wzx, wyx] at hx
      · simp
    · intro x hx
      cases x
      · simp [cade, wzx, wyx] at hx
      · simp [cade, wzx, wyx] at hx
        norm_num at hx
  · simp [policyMix, wq, wyx]
  · simp [policyMix, wq, wyx]; norm_num

end ExperimentLib.MunroKuangWager.Witness
