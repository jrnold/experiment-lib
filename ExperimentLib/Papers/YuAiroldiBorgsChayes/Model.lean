/-
Yu, Airoldi, Borgs & Chayes, "Estimating Total Treatment Effect in Randomized Experiments with
Unknown Network Structure" (PNAS 119(44), 2022; arXiv:2205.12803v2), §2: the heterogeneous
additive network effects model, the estimands and the individually weighted linear estimators.

* `zr z i`: the treatment indicator `z_i` as a real number.
* `Params`: baselines `α i`, direct effects `β i` and edge effects `γ k i` (the effect of `k`'s
  treatment on `i`'s outcome). The outcome is `Y_i(z) = α_i + β_i z_i + Σ_k γ_{ki} z_k`.
* `Params.Supp E`: `γ k i ≠ 0` only on edges `E k i` (the paper's network `𝓔`).
* `tte`, `ate`, `aie`: the three estimands, defined from potential outcomes; `tte_eq`,
  `ate_eq`, `aie_eq` give the paper's parameter forms.
* `linEst w v`: the paper's `est(w, v) = Σ_i (w_i z_i + v_i (1 − z_i)) Y_i(z)`; `adjEst w v`
  subtracts the baselines (`est_{−α}`).
* `pr D i = E[z_i]`, `mm D k i = E[z_k z_i]`: the first and second moments of the design.
* `E_linEst`, `E_adjEst`: the expectation of each estimator as a linear form in the parameters,
  the coefficient matching behind every unbiasedness result in the paper.

A design is any `FiniteDesign (U → Bool)`: a law on treatment vectors. Designs built on other
sample spaces (complete randomization on subsets) are pushed forward with `FiniteDesign.map`.
-/
module

public import Causalean.Stat.FiniteDesign.DesignCore
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

open scoped BigOperators
open Finset Causalean.Experimentation.DesignBased

set_option linter.unusedSectionVars false

namespace YuAiroldiBorgsChayes

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The [treatment indicator](goal) of [unit `i`](hyp:i) under [an assignment](hyp:z), as a
real number. -/
def zr (z : U → Bool) (i : U) : ℝ := if z i then 1 else 0

omit [Fintype U] [DecidableEq U] in
@[simp] lemma zr_true (i : U) : zr (fun _ => true) i = 1 := by simp [zr]

omit [Fintype U] [DecidableEq U] in
@[simp] lemma zr_false (i : U) : zr (fun _ => false) i = 0 := by simp [zr]

omit [Fintype U] [DecidableEq U] in
lemma zr_sq (z : U → Bool) (i : U) : zr z i * zr z i = zr z i := by
  unfold zr; split_ifs <;> norm_num

omit [Fintype U] [DecidableEq U] in
lemma zr_nonneg (z : U → Bool) (i : U) : 0 ≤ zr z i := by unfold zr; split_ifs <;> norm_num

omit [Fintype U] [DecidableEq U] in
lemma zr_le_one (z : U → Bool) (i : U) : zr z i ≤ 1 := by unfold zr; split_ifs <;> norm_num

/-- The parameters of the heterogeneous additive network effects model: [baselines
`α`](hyp:α), [direct effects `β`](hyp:β) and [edge effects `γ k i`](hyp:γ), the effect of `k`'s
treatment on `i`'s outcome. -/
structure Params (U : Type*) where
  /-- Baseline outcome `α_i = Y_i(0)`. -/
  α : U → ℝ
  /-- Direct effect `β_i = Y_i(e_i) − Y_i(0)` (for a model without self-edges). -/
  β : U → ℝ
  /-- Edge effect `γ_{ki} = Y_i(e_k) − Y_i(0)`, `k ≠ i`. -/
  γ : U → U → ℝ

namespace Params

/-- The [potential outcome](goal) `Y_i(z) = α_i + β_i z_i + Σ_k γ_{ki} z_k` of [unit
`i`](hyp:i) under [an assignment](hyp:z). -/
def Y (θ : Params U) (i : U) (z : U → Bool) : ℝ :=
  θ.α i + θ.β i * zr z i + ∑ k, θ.γ k i * zr z k

/-- [`θ` has edge effects only on the edges of `E`](goal): `γ_{ki} ≠ 0` implies `E k i`. -/
def Supp (E : U → U → Prop) (θ : Params U) : Prop := ∀ k i, θ.γ k i ≠ 0 → E k i

end Params

/-- The population size `n` as a real number. -/
noncomputable def nU (U : Type*) [Fintype U] : ℝ := (Fintype.card U : ℝ)

/-- The [total treatment effect](goal) `TTE = (1/n) Σ_i (Y_i(1) − Y_i(0))`. -/
noncomputable def tte (θ : Params U) : ℝ :=
  (1 / nU U) * ∑ i, (θ.Y i (fun _ => true) - θ.Y i (fun _ => false))

/-- The [average (direct) treatment effect](goal) `ATE = (1/n) Σ_i (Y_i(e_i) − Y_i(0))`. -/
noncomputable def ate (θ : Params U) : ℝ :=
  (1 / nU U) * ∑ i, (θ.Y i (fun j => decide (j = i)) - θ.Y i (fun _ => false))

/-- The [average interference effect](goal) `AIE = (1/n) Σ_i (Y_i(e_{[n]∖i}) − Y_i(0))`. -/
noncomputable def aie (θ : Params U) : ℝ :=
  (1 / nU U) * ∑ i, (θ.Y i (fun j => decide (j ≠ i)) - θ.Y i (fun _ => false))

omit [DecidableEq U] in
/-- The paper's form `TTE = (1/n)(Σ_i β_i + Σ_{k,i} γ_{ki})`. -/
theorem tte_eq (θ : Params U) :
    tte θ = (1 / nU U) * (∑ i, θ.β i + ∑ k, ∑ i, θ.γ k i) := by
  unfold tte Params.Y
  congr 1
  simp only [zr_true, zr_false, mul_one, mul_zero, sum_const_zero, add_zero]
  rw [Finset.sum_comm (f := fun k i => θ.γ k i)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- `ATE = (1/n) Σ_i (β_i + γ_{ii})`; with no self-edges this is the paper's `(1/n) Σ_i β_i`. -/
theorem ate_eq (θ : Params U) :
    ate θ = (1 / nU U) * ∑ i, (θ.β i + θ.γ i i) := by
  unfold ate Params.Y
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [zr, decide_eq_true_eq, ite_true, mul_zero, add_zero, sum_const_zero,
    Bool.false_eq_true, ite_false]
  rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp)]
  simp only [ite_true, mul_one]
  ring

/-- `AIE = (1/n) Σ_i Σ_{k ≠ i} γ_{ki}`, the paper's `(1/n) Σ_{(k,i) ∈ 𝓔} γ_{ki}` when `E` has
no self-edges. -/
theorem aie_eq (θ : Params U) :
    aie θ = (1 / nU U) * ∑ i, ∑ k ∈ univ.erase i, θ.γ k i := by
  unfold aie
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : θ.Y i (fun j => decide (j ≠ i)) = θ.α i + ∑ k ∈ univ.erase i, θ.γ k i := by
    unfold Params.Y
    rw [← Finset.sum_erase_add _ _ (mem_univ i)]
    have hs : ∑ k ∈ univ.erase i, θ.γ k i * zr (fun j => decide (j ≠ i)) k =
        ∑ k ∈ univ.erase i, θ.γ k i :=
      Finset.sum_congr rfl fun k hk => by simp [zr, Finset.ne_of_mem_erase hk]
    rw [hs]
    simp [zr]
  have h0 : θ.Y i (fun _ => false) = θ.α i := by simp [Params.Y]
  rw [h1, h0]; ring

/-- The [individually weighted linear estimator](goal)
`est(w, v) = Σ_i (w_i z_i + v_i (1 − z_i)) Y_i(z)` with [treated weights `w`](hyp:w) and
[control weights `v`](hyp:v). -/
noncomputable def linEst (w v : U → ℝ) (θ : Params U) (z : U → Bool) : ℝ :=
  ∑ i, (w i * zr z i + v i * (1 - zr z i)) * θ.Y i z

/-- The [baseline-adjusted estimator](goal)
`est_{−α}(w, v) = Σ_i (w_i z_i + v_i (1 − z_i)) (Y_i(z) − α_i)`. -/
noncomputable def adjEst (w v : U → ℝ) (θ : Params U) (z : U → Bool) : ℝ :=
  ∑ i, (w i * zr z i + v i * (1 - zr z i)) * (θ.Y i z - θ.α i)

section Moments

variable (D : FiniteDesign (U → Bool))

/-- The [marginal treatment probability](goal) `E[z_i]` of [unit `i`](hyp:i) under [a
design](hyp:D). -/
noncomputable def pr (i : U) : ℝ := D.E (fun z => zr z i)

/-- The [joint moment](goal) `E[z_k z_i]` of [units `k`, `i`](hyp:k,i) under [a design](hyp:D). -/
noncomputable def mm (k i : U) : ℝ := D.E (fun z => zr z k * zr z i)

lemma mm_comm (k i : U) : mm D k i = mm D i k := by
  unfold mm; exact D.E_congr fun z => mul_comm _ _

lemma mm_self (i : U) : mm D i i = pr D i := by
  unfold mm pr; exact D.E_congr fun z => zr_sq z i

lemma pr_nonneg (i : U) : 0 ≤ pr D i := D.E_nonneg fun z => zr_nonneg z i

lemma pr_le_one (i : U) : pr D i ≤ 1 := D.E_le_one fun z => zr_le_one z i

/-- The coefficient of `γ_{ki}` in `E[est(w, v)]`: `w_i E[z_i z_k] + v_i E[(1 − z_i) z_k]`. -/
noncomputable def gcoef (w v : U → ℝ) (k i : U) : ℝ :=
  w i * mm D i k + v i * (pr D k - mm D i k)

/-- **Coefficient matching.** `E[est(w, v)]` is the linear form
`Σ_i (w_i E z_i + v_i E(1 − z_i)) α_i + Σ_i w_i E[z_i] β_i + Σ_{k,i} c_{ki} γ_{ki}` with
`c_{ki} = gcoef w v k i`. -/
theorem E_linEst (w v : U → ℝ) (θ : Params U) :
    D.E (linEst w v θ) =
      ∑ i, (w i * pr D i + v i * (1 - pr D i)) * θ.α i + ∑ i, w i * pr D i * θ.β i +
        ∑ k, ∑ i, gcoef D w v k i * θ.γ k i := by
  have hpt : ∀ z, linEst w v θ z =
      ∑ i, (θ.α i * (w i * zr z i + v i * (1 - zr z i)) + θ.β i * w i * zr z i +
        ∑ k, θ.γ k i * (w i * (zr z i * zr z k) + v i * (zr z k - zr z i * zr z k))) := by
    intro z
    unfold linEst Params.Y
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_add, mul_add, Finset.mul_sum]
    have hb : (w i * zr z i + v i * (1 - zr z i)) * (θ.β i * zr z i) = θ.β i * w i * zr z i := by
      have h := zr_sq z i
      calc _ = θ.β i * w i * (zr z i * zr z i) + θ.β i * v i * (zr z i - zr z i * zr z i) := by
            ring
        _ = _ := by rw [h]; ring
    rw [hb]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun k _ => by ring
  have hi : ∀ i, D.E (fun z => θ.α i * (w i * zr z i + v i * (1 - zr z i)) +
      θ.β i * w i * zr z i +
      ∑ k, θ.γ k i * (w i * (zr z i * zr z k) + v i * (zr z k - zr z i * zr z k))) =
      (w i * pr D i + v i * (1 - pr D i)) * θ.α i + w i * pr D i * θ.β i +
        ∑ k, gcoef D w v k i * θ.γ k i := by
    intro i
    have e1 : D.E (fun z => θ.α i * (w i * zr z i + v i * (1 - zr z i))) =
        (w i * pr D i + v i * (1 - pr D i)) * θ.α i := by
      have : (fun z => θ.α i * (w i * zr z i + v i * (1 - zr z i))) =
          fun z => (θ.α i * v i) + (θ.α i * (w i - v i)) * zr z i := funext fun z => by ring
      rw [this, D.E_add, D.E_const, D.E_const_mul]; unfold pr; ring
    have e2 : D.E (fun z => θ.β i * w i * zr z i) = w i * pr D i * θ.β i := by
      rw [D.E_const_mul]; unfold pr; ring
    have e3 : ∀ k, D.E (fun z => θ.γ k i * (w i * (zr z i * zr z k) +
        v i * (zr z k - zr z i * zr z k))) = gcoef D w v k i * θ.γ k i := by
      intro k
      have : (fun z => θ.γ k i * (w i * (zr z i * zr z k) + v i * (zr z k - zr z i * zr z k))) =
          fun z => (θ.γ k i * v i) * zr z k + (θ.γ k i * (w i - v i)) * (zr z i * zr z k) :=
        funext fun z => by ring
      rw [this, D.E_add, D.E_const_mul, D.E_const_mul]; unfold gcoef mm pr; ring
    rw [D.E_add, D.E_add, e1, e2, D.E_sum]
    simp only [e3]
  rw [D.E_congr hpt, D.E_sum, Finset.sum_congr rfl fun i _ => hi i,
    Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_comm (f := fun i k => gcoef D w v k i * θ.γ k i)]

/-- `E[est_{−α}(w, v)] = Σ_i w_i E[z_i] β_i + Σ_{k,i} c_{ki} γ_{ki}`: subtracting the baselines
removes the `α` coefficients. -/
theorem E_adjEst (w v : U → ℝ) (θ : Params U) :
    D.E (adjEst w v θ) = ∑ i, w i * pr D i * θ.β i + ∑ k, ∑ i, gcoef D w v k i * θ.γ k i := by
  have h := E_linEst D w v { θ with α := fun _ => 0 }
  simp only [mul_zero, sum_const_zero, zero_add] at h
  rw [← h]
  refine D.E_congr fun z => ?_
  unfold adjEst linEst Params.Y
  exact Finset.sum_congr rfl fun i _ => by ring

end Moments

end YuAiroldiBorgsChayes
