/-
M28: the debiased regression (`debiased_estimate`, `mean_weights` in
`src/clustersel/regression.py`; `docs/notes/regression-estimator.md`, "Lean").

**Estimator.** M26's regression estimate is `τ̂ = w ⬝ Y` (`regHat`), with `w = 0` on a singular
draw. Its conditional bias under `Y = α + τ_d D + φ s` is `E[w ⬝ α | ns] = m ⬝ α`, where
`m = E[w | ns]` is the design's mean weight vector (`regWMean`). The debiased estimate subtracts
`m ⬝ Y`: `τ̃ = (w − m) ⬝ Y = τ̂ − m ⬝ Y` (`regDebiased`, `regDebiased_eq`).

**Results.**
* `m ⬝ 1 = 0` and `m ⬝ c = 0` (`regWMean_sum_one`, `regWMean_sum_hasNbr`), because every
  nonsingular draw's `w` has them; `m ⬝ v = E[w ⬝ v | ns]` for any fixed `v`
  (`regWMean_dotProduct`).
* **The conditional bias.** For any design with a nonsingular draw of positive probability and
  any `q`, `E[τ̃ | ns] − GATE = −τ_d m ⬝ (E[D | ns] − q 1) − φ m ⬝ (E[s | ns] − q c)`
  (`regDebiasedBias_linearOutcome`). The baseline `α` drops out. So `τ̃` is conditionally
  unbiased whenever `E[Dᵢ | ns] = q` for every `i` and `E[sᵢ | ns] = q cᵢ`
  (`regDebiasedBias_linearOutcome_eq_zero`); the second condition follows from the first
  (`regCondShare_of_treat`, `regDebiasedBias_linearOutcome_eq_zero_of_treat`).
* **When conditioning does not shift the moments.** If the unit marginals `E[Dᵢ]` are equal and
  the only singular draws are those with an empty arm (`RegSingularOnlyEmpty`), then `E[Dᵢ | ns]`
  is the same for every unit (`regCondTreat_eq_of_onlyEmpty`), and `τ̃` is exactly unbiased
  conditional on a nonsingular draw (`regDebiasedBias_linearOutcome_onlyEmpty`); under
  Bernoulli(`p`) cluster randomization, for every `p` (`regDebiasedBias_linearOutcome_design`).
* **When it does.** If a draw with both arms nonempty is singular, conditioning on `ns` can
  shift `E[Dᵢ | ns]` between clusters, and `τ̃` is biased. `RegressionDebiasedExample`: on four
  units (0 and 1 adjacent, 2 and 3 isolated) with clusters `{0, 2}, {1}, {3}`, only two of the
  eight draws are nonsingular, `E[D₀ | ns] = 1 − p` but `E[D₁ | ns] = p`, and
  `E[τ̃ | ns] = 4p(1 − p) · GATE` for every baseline (`regDebiasedBias_example`), so the bias
  `−(1 − 2p)² GATE` is nonzero at every `p ≠ 1/2` with a nonzero GATE.
* **The unconditional estimator.** Let singular draws contribute `w = 0` (Mathlib's convention,
  `regW_of_not_nonsingular`) to both the estimate and the mean: `m̄ = E[w]` (`regWE`), equal to
  `P(ns) m` (`regWE_eq_mul`), with `m̄ ⬝ 1 = m̄ ⬝ c = 0` on every design (`regWE_sum_one`,
  `regWE_sum_hasNbr`). Then `E[(w − m̄) ⬝ Y] = P(ns) GATE − τ_d m̄ ⬝ (E[D] − q 1) −
  φ m̄ ⬝ (E[s] − q c)` (`E_regDebiasedU_linearOutcome`), which is `P(ns) GATE` whenever the unit
  marginals all equal `q` (`E_regDebiasedU_linearOutcome_marg`). So `(w − m̄) ⬝ Y / P(ns)`, which
  is `τ̂ / P(ns) − m ⬝ Y` on every draw, singular or not, is exactly unbiased for the GATE under
  Bernoulli(`p`) cluster randomization, for every graph, clustering, baseline and `p`
  (`E_regDebiasedU_design`). That is the normalization in which the claim holds with no
  condition on the singular draws.
* At `p = 1/2`, `m = 0` (`regWMean_half`), so `τ̃ = τ̂` there (`regDebiased_half`).
* `RegressionDebiasedExample.regDebiasedBias_G5`: on M26's five-unit witness, where
  `E[τ̂ | ns] − GATE = 23(1 − 2p)/15`, every draw with both arms nonempty is nonsingular, so `τ̃` is
  exactly unbiased conditional on `ns` at every `p`.
-/
module

public import ExperimentLib.Results.Regression.Regression
@[expose] public section

open scoped BigOperators Matrix
open Finset Matrix
open Causalean.Experimentation.DesignBased

namespace ExperimentLib

section Debiased

variable {U C : Type*} [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C]

/-! ### Singular draws and the conditional expectation -/

section Basic

variable (G : Graph U) (clus : U → C)

/-- **A singular draw has zero weights**: Mathlib's inverse of a singular matrix is `0`, so
`w = X (XᵀX)⁻¹ a = 0`. -/
theorem regW_of_not_nonsingular (d : U → Bool) (h : ¬RegNonsingular G d) : regW G d = 0 := by
  unfold RegNonsingular at h
  rw [not_not] at h
  have hi : ((regX G d)ᵀ * regX G d)⁻¹ = 0 :=
    nonsing_inv_apply_not_isUnit _ (by rw [h]; exact not_isUnit_zero)
  unfold regW olsW
  rw [hi]
  simp

omit [Fintype C] [DecidableEq C] in
lemma regNs_mul_regW (z : C → Bool) (i : U) :
    regNs G clus z * regW G (lift clus z) i = regW G (lift clus z) i := by
  unfold regNs
  split_ifs with h
  · ring
  · rw [regW_of_not_nonsingular G _ h]
    simp

variable {G clus} (Dz : FiniteDesign (C → Bool))

lemma regCondE_zero : regCondE G clus Dz (fun _ => 0) = 0 := by
  simp [regCondE]

lemma regCondE_const (hP : Dz.E (regNs G clus) ≠ 0) (c : ℝ) :
    regCondE G clus Dz (fun _ => c) = c := by
  unfold regCondE
  rw [FiniteDesign.E_mul_const]
  field_simp

lemma regCondE_sub (f g : (C → Bool) → ℝ) :
    regCondE G clus Dz (fun z => f z - g z) = regCondE G clus Dz f - regCondE G clus Dz g := by
  unfold regCondE
  rw [show (fun z => regNs G clus z * (f z - g z))
      = fun z => regNs G clus z * f z - regNs G clus z * g z from funext fun z => by ring,
    FiniteDesign.E_sub, sub_div]

lemma regCondE_mul_const (f : (C → Bool) → ℝ) (c : ℝ) :
    regCondE G clus Dz (fun z => f z * c) = regCondE G clus Dz f * c := by
  rw [show (fun z => f z * c) = fun z => c * f z from funext fun z => by ring,
    regCondE_const_mul, mul_comm]

lemma regCondE_sum {ι : Type*} (s : Finset ι) (f : ι → (C → Bool) → ℝ) :
    regCondE G clus Dz (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, regCondE G clus Dz (f i) := by
  unfold regCondE
  rw [show (fun z => regNs G clus z * ∑ i ∈ s, f i z)
      = fun z => ∑ i ∈ s, regNs G clus z * f i z from funext fun z => Finset.mul_sum _ _ _,
    FiniteDesign.E_sum, Finset.sum_div]

end Basic

/-! ### The mean weight vector and the debiased estimate -/

variable (G : Graph U) (clus : U → C) (Dz : FiniteDesign (C → Bool))

/-- For [an analysis graph](hyp:G), [a clustering](hyp:clus) and [a design](hyp:Dz), the [mean
regression weight vector](goal) `m = E[w | ns]` (`mean_weights`). -/
noncomputable def regWMean : U → ℝ := fun i => regCondE G clus Dz fun z => regW G (lift clus z) i

/-- For [an analysis graph](hyp:G), [a clustering](hyp:clus), [a design](hyp:Dz) and [a
unit](hyp:i), the [treatment probability conditional on a nonsingular draw](goal)
`E[Dᵢ | ns]`. -/
noncomputable def regCondTreat (i : U) : ℝ :=
  regCondE G clus Dz fun z => if lift clus z i then 1 else 0

/-- For [an analysis graph](hyp:G), [a clustering](hyp:clus), [a design](hyp:Dz) and [a
unit](hyp:i), the [mean treated share conditional on a nonsingular draw](goal) `E[sᵢ | ns]`. -/
noncomputable def regCondShare (i : U) : ℝ :=
  regCondE G clus Dz fun z => treatedShare G i (lift clus z)

/-- For [an analysis graph](hyp:G), [a clustering](hyp:clus), [a design](hyp:Dz), [potential
outcomes](hyp:μ) and [a cluster assignment](hyp:z), the [debiased regression estimate](goal)
`τ̃ = (w − m) ⬝ Y` (`debiased_estimate`). -/
noncomputable def regDebiased (μ : U → (U → Bool) → ℝ) (z : C → Bool) : ℝ :=
  (regW G (lift clus z) - regWMean G clus Dz) ⬝ᵥ fun i => μ i (lift clus z)

/-- For [a design](hyp:Dz), [an analysis graph](hyp:G), [a clustering](hyp:clus) and [potential
outcomes](hyp:μ), the [conditional bias of the debiased estimate](goal) `E[τ̃ | ns] − GATE`. -/
noncomputable def regDebiasedBias (μ : U → (U → Bool) → ℝ) : ℝ :=
  regCondE G clus Dz (regDebiased G clus Dz μ) - gate μ

/-- `τ̃ = τ̂ − m ⬝ Y`. -/
theorem regDebiased_eq (μ : U → (U → Bool) → ℝ) (z : C → Bool) :
    regDebiased G clus Dz μ z
      = regHat G clus μ z - regWMean G clus Dz ⬝ᵥ fun i => μ i (lift clus z) := by
  unfold regDebiased regHat
  rw [sub_dotProduct]

/-- `m ⬝ v = E[w ⬝ v | ns]` for [any fixed vector](hyp:v). -/
theorem regWMean_dotProduct (v : U → ℝ) :
    regWMean G clus Dz ⬝ᵥ v = regCondE G clus Dz fun z => regW G (lift clus z) ⬝ᵥ v := by
  simp only [dotProduct, regWMean]
  rw [regCondE_sum]
  exact Finset.sum_congr rfl fun i _ => (regCondE_mul_const Dz _ (v i)).symm

/-- **`m ⬝ 1 = 0`**, from `w ⬝ 1 = 0` on every nonsingular draw. -/
theorem regWMean_sum_one : ∑ i, regWMean G clus Dz i = 0 := by
  have h := regWMean_dotProduct G clus Dz (fun _ => 1)
  have h0 : ∀ z, RegNonsingular G (lift clus z) → (regW G (lift clus z) ⬝ᵥ fun _ => (1 : ℝ)) = 0 :=
    fun z hz => by simpa [dotProduct] using regW_sum_one G _ hz
  rw [regCondE_congr Dz h0, regCondE_zero] at h
  simpa [dotProduct] using h

/-- **`m ⬝ c = 0`**, from `w ⬝ c = 0` on every nonsingular draw. -/
theorem regWMean_sum_hasNbr : ∑ i, regWMean G clus Dz i * hasNbr G i = 0 := by
  have h := regWMean_dotProduct G clus Dz (hasNbr G)
  have h0 : ∀ z, RegNonsingular G (lift clus z) → regW G (lift clus z) ⬝ᵥ hasNbr G = 0 :=
    fun z hz => regW_sum_hasNbr G _ hz
  rw [regCondE_congr Dz h0, regCondE_zero] at h
  simpa [dotProduct] using h

/-! ### The conditional bias -/

section Conditional

variable (α : U → ℝ) (τd φ : ℝ)

omit [Fintype U] in
lemma linearOutcome_equal_apply (i : U) (d : U → Bool) :
    linearOutcome G α τd φ φ i d
      = α i + τd * (if d i then 1 else 0) + φ * treatedShare G i d := by
  unfold linearOutcome
  cases d i <;> simp

lemma regCondE_linearOutcome (hP : Dz.E (regNs G clus) ≠ 0) (i : U) :
    regCondE G clus Dz (fun z => linearOutcome G α τd φ φ i (lift clus z))
      = α i + τd * regCondTreat G clus Dz i + φ * regCondShare G clus Dz i := by
  simp only [linearOutcome_equal_apply]
  rw [regCondE_add, regCondE_add_const Dz hP, regCondE_const_mul, regCondE_const_mul]
  rfl

/-- **The conditional bias without a reference probability**:
`E[τ̃ | ns] − GATE = −τ_d m ⬝ E[D | ns] − φ m ⬝ E[s | ns]`. -/
theorem regDebiasedBias_linearOutcome_raw [Nonempty U] (hP : Dz.E (regNs G clus) ≠ 0) :
    regDebiasedBias G clus Dz (linearOutcome G α τd φ φ)
      = -τd * ∑ i, regWMean G clus Dz i * regCondTreat G clus Dz i
        - φ * ∑ i, regWMean G clus Dz i * regCondShare G clus Dz i := by
  have hτ := regBias_linearOutcome G clus α τd φ Dz hP
  unfold regBias at hτ
  have hα : regCondE G clus Dz (regHat G clus fun i _ => α i) = regWMean G clus Dz ⬝ᵥ α := by
    rw [regWMean_dotProduct]
    rfl
  have hmY : regCondE G clus Dz
      (fun z => regWMean G clus Dz ⬝ᵥ fun i => linearOutcome G α τd φ φ i (lift clus z))
      = ∑ i, regWMean G clus Dz i
          * (α i + τd * regCondTreat G clus Dz i + φ * regCondShare G clus Dz i) := by
    simp only [dotProduct]
    rw [regCondE_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [regCondE_const_mul, regCondE_linearOutcome G clus Dz α τd φ hP]
  have key : ∑ i, regWMean G clus Dz i
          * (α i + τd * regCondTreat G clus Dz i + φ * regCondShare G clus Dz i)
      = regWMean G clus Dz ⬝ᵥ α + τd * ∑ i, regWMean G clus Dz i * regCondTreat G clus Dz i
        + φ * ∑ i, regWMean G clus Dz i * regCondShare G clus Dz i := by
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  unfold regDebiasedBias
  rw [show regDebiased G clus Dz (linearOutcome G α τd φ φ)
      = fun z => regHat G clus (linearOutcome G α τd φ φ) z
        - regWMean G clus Dz ⬝ᵥ fun i => linearOutcome G α τd φ φ i (lift clus z)
      from funext (regDebiased_eq G clus Dz _), regCondE_sub, hmY, key]
  linarith

/-- **The conditional bias of the debiased regression.** For [any design](hyp:Dz) with [a
nonsingular draw of positive probability](hyp:hP), under the linear exposure model with equal
spillovers on the analysis graph, and for [any reference probability](hyp:q),
`E[τ̃ | ns] − GATE = −τ_d m ⬝ (E[D | ns] − q 1) − φ m ⬝ (E[s | ns] − q c)`. The baseline `α`
does not enter. -/
theorem regDebiasedBias_linearOutcome [Nonempty U] (hP : Dz.E (regNs G clus) ≠ 0) (q : ℝ) :
    regDebiasedBias G clus Dz (linearOutcome G α τd φ φ)
      = -τd * ∑ i, regWMean G clus Dz i * (regCondTreat G clus Dz i - q)
        - φ * ∑ i, regWMean G clus Dz i * (regCondShare G clus Dz i - q * hasNbr G i) := by
  rw [regDebiasedBias_linearOutcome_raw G clus Dz α τd φ hP]
  have h1 := regWMean_sum_one G clus Dz
  have h2 := regWMean_sum_hasNbr G clus Dz
  have e1 : ∑ i, regWMean G clus Dz i * (regCondTreat G clus Dz i - q)
      = ∑ i, regWMean G clus Dz i * regCondTreat G clus Dz i - q * ∑ i, regWMean G clus Dz i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, regWMean G clus Dz i * (regCondShare G clus Dz i - q * hasNbr G i)
      = ∑ i, regWMean G clus Dz i * regCondShare G clus Dz i
        - q * ∑ i, regWMean G clus Dz i * hasNbr G i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1, e2, h1, h2]
  ring

/-- **Conditional unbiasedness when conditioning keeps the moments.** For [any design](hyp:Dz)
with [a nonsingular draw of positive probability](hyp:hP), if [`E[Dᵢ | ns] = q` for every
unit](hyp:hD) and [`E[sᵢ | ns] = q cᵢ` for every unit](hyp:hs), then `E[τ̃ | ns] = GATE`. -/
theorem regDebiasedBias_linearOutcome_eq_zero [Nonempty U] (hP : Dz.E (regNs G clus) ≠ 0)
    (q : ℝ) (hD : ∀ i, regCondTreat G clus Dz i = q)
    (hs : ∀ i, regCondShare G clus Dz i = q * hasNbr G i) :
    regDebiasedBias G clus Dz (linearOutcome G α τd φ φ) = 0 := by
  rw [regDebiasedBias_linearOutcome G clus Dz α τd φ hP q]
  simp [hD, hs]

/-- The treated share's conditional mean follows from the treatment's: if [`E[Dₖ | ns] = q` for
every unit](hyp:hD), then `E[sᵢ | ns] = q cᵢ`. -/
theorem regCondShare_of_treat (q : ℝ) (hD : ∀ i, regCondTreat G clus Dz i = q) (i : U) :
    regCondShare G clus Dz i = q * hasNbr G i := by
  unfold regCondShare hasNbr
  have h : ∀ z, treatedShare G i (lift clus z)
      = (1 / G.degC i) * ∑ k ∈ G.N i, (if lift clus z k then (1 : ℝ) else 0) := fun z => by
    rw [treatedShare]; ring
  simp only [h]
  rw [regCondE_const_mul, regCondE_sum]
  simp only [show ∀ k, regCondE G clus Dz (fun z => if lift clus z k then (1 : ℝ) else 0) = q
    from hD, Finset.sum_const, nsmul_eq_mul]
  ring

/-- The same with only the treatment hypothesis: [`E[Dᵢ | ns] = q` for every unit](hyp:hD) makes
the debiased regression exactly unbiased conditional on a nonsingular draw. -/
theorem regDebiasedBias_linearOutcome_eq_zero_of_treat [Nonempty U]
    (hP : Dz.E (regNs G clus) ≠ 0) (q : ℝ) (hD : ∀ i, regCondTreat G clus Dz i = q) :
    regDebiasedBias G clus Dz (linearOutcome G α τd φ φ) = 0 :=
  regDebiasedBias_linearOutcome_eq_zero G clus Dz α τd φ hP q hD
    (regCondShare_of_treat G clus Dz q hD)

end Conditional

/-! ### Only empty-arm draws singular: conditioning does not shift the moments -/

section OnlyEmpty

/-- For [an analysis graph](hyp:G) and [a clustering](hyp:clus), [every singular draw has an
empty arm](goal): a draw with both arms nonempty is nonsingular. -/
def RegSingularOnlyEmpty : Prop :=
  ∀ z : C → Bool, ¬RegNonsingular G (lift clus z) → ∀ i j, lift clus z i = lift clus z j

variable {G clus Dz}

/-- If [the unit marginals are all `q`](hyp:hm) and [every singular draw has an empty
arm](hyp:hsing), then `E[Dᵢ | ns]` is the same for every unit: `E[Dᵢ 1_ns] = q − P(all treated)`. -/
theorem regCondTreat_eq_of_onlyEmpty (q : ℝ)
    (hm : ∀ i, Dz.E (fun z => if lift clus z i then (1 : ℝ) else 0) = q)
    (hsing : RegSingularOnlyEmpty G clus) (i j : U) :
    regCondTreat G clus Dz i = regCondTreat G clus Dz j := by
  have key : ∀ k, Dz.E (fun z => regNs G clus z * (if lift clus z k then (1 : ℝ) else 0))
      = q - Dz.E (fun z => (1 - regNs G clus z) * (if lift clus z k then (1 : ℝ) else 0)) := by
    intro k
    rw [← hm k, ← FiniteDesign.E_sub]
    exact FiniteDesign.E_congr _ fun z => by ring
  have hsw : Dz.E (fun z => (1 - regNs G clus z) * (if lift clus z i then (1 : ℝ) else 0))
      = Dz.E (fun z => (1 - regNs G clus z) * (if lift clus z j then (1 : ℝ) else 0)) := by
    refine FiniteDesign.E_congr _ fun z => ?_
    by_cases h : RegNonsingular G (lift clus z)
    · simp [regNs, h]
    · rw [hsing z h i j]
  unfold regCondTreat regCondE
  rw [key i, key j, hsw]

/-- **Exact conditional unbiasedness when only empty-arm draws are singular.** For [any
design](hyp:Dz) with [a nonsingular draw of positive probability](hyp:hP) and [equal unit
marginals](hyp:hm), if [every singular draw has an empty arm](hyp:hsing), then
`E[τ̃ | ns] = GATE` under the linear exposure model with equal spillovers, for every baseline. -/
theorem regDebiasedBias_linearOutcome_onlyEmpty [Nonempty U] (α : U → ℝ) (τd φ : ℝ)
    (hP : Dz.E (regNs G clus) ≠ 0) (q : ℝ)
    (hm : ∀ i, Dz.E (fun z => if lift clus z i then (1 : ℝ) else 0) = q)
    (hsing : RegSingularOnlyEmpty G clus) :
    regDebiasedBias G clus Dz (linearOutcome G α τd φ φ) = 0 := by
  let i₀ : U := Classical.arbitrary U
  exact regDebiasedBias_linearOutcome_eq_zero_of_treat G clus Dz α τd φ hP
    (regCondTreat G clus Dz i₀) fun i => regCondTreat_eq_of_onlyEmpty q hm hsing i i₀

omit [Fintype U] [DecidableEq U] in
/-- Under Bernoulli(`p`) cluster randomization every unit is treated with probability `p`. -/
lemma E_lift_design (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (i : U) :
    (design (C := C) p hp0 hp1).E (fun z => if lift clus z i then (1 : ℝ) else 0) = p :=
  clusterDesign_E_unitTreatInd (fun _ => p) (fun _ => hp0) (fun _ => hp1) clus i

/-- **Bernoulli(`p`) cluster randomization, only empty-arm draws singular**: for every `p` with
[a nonsingular draw of positive probability](hyp:hP), if [every singular draw has an empty
arm](hyp:hsing), the debiased regression is exactly unbiased conditional on a nonsingular
draw. -/
theorem regDebiasedBias_linearOutcome_design [Nonempty U] (α : U → ℝ) (τd φ : ℝ) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hP : (design (C := C) p hp0 hp1).E (regNs G clus) ≠ 0)
    (hsing : RegSingularOnlyEmpty G clus) :
    regDebiasedBias G clus (design (C := C) p hp0 hp1) (linearOutcome G α τd φ φ) = 0 :=
  regDebiasedBias_linearOutcome_onlyEmpty α τd φ hP p (E_lift_design p hp0 hp1) hsing

end OnlyEmpty

/-! ### The unconditional estimator: singular draws contribute `w = 0` -/

section Unconditional

/-- For [an analysis graph](hyp:G), [a clustering](hyp:clus) and [a design](hyp:Dz), the
[unconditional mean weight vector](goal) `m̄ = E[w]`, in which a singular draw contributes
`w = 0`. -/
noncomputable def regWE : U → ℝ := fun i => Dz.E fun z => regW G (lift clus z) i

/-- For [an analysis graph](hyp:G), [a clustering](hyp:clus), [a design](hyp:Dz), [potential
outcomes](hyp:μ) and [a cluster assignment](hyp:z), the [unconditionally centered
estimate](goal) `(w − m̄) ⬝ Y`, defined on every draw (`−m̄ ⬝ Y` on a singular one). -/
noncomputable def regDebiasedU (μ : U → (U → Bool) → ℝ) (z : C → Bool) : ℝ :=
  (regW G (lift clus z) - regWE G clus Dz) ⬝ᵥ fun i => μ i (lift clus z)

/-- `m̄ = P(ns) m` for [a design with a nonsingular draw of positive probability](hyp:hP). -/
theorem regWE_eq_mul (hP : Dz.E (regNs G clus) ≠ 0) (i : U) :
    regWE G clus Dz i = Dz.E (regNs G clus) * regWMean G clus Dz i := by
  unfold regWE regWMean regCondE
  simp only [regNs_mul_regW]
  field_simp

lemma regWE_dotProduct (v : U → ℝ) :
    regWE G clus Dz ⬝ᵥ v = Dz.E fun z => regW G (lift clus z) ⬝ᵥ v := by
  simp only [dotProduct, regWE]
  rw [FiniteDesign.E_sum]
  exact Finset.sum_congr rfl fun i _ => (FiniteDesign.E_mul_const _ _ (v i)).symm

/-- **`m̄ ⬝ 1 = 0`** on every design, singular draws included. -/
theorem regWE_sum_one : ∑ i, regWE G clus Dz i = 0 := by
  have h := regWE_dotProduct G clus Dz (fun _ => 1)
  have h0 : ∀ z, (regW G (lift clus z) ⬝ᵥ fun _ => (1 : ℝ)) = 0 := fun z => by
    by_cases hz : RegNonsingular G (lift clus z)
    · simpa [dotProduct] using regW_sum_one G _ hz
    · simp [regW_of_not_nonsingular G _ hz]
  rw [FiniteDesign.E_congr Dz h0, FiniteDesign.E_const] at h
  simpa [dotProduct] using h

/-- **`m̄ ⬝ c = 0`** on every design, singular draws included. -/
theorem regWE_sum_hasNbr : ∑ i, regWE G clus Dz i * hasNbr G i = 0 := by
  have h := regWE_dotProduct G clus Dz (hasNbr G)
  have h0 : ∀ z, regW G (lift clus z) ⬝ᵥ hasNbr G = 0 := fun z => by
    by_cases hz : RegNonsingular G (lift clus z)
    · exact regW_sum_hasNbr G _ hz
    · simp [regW_of_not_nonsingular G _ hz]
  rw [FiniteDesign.E_congr Dz h0, FiniteDesign.E_const] at h
  simpa [dotProduct] using h

variable (α : U → ℝ) (τd φ : ℝ)

omit [Fintype C] [DecidableEq C] in
/-- On every draw, singular or not, `w ⬝ Y = 1_ns (τ_d + φ π) + w ⬝ α`. -/
lemma regW_dotProduct_linearOutcome (z : C → Bool) :
    (regW G (lift clus z) ⬝ᵥ fun i => linearOutcome G α τd φ φ i (lift clus z))
      = regNs G clus z * (τd + φ * nbrShare G) + regW G (lift clus z) ⬝ᵥ α := by
  unfold regNs
  split_ifs with h
  · have := regHat_linearOutcome G clus α τd φ z h
    unfold regHat at this
    rw [this]
    ring
  · simp [regW_of_not_nonsingular G _ h]

/-- **The unconditional mean of the centered estimate.** For [any design](hyp:Dz) and [any
reference probability](hyp:q), `E[(w − m̄) ⬝ Y] = P(ns) GATE − τ_d m̄ ⬝ (E[D] − q 1) −
φ m̄ ⬝ (E[s] − q c)`. -/
theorem E_regDebiasedU_linearOutcome [Nonempty U] (q : ℝ) :
    Dz.E (regDebiasedU G clus Dz (linearOutcome G α τd φ φ))
      = Dz.E (regNs G clus) * gate (linearOutcome G α τd φ φ)
        - τd * ∑ i, regWE G clus Dz i
            * (Dz.E (fun z => if lift clus z i then (1 : ℝ) else 0) - q)
        - φ * ∑ i, regWE G clus Dz i
            * (Dz.E (fun z => treatedShare G i (lift clus z)) - q * hasNbr G i) := by
  have hw : Dz.E (fun z => regW G (lift clus z) ⬝ᵥ
        fun i => linearOutcome G α τd φ φ i (lift clus z))
      = Dz.E (regNs G clus) * (τd + φ * nbrShare G) + regWE G clus Dz ⬝ᵥ α := by
    rw [FiniteDesign.E_congr Dz (regW_dotProduct_linearOutcome G clus α τd φ), FiniteDesign.E_add,
      FiniteDesign.E_mul_const, regWE_dotProduct]
  have hmY : Dz.E (fun z => regWE G clus Dz ⬝ᵥ
        fun i => linearOutcome G α τd φ φ i (lift clus z))
      = ∑ i, regWE G clus Dz i * (α i + τd * Dz.E (fun z => if lift clus z i then (1 : ℝ) else 0)
          + φ * Dz.E (fun z => treatedShare G i (lift clus z))) := by
    simp only [dotProduct]
    rw [FiniteDesign.E_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [linearOutcome_equal_apply]
    rw [FiniteDesign.E_const_mul, FiniteDesign.E_add, FiniteDesign.E_add, FiniteDesign.E_const,
      FiniteDesign.E_const_mul, FiniteDesign.E_const_mul]
  have key : ∑ i, regWE G clus Dz i
        * (α i + τd * Dz.E (fun z => if lift clus z i then (1 : ℝ) else 0)
          + φ * Dz.E (fun z => treatedShare G i (lift clus z)))
      = regWE G clus Dz ⬝ᵥ α
        + τd * ∑ i, regWE G clus Dz i
            * (Dz.E (fun z => if lift clus z i then (1 : ℝ) else 0) - q)
        + φ * ∑ i, regWE G clus Dz i
            * (Dz.E (fun z => treatedShare G i (lift clus z)) - q * hasNbr G i)
        + τd * q * ∑ i, regWE G clus Dz i + φ * q * ∑ i, regWE G clus Dz i * hasNbr G i := by
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  unfold regDebiasedU
  simp only [sub_dotProduct]
  rw [FiniteDesign.E_sub, hw, hmY, key, regWE_sum_one, regWE_sum_hasNbr, gate_linearOutcome]
  ring

omit [Fintype U] in
/-- Equal unit marginals give the treated share's mean: if [`E[Dₖ] = q` for every
unit](hyp:hm), then `E[sᵢ] = q cᵢ`. -/
lemma E_treatedShare_lift (q : ℝ)
    (hm : ∀ i, Dz.E (fun z => if lift clus z i then (1 : ℝ) else 0) = q) (i : U) :
    Dz.E (fun z => treatedShare G i (lift clus z)) = q * hasNbr G i := by
  have h : ∀ z, treatedShare G i (lift clus z)
      = (1 / G.degC i) * ∑ k ∈ G.N i, (if lift clus z k then (1 : ℝ) else 0) := fun z => by
    rw [treatedShare]; ring
  rw [FiniteDesign.E_congr Dz h, FiniteDesign.E_const_mul, FiniteDesign.E_sum]
  simp only [hm, Finset.sum_const, nsmul_eq_mul, hasNbr]
  ring

/-- **Unconditional exactness under equal marginals.** For [any design](hyp:Dz) whose [unit
marginals all equal `q`](hyp:hm), `E[(w − m̄) ⬝ Y] = P(ns) GATE`. -/
theorem E_regDebiasedU_linearOutcome_marg [Nonempty U] (q : ℝ)
    (hm : ∀ i, Dz.E (fun z => if lift clus z i then (1 : ℝ) else 0) = q) :
    Dz.E (regDebiasedU G clus Dz (linearOutcome G α τd φ φ))
      = Dz.E (regNs G clus) * gate (linearOutcome G α τd φ φ) := by
  rw [E_regDebiasedU_linearOutcome G clus Dz α τd φ q]
  simp [hm, E_treatedShare_lift G clus Dz q hm]

/-- **The debiased regression is exactly unbiased once it accounts for `P(ns)`.** Under
Bernoulli(`p`) cluster randomization with [a nonsingular draw of positive probability](hyp:hP),
for every graph, clustering, baseline and `p`, the estimator `(w − m̄) ⬝ Y / P(ns)`, which is
`τ̂ / P(ns) − m ⬝ Y` on every draw (`regDebiasedU_div_eq`), has mean equal to the GATE. -/
theorem E_regDebiasedU_design [Nonempty U] (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hP : (design (C := C) p hp0 hp1).E (regNs G clus) ≠ 0) :
    (design (C := C) p hp0 hp1).E
        (fun z => regDebiasedU G clus (design (C := C) p hp0 hp1) (linearOutcome G α τd φ φ) z
          / (design (C := C) p hp0 hp1).E (regNs G clus))
      = gate (linearOutcome G α τd φ φ) := by
  simp only [div_eq_mul_inv]
  rw [FiniteDesign.E_mul_const,
    E_regDebiasedU_linearOutcome_marg G clus _ α τd φ p (E_lift_design p hp0 hp1)]
  field_simp

/-- `(w − m̄) ⬝ Y / P(ns) = τ̂ / P(ns) − m ⬝ Y` on every draw, for [a design with a nonsingular
draw of positive probability](hyp:hP). -/
theorem regDebiasedU_div_eq (hP : Dz.E (regNs G clus) ≠ 0)
    (μ : U → (U → Bool) → ℝ) (z : C → Bool) :
    regDebiasedU G clus Dz μ z / Dz.E (regNs G clus)
      = regHat G clus μ z / Dz.E (regNs G clus)
        - regWMean G clus Dz ⬝ᵥ fun i => μ i (lift clus z) := by
  unfold regDebiasedU regHat
  rw [sub_dotProduct, sub_div]
  congr 1
  rw [show regWE G clus Dz = Dz.E (regNs G clus) • regWMean G clus Dz from
    funext fun i => regWE_eq_mul G clus Dz hP i, smul_dotProduct, smul_eq_mul]
  field_simp

end Unconditional

/-! ### `p = 1/2`: the mean weight is zero -/

section Half

/-- `m` at `p` is minus `m` at `1 − p` under Bernoulli cluster randomization. -/
theorem regWMean_flip (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    regWMean G clus (design (C := C) p hp0 hp1)
      = -regWMean G clus (design (C := C) (1 - p) (by linarith) (by linarith)) := by
  funext i
  have h : ∀ Dz : FiniteDesign (C → Bool), regWMean G clus Dz i
      = regCondE G clus Dz (regHat G clus fun j _ => (Pi.single i (1 : ℝ) : U → ℝ) j) :=
    fun Dz => by
      unfold regWMean regHat
      congr 1
      funext z
      simp [dotProduct, Pi.single_apply]
  rw [Pi.neg_apply, h, h, regCondE_baseline_flip]

/-- **`m = 0` at `p = 1/2`.** -/
theorem regWMean_half :
    regWMean G clus (design (C := C) (1 / 2) (by norm_num) (by norm_num)) = 0 := by
  have h := regWMean_flip G clus (1 / 2) (by norm_num) (by norm_num)
  have hd : design (C := C) (1 - 1 / 2) (by norm_num) (by norm_num)
      = design (C := C) (1 / 2) (by norm_num) (by norm_num) := by
    congr 1
    norm_num
  rw [hd] at h
  funext i
  have hi := congrFun h i
  simp only [Pi.neg_apply] at hi
  simp only [Pi.zero_apply]
  linarith

/-- **At `p = 1/2` the debiased estimate is the regression estimate**, on every draw. -/
theorem regDebiased_half (μ : U → (U → Bool) → ℝ) (z : C → Bool) :
    regDebiased G clus (design (C := C) (1 / 2) (by norm_num) (by norm_num)) μ z
      = regHat G clus μ z := by
  rw [regDebiased_eq, regWMean_half, zero_dotProduct, sub_zero]

end Half

end Debiased

/-! ### Examples: exact on `G5`, biased on a four-unit graph -/

namespace RegressionDebiasedExample

open RegressionExample

lemma ns_of_regNs_G5 {z : Fin 3 → Bool} (h : regNs G5 clus5 z = 1) :
    RegNonsingular G5 (lift clus5 z) := by
  unfold regNs at h
  split_ifs at h with h'
  · exact h'
  · norm_num at h

/-- **On `G5`, every singular draw has an empty arm**: the six draws with both arms nonempty are
nonsingular (`RegressionExample.regNs_A`, …). -/
theorem singularOnlyEmpty_G5 : RegSingularOnlyEmpty G5 clus5 := by
  intro z hz i j
  have hz' : z = ![z 0, z 1, z 2] := by funext c; fin_cases c <;> rfl
  generalize z 0 = a, z 1 = b, z 2 = c at hz'
  subst hz'
  cases a <;> cases b <;> cases c
  · fin_cases i <;> fin_cases j <;> rfl
  · exact absurd (ns_of_regNs_G5 regNs_C) hz
  · exact absurd (ns_of_regNs_G5 regNs_B) hz
  · exact absurd (ns_of_regNs_G5 regNs_A') hz
  · exact absurd (ns_of_regNs_G5 regNs_A) hz
  · exact absurd (ns_of_regNs_G5 regNs_B') hz
  · exact absurd (ns_of_regNs_G5 regNs_C') hz
  · fin_cases i <;> fin_cases j <;> rfl

/-- **The debiased regression removes M26's bias on `G5`.** On M26's five-unit witness, where
`E[τ̂ | ns] − GATE = 23(1 − 2p)/15` for `α = (1, 0, 0, 0, 0)` (`regBias_example`), the debiased
estimate is exactly unbiased conditional on a nonsingular draw, for every baseline, `τ_d`, `φ`
and `p ∈ (0, 1)`. -/
theorem regDebiasedBias_G5 (α : Fin 5 → ℝ) (τd φ p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    regDebiasedBias G5 clus5 (design (C := Fin 3) p hp0.le hp1.le) (linearOutcome G5 α τd φ φ)
      = 0 := by
  have hpos : 0 < 3 * p * (1 - p) := by
    have : 0 < 1 - p := by linarith
    positivity
  exact regDebiasedBias_linearOutcome_design α τd φ p hp0.le hp1.le
    (by rw [E_regNs_G5]; exact hpos.ne') singularOnlyEmpty_G5

/-- The [four-unit analysis graph](goal): units 0 and 1 are adjacent, units 2 and 3 have no
neighbor, so `c = (1, 1, 0, 0)` varies and `π = 1/2`. -/
def G4 : Graph (Fin 4) where
  N := ![{1}, {0}, ∅, ∅]
  symm := by decide
  irrefl := by decide

/-- The [clustering](goal) `{0, 2}, {1}, {3}`. -/
def clus4 : Fin 4 → Fin 3 := ![0, 1, 0, 2]

lemma nbrShare_G4 : nbrShare G4 = 1 / 2 := by
  simp [nbrShare, Fin.sum_univ_four, G4, Graph.degC]
  norm_num

lemma hasNbr_G4 (i : Fin 4) : hasNbr G4 i = ![1, 1, 0, 0] i := by
  fin_cases i <;> simp [hasNbr, G4, Graph.degC]

lemma treatedShare_G4 (d : Fin 4 → Bool) (i : Fin 4) :
    treatedShare G4 i d = ![if d 1 then 1 else 0, if d 0 then 1 else 0, 0, 0] i := by
  fin_cases i <;> simp [treatedShare, G4, Graph.degC, -Finset.sum_boole]

lemma regA_G4 : regA G4 = ![0, 1, 1 / 2, 0] := by
  rw [regA, nbrShare_G4]

/-- If clusters 0 and 1 have the same treatment, `s = D₀ c`: the draw is singular. -/
lemma not_ns_G4_01 (z : Fin 3 → Bool) (h : z 0 = z 1) : ¬RegNonsingular G4 (lift clus4 z) := by
  have hz' : z = ![z 0, z 1, z 2] := by funext c; fin_cases c <;> rfl
  generalize z 0 = a, z 1 = b, z 2 = c at hz' h
  subst hz'
  subst b
  unfold RegNonsingular
  rw [not_not]
  refine det_gram_eq_zero _ ![0, 0, 1, -(if a then 1 else 0)]
    (fun h0 => by simpa using congrFun h0 2) ?_
  funext i
  cases a <;> cases c <;> fin_cases i <;>
    simp [regX, mulVec, dotProduct, Fin.sum_univ_four, treatedShare_G4, hasNbr_G4, lift, clus4]

/-- If clusters 0 and 2 have the same treatment, `D + s = D₀ 1 + D₁ c`: the draw is singular. -/
lemma not_ns_G4_02 (z : Fin 3 → Bool) (h : z 0 = z 2) : ¬RegNonsingular G4 (lift clus4 z) := by
  have hz' : z = ![z 0, z 1, z 2] := by funext c; fin_cases c <;> rfl
  generalize z 0 = a, z 1 = b, z 2 = c at hz' h
  subst hz'
  subst c
  unfold RegNonsingular
  rw [not_not]
  refine det_gram_eq_zero _ ![-(if a then 1 else 0), 1, 1, -(if b then 1 else 0)]
    (fun h0 => by simpa using congrFun h0 1) ?_
  funext i
  cases a <;> cases b <;> fin_cases i <;>
    simp [regX, mulVec, dotProduct, Fin.sum_univ_four, treatedShare_G4, hasNbr_G4, lift, clus4]

/-- The design matrix when only cluster 0 (units 0 and 2) is treated. -/
noncomputable def XA4 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 1, 0, 1; 1, 0, 1, 1; 1, 1, 0, 0; 1, 0, 0, 0]

/-- Only cluster 0 treated: nonsingular, with `w = (−1/2, 1/2, 3/2, −3/2)`. -/
lemma regW_A4 : RegNonsingular G4 (lift clus4 ![true, false, false])
    ∧ regW G4 (lift clus4 ![true, false, false]) = ![-1 / 2, 1 / 2, 3 / 2, -3 / 2] := by
  have hX : regX G4 (lift clus4 ![true, false, false]) = XA4 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [regX, treatedShare_G4, hasNbr_G4, lift, clus4, XA4]
  have hinj : ∀ v, XA4 *ᵥ v = 0 → v = 0 := fun v hv => by
    have h0 := congrFun hv 0; have h1 := congrFun hv 1; have h2 := congrFun hv 2
    have h3 := congrFun hv 3
    simp [mulVec, dotProduct, Fin.sum_univ_four, XA4] at h0 h1 h2 h3
    funext j; fin_cases j <;> simp <;> linarith
  have hns : RegNonsingular G4 (lift clus4 ![true, false, false]) := by
    unfold RegNonsingular
    rw [hX]
    exact det_gram_ne_zero XA4 hinj
  have hu : XA4ᵀ *ᵥ (XA4 *ᵥ ![-3 / 2, 3, 4, -2]) = regA G4 := by
    rw [regA_G4]
    funext j
    fin_cases j <;> simp [mulVec, dotProduct, Fin.sum_univ_four, XA4] <;> norm_num
  refine ⟨hns, ?_⟩
  unfold regW
  rw [olsW_eq_of _ _ hns _ (by rw [hX]; exact hu), hX]
  funext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_four, XA4] <;> norm_num

lemma regW_A4' : regW G4 (lift clus4 ![false, true, true]) = -![-1 / 2, 1 / 2, 3 / 2, -3 / 2] := by
  rw [flip_A, lift_flipZ, regW_not, regW_A4.2]

lemma regNs_A4 : regNs G4 clus4 ![true, false, false] = 1 := by
  unfold regNs
  rw [if_pos regW_A4.1]

lemma regNs_A4' : regNs G4 clus4 ![false, true, true] = 1 := by
  rw [flip_A, regNs_flipZ, regNs_A4]

lemma regNs_G4_01 {z : Fin 3 → Bool} (h : z 0 = z 1) : regNs G4 clus4 z = 0 := by
  unfold regNs
  rw [if_neg (not_ns_G4_01 z h)]

lemma regNs_G4_02 {z : Fin 3 → Bool} (h : z 0 = z 2) : regNs G4 clus4 z = 0 := by
  unfold regNs
  rw [if_neg (not_ns_G4_02 z h)]

/-- **Only two of the eight draws are nonsingular**: only cluster 0 treated, and its flip. -/
lemma E_regNs_mul_G4 (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : (Fin 3 → Bool) → ℝ) :
    (design (C := Fin 3) p hp0 hp1).E (fun z => regNs G4 clus4 z * f z)
      = p * (1 - p) * ((1 - p) * f ![true, false, false] + p * f ![false, true, true]) := by
  have s1 : regNs G4 clus4 ![true, true, true] = 0 := regNs_G4_01 rfl
  have s2 : regNs G4 clus4 ![true, true, false] = 0 := regNs_G4_01 rfl
  have s3 : regNs G4 clus4 ![false, false, true] = 0 := regNs_G4_01 rfl
  have s4 : regNs G4 clus4 ![false, false, false] = 0 := regNs_G4_01 rfl
  have s5 : regNs G4 clus4 ![true, false, true] = 0 := regNs_G4_02 rfl
  have s6 : regNs G4 clus4 ![false, true, false] = 0 := regNs_G4_02 rfl
  simp only [FiniteDesign.E, design, clusterDesign, bernoulliDesign, prodDesign_p]
  rw [sum_fin3_bool]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, s1, s2, s3, s4, s5, s6, regNs_A4,
    regNs_A4']
  simp [Fin.prod_univ_three, coinDesign]
  ring

theorem E_regNs_G4 (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (design (C := Fin 3) p hp0 hp1).E (regNs G4 clus4) = p * (1 - p) := by
  rw [show regNs G4 clus4 = fun z => regNs G4 clus4 z * 1 from funext fun z => (mul_one _).symm,
    E_regNs_mul_G4]
  ring

lemma E_regNs_G4_ne (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    (design (C := Fin 3) p hp0.le hp1.le).E (regNs G4 clus4) ≠ 0 := by
  rw [E_regNs_G4]
  have : 0 < 1 - p := by linarith
  positivity

/-- Conditional on a nonsingular draw, the draw is "only cluster 0 treated" with probability
`1 − p` and its flip with probability `p`. -/
lemma regCondE_G4 (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (f : (Fin 3 → Bool) → ℝ) :
    regCondE G4 clus4 (design (C := Fin 3) p hp0.le hp1.le) f
      = (1 - p) * f ![true, false, false] + p * f ![false, true, true] := by
  have hp : p ≠ 0 := hp0.ne'
  have h1p : 1 - p ≠ 0 := by linarith
  unfold regCondE
  rw [E_regNs_mul_G4, E_regNs_G4]
  field_simp

/-- The mean weight vector on `G4`: `m = (1 − 2p) (−1/2, 1/2, 3/2, −3/2)`. -/
theorem regWMean_G4 (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    regWMean G4 clus4 (design (C := Fin 3) p hp0.le hp1.le)
      = (1 - 2 * p) • ![-1 / 2, 1 / 2, 3 / 2, -3 / 2] := by
  funext i
  simp only [regWMean, regCondE_G4 p hp0 hp1, regW_A4.2, regW_A4', Pi.neg_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

/-- **Conditioning on `ns` shifts the treatment probabilities**: `E[D₀ | ns] = 1 − p` but
`E[D₁ | ns] = p`. -/
theorem regCondTreat_G4 (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    regCondTreat G4 clus4 (design (C := Fin 3) p hp0.le hp1.le) 0 = 1 - p
      ∧ regCondTreat G4 clus4 (design (C := Fin 3) p hp0.le hp1.le) 1 = p := by
  simp only [regCondTreat, regCondE_G4 p hp0 hp1]
  constructor <;> simp [lift, clus4]

/-- A draw with both arms nonempty is singular on `G4`, so `RegSingularOnlyEmpty` fails. -/
theorem not_singularOnlyEmpty_G4 : ¬RegSingularOnlyEmpty G4 clus4 := by
  intro h
  have := h ![true, true, false] (not_ns_G4_01 _ rfl) 0 3
  simp [lift, clus4] at this

theorem gate_G4 (α : Fin 4 → ℝ) (τd φ : ℝ) :
    gate (linearOutcome G4 α τd φ φ) = τd + φ / 2 := by
  rw [gate_linearOutcome, nbrShare_G4]
  ring

/-- **The debiased regression is biased when conditioning shifts the moments.** On `G4` with
clusters `{0, 2}, {1}, {3}`, under Bernoulli(`p`) cluster randomization and the linear exposure
model with equal spillovers, for every baseline `α`, `τ_d`, `φ` and `p ∈ (0, 1)`,
`E[τ̃ | ns] − GATE = −(1 − 2p)² (τ_d + φ/2) = −(1 − 2p)² GATE`. -/
theorem regDebiasedBias_example (α : Fin 4 → ℝ) (τd φ p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    regDebiasedBias G4 clus4 (design (C := Fin 3) p hp0.le hp1.le) (linearOutcome G4 α τd φ φ)
      = -(1 - 2 * p) ^ 2 * (τd + φ / 2) := by
  rw [regDebiasedBias_linearOutcome_raw G4 clus4 _ α τd φ (E_regNs_G4_ne p hp0 hp1)]
  simp only [Fin.sum_univ_four, regWMean, regCondTreat, regCondShare, regCondE_G4 p hp0 hp1,
    regW_A4.2, regW_A4', treatedShare_G4]
  simp [lift, clus4]
  ring

/-- `E[τ̃ | ns] = 4p(1 − p) · GATE` on `G4`. -/
theorem regCondE_regDebiased_example (α : Fin 4 → ℝ) (τd φ p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    regCondE G4 clus4 (design (C := Fin 3) p hp0.le hp1.le)
        (regDebiased G4 clus4 (design (C := Fin 3) p hp0.le hp1.le) (linearOutcome G4 α τd φ φ))
      = 4 * p * (1 - p) * gate (linearOutcome G4 α τd φ φ) := by
  have h := regDebiasedBias_example α τd φ p hp0 hp1
  unfold regDebiasedBias at h
  rw [gate_G4] at h ⊢
  linear_combination h

/-- The bias is nonzero at every `p ∈ (0, 1)` other than `1/2` when the GATE is nonzero. -/
theorem regDebiasedBias_example_ne_zero (α : Fin 4 → ℝ) (τd φ p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (hp : p ≠ 1 / 2) (hg : gate (linearOutcome G4 α τd φ φ) ≠ 0) :
    regDebiasedBias G4 clus4 (design (C := Fin 3) p hp0.le hp1.le) (linearOutcome G4 α τd φ φ)
      ≠ 0 := by
  rw [regDebiasedBias_example α τd φ p hp0 hp1]
  rw [gate_G4] at hg
  have h2 : (1 - 2 * p) ^ 2 ≠ 0 := pow_ne_zero 2 fun h => hp (by linarith)
  exact mul_ne_zero (neg_ne_zero.mpr h2) hg

end RegressionDebiasedExample

end ExperimentLib
