module

public import ExperimentLib.Papers.MasoeroEtAl.Estimators

/-!
# The variance estimator of Theorem 4.4

For a type `γ`, the paper estimates `Var(Ȳ̂γ)` from the observed `I_γ × J_γ` block of outcomes
`y_ij(γ)`: sample row means `r̂ᵢ`, column means `ĉⱼ`, the block mean `Ȳ̂γ`, the plug-in variance
components `Σ̂^B`, `Σ̂^S`, `Σ̂^{BS}`, and two residual sums `R̂^B = (1/(I_γ J_γ)) ∑∑ (y − r̂ᵢ)²`,
`R̂^S = (1/(I_γ J_γ)) ∑∑ (y − ĉⱼ)²`. Theorem 4.4 combines them into `Σ̂(γ)`.

The printed `Σ̂(γ)` divides `R̂^B` by `(J − 1)(J_γ − 1)/(J − J_γ)` and `R̂^S` by
`(I − 1)(I_γ − 1)/(I − I_γ)`. The unbiased version needs `J (J_γ − 1)/(J − J_γ)` and
`I (I_γ − 1)/(I − I_γ)`: that is the variance of a sample row mean in the paper's own proof
(Lemma A.12). This file proves the corrected estimator unbiased.

## Main definitions

* `rowHat`, `colHat`, `sigBHat`, `sigSHat`, `sigBSHat`, `resBHat`, `resSHat`: the sample
  quantities. Sums over `I_γ` and `J_γ` are written as sums over all units weighted by the
  selection indicators `1{i ∈ I_γ}`, `1{j ∈ J_γ}`.
* `sigmaHatGen DJ DI`: `Σ̂(γ)` with `DJ` and `DI` in the place of the paper's `J − 1` and
  `I − 1`; `sigmaHat` (`DJ = J`, `DI = I`) is the corrected estimator and `sigmaHatPrinted`
  (`DJ = J − 1`, `DI = I − 1`) the printed one.

## Main results

* `E_sigmaHat`: **Theorem 4.4, corrected.** `E[Σ̂(γ)] = Var(Ȳ̂γ)`.
* `E_resBHat`: the expectation of `R̂^B`, used for the counterexamples in `Bounds.lean`.
-/

@[expose] public section

open scoped BigOperators
open Finset Causalean.Experimentation.DesignBased Causalean.Experimentation.TwoStageInterference

set_option linter.unusedSectionVars false

namespace ExperimentLib.MasoeroEtAl

/-! ### A weighted-variance identity -/

/-- **Weighted sum of squares about a mean.** For [weights `w` with total `W` and values `z` with
weighted total `W z̄`](hyp:hW,hz), [`∑ w (z − z̄)² = ∑ w z² − W z̄²`](goal). -/
lemma sum_mul_sub_sq {ι : Type*} [Fintype ι] (w z : ι → ℝ) (W zb : ℝ) (hW : ∑ i, w i = W)
    (hz : ∑ i, w i * z i = W * zb) :
    ∑ i, w i * (z i - zb) ^ 2 = ∑ i, w i * z i ^ 2 - W * zb ^ 2 := by
  have h : ∀ i, w i * (z i - zb) ^ 2 = w i * z i ^ 2 - 2 * zb * (w i * z i) + zb ^ 2 * w i := by
    intro i; ring
  rw [sum_congr rfl fun i _ => h i, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hW,
    hz]
  ring

variable {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]

/-! ### Sample quantities -/

/-- The [indicator `1{i ∈ I_γ}`](goal) that [buyer `i` has a pair of type `γ` under
`w`](hyp:γ,w,i). -/
def aW (γ : Ty) (w : (B → Bool) × (S → Bool)) (i : B) : ℝ := bsel γ.b (w.1 i)

/-- The [indicator `1{j ∈ J_γ}`](goal) that [seller `j` has a pair of type `γ` under
`w`](hyp:γ,w,j). -/
def bW (γ : Ty) (w : (B → Bool) × (S → Bool)) (j : S) : ℝ := bsel γ.s (w.2 j)

/-- The [sample row mean `r̂ᵢ(γ) = (1/J_γ) ∑_{j ∈ J_γ} y_ij(γ)`](goal) for [type `γ`, buyer `i`,
assignment `w`](hyp:γ,i,w). -/
noncomputable def rowHat (JT : ℕ) (y : Ty → B → S → ℝ) (γ : Ty) (w : (B → Bool) × (S → Bool))
    (i : B) : ℝ :=
  (∑ j, bW γ w j * y γ i j) / nS S JT γ

/-- The [sample column mean `ĉⱼ(γ) = (1/I_γ) ∑_{i ∈ I_γ} y_ij(γ)`](goal) for [type `γ`, seller
`j`, assignment `w`](hyp:γ,j,w). -/
noncomputable def colHat (IT : ℕ) (y : Ty → B → S → ℝ) (γ : Ty) (w : (B → Bool) × (S → Bool))
    (j : S) : ℝ :=
  (∑ i, aW γ w i * y γ i j) / nB B IT γ

/-- The [buyer component `Σ̂^B_γ = (1/I_γ) ∑_{i ∈ I_γ} (r̂ᵢ − Ȳ̂γ)²`](goal) for [type
`γ`](hyp:γ). -/
noncomputable def sigBHat (IT JT : ℕ) (y : Ty → B → S → ℝ) (γ : Ty)
    (w : (B → Bool) × (S → Bool)) : ℝ :=
  (∑ i, aW γ w i * (rowHat JT y γ w i - ybarHat IT JT y γ w) ^ 2) / nB B IT γ

/-- The [seller component `Σ̂^S_γ = (1/J_γ) ∑_{j ∈ J_γ} (ĉⱼ − Ȳ̂γ)²`](goal) for [type
`γ`](hyp:γ). -/
noncomputable def sigSHat (IT JT : ℕ) (y : Ty → B → S → ℝ) (γ : Ty)
    (w : (B → Bool) × (S → Bool)) : ℝ :=
  (∑ j, bW γ w j * (colHat IT y γ w j - ybarHat IT JT y γ w) ^ 2) / nS S JT γ

/-- The [interaction component `Σ̂^{BS}_γ = (1/(I_γ J_γ)) ∑∑ (y − r̂ᵢ − ĉⱼ + Ȳ̂γ)²`](goal) for
[type `γ`](hyp:γ). -/
noncomputable def sigBSHat (IT JT : ℕ) (y : Ty → B → S → ℝ) (γ : Ty)
    (w : (B → Bool) × (S → Bool)) : ℝ :=
  (∑ i, ∑ j, aW γ w i * bW γ w j *
      (y γ i j - rowHat JT y γ w i - colHat IT y γ w j + ybarHat IT JT y γ w) ^ 2) /
    (nB B IT γ * nS S JT γ)

/-- The [row residual sum `R̂^B_γ = (1/(I_γ J_γ)) ∑∑ (y − r̂ᵢ)²`](goal) of Theorem 4.4, for [type
`γ`](hyp:γ). -/
noncomputable def resBHat (IT JT : ℕ) (y : Ty → B → S → ℝ) (γ : Ty)
    (w : (B → Bool) × (S → Bool)) : ℝ :=
  (∑ i, ∑ j, aW γ w i * bW γ w j * (y γ i j - rowHat JT y γ w i) ^ 2) /
    (nB B IT γ * nS S JT γ)

/-- The [column residual sum `R̂^S_γ = (1/(I_γ J_γ)) ∑∑ (y − ĉⱼ)²`](goal) of Theorem 4.4, for
[type `γ`](hyp:γ). -/
noncomputable def resSHat (IT JT : ℕ) (y : Ty → B → S → ℝ) (γ : Ty)
    (w : (B → Bool) × (S → Bool)) : ℝ :=
  (∑ i, ∑ j, aW γ w i * bW γ w j * (y γ i j - colHat IT y γ w j) ^ 2) /
    (nB B IT γ * nS S JT γ)

/-- The [estimator `Σ̂(γ)` of Theorem 4.4 with `DJ`, `DI` in place of `J − 1`, `I − 1`](goal)
in the two correction terms, for [type `γ`](hyp:γ):
`(α^B Σ̂^B + α^S Σ̂^S + α^B α^S Σ̂^{BS})/(1 − α^B − α^S + α^B α^S)
 − α^B/(1 − α^B) · R̂^B (J − J_γ)/((J_γ − 1) DJ)
 − α^S/(1 − α^S) · R̂^S (I − I_γ)/((I_γ − 1) DI)`. -/
noncomputable def sigmaHatGen (DJ DI : ℝ) (IT JT : ℕ) (y : Ty → B → S → ℝ) (γ : Ty)
    (w : (B → Bool) × (S → Bool)) : ℝ :=
  (alphaB B IT γ * sigBHat IT JT y γ w + alphaS S JT γ * sigSHat IT JT y γ w +
      alphaB B IT γ * alphaS S JT γ * sigBSHat IT JT y γ w) /
      (1 - alphaB B IT γ - alphaS S JT γ + alphaB B IT γ * alphaS S JT γ) -
    alphaB B IT γ / (1 - alphaB B IT γ) * resBHat IT JT y γ w *
      (((Fintype.card S : ℝ) - nS S JT γ) / (nS S JT γ - 1) / DJ) -
    alphaS S JT γ / (1 - alphaS S JT γ) * resSHat IT JT y γ w *
      (((Fintype.card B : ℝ) - nB B IT γ) / (nB B IT γ - 1) / DI)

/-- The [corrected estimator `Σ̂(γ)`](goal): `DJ = J`, `DI = I`, for [type `γ`](hyp:γ). -/
noncomputable def sigmaHat (IT JT : ℕ) (y : Ty → B → S → ℝ) (γ : Ty)
    (w : (B → Bool) × (S → Bool)) : ℝ :=
  sigmaHatGen (Fintype.card S) (Fintype.card B) IT JT y γ w

/-- The [estimator `Σ̂(γ)` as printed in Theorem 4.4](goal): `DJ = J − 1`, `DI = I − 1`, for
[type `γ`](hyp:γ). -/
noncomputable def sigmaHatPrinted (IT JT : ℕ) (y : Ty → B → S → ℝ) (γ : Ty)
    (w : (B → Bool) × (S → Bool)) : ℝ :=
  sigmaHatGen ((Fintype.card S : ℝ) - 1) ((Fintype.card B : ℝ) - 1) IT JT y γ w

/-! ### The four statistics the sample quantities reduce to -/

/-- [`T₁ = ∑_{i ∈ I_γ} r̂ᵢ²`](goal), for [type `γ`](hyp:γ). -/
noncomputable def T1 (JT : ℕ) (y : Ty → B → S → ℝ) (γ : Ty) (w : (B → Bool) × (S → Bool)) : ℝ :=
  ∑ i, aW γ w i * rowHat JT y γ w i ^ 2

/-- [`T₂ = ∑_{j ∈ J_γ} ĉⱼ²`](goal), for [type `γ`](hyp:γ). -/
noncomputable def T2 (IT : ℕ) (y : Ty → B → S → ℝ) (γ : Ty) (w : (B → Bool) × (S → Bool)) : ℝ :=
  ∑ j, bW γ w j * colHat IT y γ w j ^ 2

/-- [`T₄ = ∑_{i ∈ I_γ} ∑_{j ∈ J_γ} y_ij(γ)²`](goal), for [type `γ`](hyp:γ). -/
def T4 (y : Ty → B → S → ℝ) (γ : Ty) (w : (B → Bool) × (S → Bool)) : ℝ :=
  twoStat γ.b γ.s (fun i j => y γ i j ^ 2) w

section Support

variable {IT JT : ℕ} (hint : Interior B S IT JT) (y : Ty → B → S → ℝ) (γ : Ty)
  {wb : B → Bool} {ws : S → Bool} (hwb : (crdOn IT hint.hI).p wb ≠ 0)
  (hws : (crdOn JT hint.hJ).p ws ≠ 0)
include hint hwb hws

/-- [`∑ᵢ 1{i ∈ I_γ} = I_γ`](goal) on [the support](hyp:hwb). -/
lemma sum_aW : ∑ i, aW γ (wb, ws) i = nB B IT γ := sum_bsel_of_supp IT hint.hI γ.b wb hwb

/-- [`∑ⱼ 1{j ∈ J_γ} = J_γ`](goal) on [the support](hyp:hws). -/
lemma sum_bW : ∑ j, bW γ (wb, ws) j = nS S JT γ := sum_bsel_of_supp JT hint.hJ γ.s ws hws

omit hwb hws in
/-- [The numerator of `Ȳ̂γ` in indicator form](goal), for [any assignment](hyp:w). -/
lemma twoStat_eq_aW_bW (w : (B → Bool) × (S → Bool)) :
    twoStat γ.b γ.s (y γ) w = ∑ i, ∑ j, aW γ w i * bW γ w j * y γ i j := rfl

omit hwb hws in
/-- [`∑_{i ∈ I_γ} r̂ᵢ = I_γ Ȳ̂γ`](goal), for [any assignment](hyp:w). -/
lemma sum_aW_rowHat (w : (B → Bool) × (S → Bool)) :
    ∑ i, aW γ w i * rowHat JT y γ w i = nB B IT γ * ybarHat IT JT y γ w := by
  have h1 := (hint.nB_pos γ).ne'
  have h2 := (hint.nS_pos γ).ne'
  have h : ∑ i, aW γ w i * rowHat JT y γ w i = twoStat γ.b γ.s (y γ) w / nS S JT γ := by
    simp only [rowHat, twoStat, mul_div_assoc', ← sum_div, mul_sum, aW, bW]
    congr 1
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [h, ybarHat]
  field_simp

omit hwb hws in
/-- [`∑_{j ∈ J_γ} ĉⱼ = J_γ Ȳ̂γ`](goal), for [any assignment](hyp:w). -/
lemma sum_bW_colHat (w : (B → Bool) × (S → Bool)) :
    ∑ j, bW γ w j * colHat IT y γ w j = nS S JT γ * ybarHat IT JT y γ w := by
  have h1 := (hint.nB_pos γ).ne'
  have h2 := (hint.nS_pos γ).ne'
  have h : ∑ j, bW γ w j * colHat IT y γ w j = twoStat γ.b γ.s (y γ) w / nB B IT γ := by
    simp only [colHat, twoStat, mul_div_assoc', ← sum_div, mul_sum, aW, bW]
    rw [sum_comm]
    congr 1
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [h, ybarHat]
  field_simp

/-- [`Σ̂^B = T₁/I_γ − Ȳ̂²`](goal) on [the support](hyp:hwb,hws). -/
lemma sigBHat_eq : sigBHat IT JT y γ (wb, ws) =
    T1 JT y γ (wb, ws) / nB B IT γ - ybarHat IT JT y γ (wb, ws) ^ 2 := by
  have h1 := (hint.nB_pos γ).ne'
  unfold sigBHat T1
  rw [sum_mul_sub_sq _ _ (nB B IT γ) _ (sum_aW hint γ hwb hws) (sum_aW_rowHat hint y γ _)]
  field_simp

/-- [`Σ̂^S = T₂/J_γ − Ȳ̂²`](goal) on [the support](hyp:hwb,hws). -/
lemma sigSHat_eq : sigSHat IT JT y γ (wb, ws) =
    T2 IT y γ (wb, ws) / nS S JT γ - ybarHat IT JT y γ (wb, ws) ^ 2 := by
  have h1 := (hint.nS_pos γ).ne'
  unfold sigSHat T2
  rw [sum_mul_sub_sq _ _ (nS S JT γ) _ (sum_bW hint γ hwb hws) (sum_bW_colHat hint y γ _)]
  field_simp

/-- [`R̂^B = T₄/(I_γ J_γ) − T₁/I_γ`](goal) on [the support](hyp:hwb,hws). -/
lemma resBHat_eq : resBHat IT JT y γ (wb, ws) =
    T4 y γ (wb, ws) / (nB B IT γ * nS S JT γ) - T1 JT y γ (wb, ws) / nB B IT γ := by
  have h1 := (hint.nB_pos γ).ne'
  have h2 := (hint.nS_pos γ).ne'
  have hrow : ∀ i, ∑ j, aW γ (wb, ws) i * bW γ (wb, ws) j *
      (y γ i j - rowHat JT y γ (wb, ws) i) ^ 2 =
      aW γ (wb, ws) i * ∑ j, bW γ (wb, ws) j * y γ i j ^ 2 -
        nS S JT γ * (aW γ (wb, ws) i * rowHat JT y γ (wb, ws) i ^ 2) := by
    intro i
    have hz : ∑ j, bW γ (wb, ws) j * y γ i j = nS S JT γ * rowHat JT y γ (wb, ws) i := by
      simp only [rowHat]; field_simp
    have := sum_mul_sub_sq _ _ _ _ (sum_bW hint γ hwb hws) hz
    calc ∑ j, aW γ (wb, ws) i * bW γ (wb, ws) j * (y γ i j - rowHat JT y γ (wb, ws) i) ^ 2
        = aW γ (wb, ws) i * ∑ j, bW γ (wb, ws) j * (y γ i j - rowHat JT y γ (wb, ws) i) ^ 2 := by
          rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
      _ = _ := by rw [this]; ring
  unfold resBHat T4 T1
  rw [sum_congr rfl fun i _ => hrow i, sum_sub_distrib, ← mul_sum]
  have h4 : ∑ i, aW γ (wb, ws) i * ∑ j, bW γ (wb, ws) j * y γ i j ^ 2 =
      twoStat γ.b γ.s (fun i j => y γ i j ^ 2) (wb, ws) := by
    unfold twoStat
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]; exact sum_congr rfl fun j _ => by simp only [aW, bW]; ring
  rw [h4]
  field_simp

/-- [`R̂^S = T₄/(I_γ J_γ) − T₂/J_γ`](goal) on [the support](hyp:hwb,hws). -/
lemma resSHat_eq : resSHat IT JT y γ (wb, ws) =
    T4 y γ (wb, ws) / (nB B IT γ * nS S JT γ) - T2 IT y γ (wb, ws) / nS S JT γ := by
  have h1 := (hint.nB_pos γ).ne'
  have h2 := (hint.nS_pos γ).ne'
  have hcol : ∀ j, ∑ i, aW γ (wb, ws) i * bW γ (wb, ws) j *
      (y γ i j - colHat IT y γ (wb, ws) j) ^ 2 =
      bW γ (wb, ws) j * ∑ i, aW γ (wb, ws) i * y γ i j ^ 2 -
        nB B IT γ * (bW γ (wb, ws) j * colHat IT y γ (wb, ws) j ^ 2) := by
    intro j
    have hz : ∑ i, aW γ (wb, ws) i * y γ i j = nB B IT γ * colHat IT y γ (wb, ws) j := by
      simp only [colHat]; field_simp
    have := sum_mul_sub_sq _ _ _ _ (sum_aW hint γ hwb hws) hz
    calc ∑ i, aW γ (wb, ws) i * bW γ (wb, ws) j * (y γ i j - colHat IT y γ (wb, ws) j) ^ 2
        = bW γ (wb, ws) j * ∑ i, aW γ (wb, ws) i * (y γ i j - colHat IT y γ (wb, ws) j) ^ 2 := by
          rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
      _ = _ := by rw [this]; ring
  unfold resSHat T4 T2
  rw [sum_comm, sum_congr rfl fun j _ => hcol j, sum_sub_distrib, ← mul_sum]
  have h4 : ∑ j, bW γ (wb, ws) j * ∑ i, aW γ (wb, ws) i * y γ i j ^ 2 =
      twoStat γ.b γ.s (fun i j => y γ i j ^ 2) (wb, ws) := by
    unfold twoStat
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]; exact sum_congr rfl fun i _ => by simp only [aW, bW]; ring
  rw [h4]
  field_simp

/-- [`Σ̂^{BS} = R̂^B − Σ̂^S`](goal) on [the support](hyp:hwb,hws). -/
lemma sigBSHat_eq : sigBSHat IT JT y γ (wb, ws) =
    resBHat IT JT y γ (wb, ws) - sigSHat IT JT y γ (wb, ws) := by
  have h1 := (hint.nB_pos γ).ne'
  have h2 := (hint.nS_pos γ).ne'
  have hcol : ∀ j, ∑ i, aW γ (wb, ws) i * bW γ (wb, ws) j *
      (y γ i j - rowHat JT y γ (wb, ws) i - colHat IT y γ (wb, ws) j +
        ybarHat IT JT y γ (wb, ws)) ^ 2 =
      ∑ i, aW γ (wb, ws) i * bW γ (wb, ws) j * (y γ i j - rowHat JT y γ (wb, ws) i) ^ 2 -
        nB B IT γ * (bW γ (wb, ws) j *
          (colHat IT y γ (wb, ws) j - ybarHat IT JT y γ (wb, ws)) ^ 2) := by
    intro j
    have hlin : ∑ i, aW γ (wb, ws) i * (y γ i j - rowHat JT y γ (wb, ws) i) =
        nB B IT γ * (colHat IT y γ (wb, ws) j - ybarHat IT JT y γ (wb, ws)) := by
      rw [show (∑ i, aW γ (wb, ws) i * (y γ i j - rowHat JT y γ (wb, ws) i)) =
          ∑ i, aW γ (wb, ws) i * y γ i j - ∑ i, aW γ (wb, ws) i * rowHat JT y γ (wb, ws) i by
        rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring]
      rw [sum_aW_rowHat hint y γ (wb, ws)]
      simp only [colHat]; field_simp
    have hexp : ∀ i, aW γ (wb, ws) i * bW γ (wb, ws) j *
        (y γ i j - rowHat JT y γ (wb, ws) i - colHat IT y γ (wb, ws) j +
          ybarHat IT JT y γ (wb, ws)) ^ 2 =
        aW γ (wb, ws) i * bW γ (wb, ws) j * (y γ i j - rowHat JT y γ (wb, ws) i) ^ 2 -
          2 * bW γ (wb, ws) j * (colHat IT y γ (wb, ws) j - ybarHat IT JT y γ (wb, ws)) *
            (aW γ (wb, ws) i * (y γ i j - rowHat JT y γ (wb, ws) i)) +
          bW γ (wb, ws) j * (colHat IT y γ (wb, ws) j - ybarHat IT JT y γ (wb, ws)) ^ 2 *
            aW γ (wb, ws) i := by
      intro i; ring
    rw [sum_congr rfl fun i _ => hexp i, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
      hlin, sum_aW hint γ hwb hws]
    ring
  unfold sigBSHat resBHat sigSHat
  rw [sum_comm, sum_congr rfl fun j _ => hcol j, sum_sub_distrib, ← mul_sum, sum_comm]
  field_simp

end Support

/-! ### Expectations of the four statistics -/

section Expectations

variable {IT JT : ℕ} (hint : Interior B S IT JT) (y : Ty → B → S → ℝ) (γ : Ty)
include hint

omit hint in
/-- [`r̂ᵢ` is a seller-side linear statistic over `J_γ`](goal), for [any assignment](hyp:w). -/
lemma rowHat_eq_linStat (w : (B → Bool) × (S → Bool)) (i : B) :
    rowHat JT y γ w i = linStat γ.s (y γ i) w.2 / nS S JT γ := rfl

omit hint in
/-- [`ĉⱼ` is a buyer-side linear statistic over `I_γ`](goal), for [any assignment](hyp:w). -/
lemma colHat_eq_linStat (w : (B → Bool) × (S → Bool)) (j : S) :
    colHat IT y γ w j = linStat γ.b (fun i => y γ i j) w.1 / nB B IT γ := rfl

/-- [`E[T₁] = π_B (κ_S (Q₀ − Q_B/J) + π_S² Q_B)/J_γ²`](goal) under [the SMRD](hyp:hint). -/
theorem E_T1 : (smrd IT JT hint.hI hint.hJ).E (T1 JT y γ) =
    piSide (Fintype.card B) IT γ.b *
      (kap (Fintype.card S) JT * (P0 (y γ) (y γ) - PB (y γ) (y γ) / Fintype.card S) +
        piSide (Fintype.card S) JT γ.s ^ 2 * PB (y γ) (y γ)) / nS S JT γ ^ 2 := by
  have hS2 : 2 ≤ Fintype.card S := by exact_mod_cast hint.card_S_ge
  rw [E_smrd]
  have hin : ∀ wb, (crdOn JT hint.hJ).E (fun ws => T1 JT y γ (wb, ws)) =
      linStat γ.b (fun i => (kap (Fintype.card S) JT * (∑ j, y γ i j * y γ i j -
        (∑ j, y γ i j) * (∑ j, y γ i j) / Fintype.card S) +
        piSide (Fintype.card S) JT γ.s * piSide (Fintype.card S) JT γ.s *
          (∑ j, y γ i j) * (∑ j, y γ i j)) / nS S JT γ ^ 2) wb := by
    intro wb
    simp only [T1, rowHat_eq_linStat, div_pow, linStat, aW]
    rw [FiniteDesign.E_sum]
    refine sum_congr rfl fun i _ => ?_
    have hfun : (fun ws : S → Bool => bsel γ.b (wb i) *
        ((∑ j, bsel γ.s (ws j) * y γ i j) ^ 2 / nS S JT γ ^ 2)) =
        fun ws => bsel γ.b (wb i) / nS S JT γ ^ 2 *
          (linStat γ.s (y γ i) ws * linStat γ.s (y γ i) ws) := by
      funext ws; simp only [linStat]; ring
    rw [hfun, FiniteDesign.E_const_mul, E_linStat_mul JT hint.hJ hS2]
    simp only [sgn, ite_true]
    ring
  rw [FiniteDesign.E_congr _ hin, E_linStat]
  have hf : ∀ i, (kap (Fintype.card S) JT * (∑ j, y γ i j * y γ i j -
        (∑ j, y γ i j) * (∑ j, y γ i j) / Fintype.card S) +
        piSide (Fintype.card S) JT γ.s * piSide (Fintype.card S) JT γ.s *
          (∑ j, y γ i j) * (∑ j, y γ i j)) / nS S JT γ ^ 2 =
      kap (Fintype.card S) JT / nS S JT γ ^ 2 * (∑ j, y γ i j * y γ i j) +
        ((piSide (Fintype.card S) JT γ.s * piSide (Fintype.card S) JT γ.s -
          kap (Fintype.card S) JT / Fintype.card S) / nS S JT γ ^ 2) *
          ((∑ j, y γ i j) * (∑ j, y γ i j)) := by
    intro i; ring
  rw [sum_congr rfl fun i _ => hf i, sum_add_distrib, ← mul_sum, ← mul_sum]
  unfold P0 PB
  ring

/-- [`E[T₂] = π_S (κ_B (Q₀ − Q_S/I) + π_B² Q_S)/I_γ²`](goal) under [the SMRD](hyp:hint). -/
theorem E_T2 : (smrd IT JT hint.hI hint.hJ).E (T2 IT y γ) =
    piSide (Fintype.card S) JT γ.s *
      (kap (Fintype.card B) IT * (P0 (y γ) (y γ) - PS (y γ) (y γ) / Fintype.card B) +
        piSide (Fintype.card B) IT γ.b ^ 2 * PS (y γ) (y γ)) / nB B IT γ ^ 2 := by
  have hB2 : 2 ≤ Fintype.card B := by exact_mod_cast hint.card_B_ge
  rw [E_smrd]
  have hin : ∀ wb, (crdOn JT hint.hJ).E (fun ws => T2 IT y γ (wb, ws)) =
      piSide (Fintype.card S) JT γ.s *
        ∑ j, linStat γ.b (fun i => y γ i j) wb ^ 2 / nB B IT γ ^ 2 := by
    intro wb
    have : (fun ws => T2 IT y γ (wb, ws)) =
        linStat γ.s (fun j => linStat γ.b (fun i => y γ i j) wb ^ 2 / nB B IT γ ^ 2) := by
      funext ws
      simp only [T2, colHat_eq_linStat, div_pow, linStat, bW]
    rw [this, E_linStat]
  rw [FiniteDesign.E_congr _ hin, FiniteDesign.E_const_mul, FiniteDesign.E_sum]
  have hj : ∀ j, (crdOn IT hint.hI).E (fun wb => linStat γ.b (fun i => y γ i j) wb ^ 2 /
      nB B IT γ ^ 2) =
      (kap (Fintype.card B) IT * (∑ i, y γ i j * y γ i j -
        (∑ i, y γ i j) * (∑ i, y γ i j) / Fintype.card B) +
        piSide (Fintype.card B) IT γ.b * piSide (Fintype.card B) IT γ.b *
          (∑ i, y γ i j) * (∑ i, y γ i j)) / nB B IT γ ^ 2 := by
    intro j
    have hfun : (fun wb => linStat γ.b (fun i => y γ i j) wb ^ 2 / nB B IT γ ^ 2) =
        fun wb => (nB B IT γ ^ 2)⁻¹ *
          (linStat γ.b (fun i => y γ i j) wb * linStat γ.b (fun i => y γ i j) wb) := by
      funext wb; ring
    rw [hfun, FiniteDesign.E_const_mul, E_linStat_mul IT hint.hI hB2]
    simp only [sgn, ite_true]
    ring
  have hf : ∀ j, (kap (Fintype.card B) IT * (∑ i, y γ i j * y γ i j -
        (∑ i, y γ i j) * (∑ i, y γ i j) / Fintype.card B) +
        piSide (Fintype.card B) IT γ.b * piSide (Fintype.card B) IT γ.b *
          (∑ i, y γ i j) * (∑ i, y γ i j)) / nB B IT γ ^ 2 =
      kap (Fintype.card B) IT / nB B IT γ ^ 2 * (∑ i, y γ i j * y γ i j) +
        ((piSide (Fintype.card B) IT γ.b * piSide (Fintype.card B) IT γ.b -
          kap (Fintype.card B) IT / Fintype.card B) / nB B IT γ ^ 2) *
          ((∑ i, y γ i j) * (∑ i, y γ i j)) := by
    intro j; ring
  rw [sum_congr rfl fun j _ => hj j, sum_congr rfl fun j _ => hf j, sum_add_distrib, ← mul_sum,
    ← mul_sum]
  unfold P0 PS
  rw [sum_comm (f := fun j i => y γ i j * y γ i j)]
  ring

/-- [`E[T₄] = π_B π_S Q₀`](goal) under [the SMRD](hyp:hint). -/
theorem E_T4 : (smrd IT JT hint.hI hint.hJ).E (T4 y γ) =
    piSide (Fintype.card B) IT γ.b * piSide (Fintype.card S) JT γ.s * P0 (y γ) (y γ) := by
  unfold T4
  rw [E_twoStat]
  simp only [P0, sq]

/-- [`E[Ȳ̂γ²]`](goal) in terms of the four basic sums, under [the SMRD](hyp:hint). -/
theorem E_ybarHat_sq : (smrd IT JT hint.hI hint.hJ).E (fun w => ybarHat IT JT y γ w ^ 2) =
    (kap (Fintype.card S) JT *
          (kap (Fintype.card B) IT * (P0 (y γ) (y γ) - PS (y γ) (y γ) / Fintype.card B) +
              piSide (Fintype.card B) IT γ.b ^ 2 * PS (y γ) (y γ) -
            (kap (Fintype.card B) IT * (PB (y γ) (y γ) - PT (y γ) (y γ) / Fintype.card B) +
                piSide (Fintype.card B) IT γ.b ^ 2 * PT (y γ) (y γ)) /
              Fintype.card S) +
        piSide (Fintype.card S) JT γ.s ^ 2 *
          (kap (Fintype.card B) IT * (PB (y γ) (y γ) - PT (y γ) (y γ) / Fintype.card B) +
            piSide (Fintype.card B) IT γ.b ^ 2 * PT (y γ) (y γ))) /
      (nB B IT γ * nS S JT γ) ^ 2 := by
  have hB2 : 2 ≤ Fintype.card B := by exact_mod_cast hint.card_B_ge
  have hS2 : 2 ≤ Fintype.card S := by exact_mod_cast hint.card_S_ge
  have : (fun w => ybarHat IT JT y γ w ^ 2) = fun w =>
      twoStat γ.b γ.s (y γ) w * twoStat γ.b γ.s (y γ) w * ((nB B IT γ * nS S JT γ) ^ 2)⁻¹ := by
    funext w; simp only [ybarHat]; ring
  rw [this, FiniteDesign.E_mul_const, E_twoStat_mul IT JT hint.hI hint.hJ hB2 hS2]
  simp only [sgn, ite_true, one_mul]
  ring

end Expectations

/-- [The linear combination of `T₁`, `T₂`, `Ȳ̂²`, `T₄`](goal) that `Σ̂_{DJ,DI}(γ)` equals on the
support, for [type `γ`](hyp:γ). -/
noncomputable def sigmaHatLin (DJ DI : ℝ) (IT JT : ℕ) (y : Ty → B → S → ℝ) (γ : Ty)
    (w : (B → Bool) × (S → Bool)) : ℝ :=
    (alphaB B IT γ * (T1 JT y γ w / nB B IT γ - ybarHat IT JT y γ w ^ 2) +
        alphaS S JT γ * (T2 IT y γ w / nS S JT γ - ybarHat IT JT y γ w ^ 2) +
        alphaB B IT γ * alphaS S JT γ *
          (T4 y γ w / (nB B IT γ * nS S JT γ) - T1 JT y γ w / nB B IT γ -
            (T2 IT y γ w / nS S JT γ - ybarHat IT JT y γ w ^ 2))) /
        (1 - alphaB B IT γ - alphaS S JT γ + alphaB B IT γ * alphaS S JT γ) -
      alphaB B IT γ / (1 - alphaB B IT γ) *
        (T4 y γ w / (nB B IT γ * nS S JT γ) - T1 JT y γ w / nB B IT γ) *
        (((Fintype.card S : ℝ) - nS S JT γ) / (nS S JT γ - 1) / DJ) -
      alphaS S JT γ / (1 - alphaS S JT γ) *
        (T4 y γ w / (nB B IT γ * nS S JT γ) - T2 IT y γ w / nS S JT γ) *
        (((Fintype.card B : ℝ) - nB B IT γ) / (nB B IT γ - 1) / DI)

/-! ### Theorem 4.4 -/

section Theorem

variable {IT JT : ℕ} (hint : Interior B S IT JT) (y : Ty → B → S → ℝ) (γ : Ty)
include hint

/-- [`1 − α^B_γ = I(I_γ − 1)/(I_γ(I − 1))`](goal) under [an SMRD](hyp:hint). -/
lemma one_sub_alphaB : 1 - alphaB B IT γ = (Fintype.card B : ℝ) * (nB B IT γ - 1) /
    (nB B IT γ * ((Fintype.card B : ℝ) - 1)) := by
  have h1 := (hint.nB_pos γ).ne'
  have h2 : (Fintype.card B : ℝ) - 1 ≠ 0 := by linarith [hint.card_B_ge]
  unfold alphaB; field_simp; ring

/-- [`1 − α^S_γ = J(J_γ − 1)/(J_γ(J − 1))`](goal) under [an SMRD](hyp:hint). -/
lemma one_sub_alphaS : 1 - alphaS S JT γ = (Fintype.card S : ℝ) * (nS S JT γ - 1) /
    (nS S JT γ * ((Fintype.card S : ℝ) - 1)) := by
  have h1 := (hint.nS_pos γ).ne'
  have h2 : (Fintype.card S : ℝ) - 1 ≠ 0 := by linarith [hint.card_S_ge]
  unfold alphaS; field_simp; ring

/-- [On the support, `Σ̂_{DJ,DI}(γ)` equals `sigmaHatLin`](goal), for [an SMRD](hyp:hint). -/
lemma sigmaHatGen_eq_supp (DJ DI : ℝ) {wb : B → Bool} {ws : S → Bool}
    (hwb : (crdOn IT hint.hI).p wb ≠ 0) (hws : (crdOn JT hint.hJ).p ws ≠ 0) :
    sigmaHatGen DJ DI IT JT y γ (wb, ws) = sigmaHatLin DJ DI IT JT y γ (wb, ws) := by
  unfold sigmaHatLin
  unfold sigmaHatGen
  rw [sigBSHat_eq hint y γ hwb hws, resBHat_eq hint y γ hwb hws, sigBHat_eq hint y γ hwb hws,
    sigSHat_eq hint y γ hwb hws, resSHat_eq hint y γ hwb hws]

/-- [`E[Σ̂_{DJ,DI}(γ)]` as the same combination of `E[T₁]`, `E[T₂]`, `E[Ȳ̂²]`, `E[T₄]`](goal),
under [an SMRD](hyp:hint). -/
lemma E_sigmaHatGen (DJ DI : ℝ) :
    (smrd IT JT hint.hI hint.hJ).E (sigmaHatGen DJ DI IT JT y γ) =
      (alphaB B IT γ * ((smrd IT JT hint.hI hint.hJ).E (T1 JT y γ) / nB B IT γ -
            (smrd IT JT hint.hI hint.hJ).E (fun w => ybarHat IT JT y γ w ^ 2)) +
          alphaS S JT γ * ((smrd IT JT hint.hI hint.hJ).E (T2 IT y γ) / nS S JT γ -
            (smrd IT JT hint.hI hint.hJ).E (fun w => ybarHat IT JT y γ w ^ 2)) +
          alphaB B IT γ * alphaS S JT γ *
            ((smrd IT JT hint.hI hint.hJ).E (T4 y γ) / (nB B IT γ * nS S JT γ) -
              (smrd IT JT hint.hI hint.hJ).E (T1 JT y γ) / nB B IT γ -
              ((smrd IT JT hint.hI hint.hJ).E (T2 IT y γ) / nS S JT γ -
                (smrd IT JT hint.hI hint.hJ).E (fun w => ybarHat IT JT y γ w ^ 2)))) /
          (1 - alphaB B IT γ - alphaS S JT γ + alphaB B IT γ * alphaS S JT γ) -
        alphaB B IT γ / (1 - alphaB B IT γ) *
          ((smrd IT JT hint.hI hint.hJ).E (T4 y γ) / (nB B IT γ * nS S JT γ) -
            (smrd IT JT hint.hI hint.hJ).E (T1 JT y γ) / nB B IT γ) *
          (((Fintype.card S : ℝ) - nS S JT γ) / (nS S JT γ - 1) / DJ) -
        alphaS S JT γ / (1 - alphaS S JT γ) *
          ((smrd IT JT hint.hI hint.hJ).E (T4 y γ) / (nB B IT γ * nS S JT γ) -
            (smrd IT JT hint.hI hint.hJ).E (T2 IT y γ) / nS S JT γ) *
          (((Fintype.card B : ℝ) - nB B IT γ) / (nB B IT γ - 1) / DI) := by
  rw [E_smrd_congr_supp IT JT hint.hI hint.hJ
    (fun wb ws hwb hws => sigmaHatGen_eq_supp hint y γ DJ DI hwb hws)]
  unfold sigmaHatLin
  set a := alphaB B IT γ
  set b := alphaS S JT γ
  set n := nB B IT γ
  set m := nS S JT γ
  set cJ := ((Fintype.card S : ℝ) - m) / (m - 1) / DJ
  set cI := ((Fintype.card B : ℝ) - n) / (n - 1) / DI
  set q := 1 - a - b + a * b
  have hlin : ∀ w : (B → Bool) × (S → Bool),
      (a * (T1 JT y γ w / n - ybarHat IT JT y γ w ^ 2) +
          b * (T2 IT y γ w / m - ybarHat IT JT y γ w ^ 2) +
          a * b * (T4 y γ w / (n * m) - T1 JT y γ w / n -
            (T2 IT y γ w / m - ybarHat IT JT y γ w ^ 2))) / q -
        a / (1 - a) * (T4 y γ w / (n * m) - T1 JT y γ w / n) * cJ -
        b / (1 - b) * (T4 y γ w / (n * m) - T2 IT y γ w / m) * cI =
      ((a - a * b) / (n * q) + a / (1 - a) * cJ / n) * T1 JT y γ w +
        (((b - a * b) / (m * q) + b / (1 - b) * cI / m) * T2 IT y γ w +
        (((-a - b + a * b) / q) * ybarHat IT JT y γ w ^ 2 +
        (a * b / (n * m * q) - a / (1 - a) * cJ / (n * m) - b / (1 - b) * cI / (n * m)) *
          T4 y γ w)) := by
    intro w; ring_nf
  rw [FiniteDesign.E_congr _ hlin]
  simp only [FiniteDesign.E_add, FiniteDesign.E_const_mul]
  ring_nf

/-- **Theorem 4.4 (corrected).** Under [an SMRD with `0 < I_T < I`, `0 < J_T < J`, and at least
two buyers and two sellers of type `γ`](hyp:hint,hn,hm), [the corrected estimator is unbiased:
`E[Σ̂(γ)] = Var(Ȳ̂γ)`](goal). -/
theorem E_sigmaHat (hn : 2 ≤ nB B IT γ) (hm : 2 ≤ nS S JT γ) :
    (smrd IT JT hint.hI hint.hJ).E (sigmaHat IT JT y γ) =
      (smrd IT JT hint.hI hint.hJ).Var (ybarHat IT JT y γ) := by
  have hB2 := hint.card_B_ge
  have hS2 := hint.card_S_ge
  have hB0 : (Fintype.card B : ℝ) ≠ 0 := by linarith
  have hS0 : (Fintype.card S : ℝ) ≠ 0 := by linarith
  unfold sigmaHat
  rw [E_sigmaHatGen hint y γ, E_T1 hint y γ, E_T2 hint y γ, E_ybarHat_sq hint y γ,
    E_T4 hint y γ, Var_ybarHat hint, sigB, sigS, sigBS, crossB_eq hB0 hS0, crossS_eq hB0 hS0,
    crossBS_eq hB0 hS0]
  have hq : 1 - alphaB B IT γ - alphaS S JT γ + alphaB B IT γ * alphaS S JT γ =
      (1 - alphaB B IT γ) * (1 - alphaS S JT γ) := by ring
  rw [hq, one_sub_alphaB hint γ, one_sub_alphaS hint γ, piSide_eq_cnt, piSide_eq_cnt,
    kap_eq_cnt (Fintype.card B) IT γ.b, kap_eq_cnt (Fintype.card S) JT γ.s]
  have hnB : cnt (Fintype.card B) IT γ.b = nB B IT γ := rfl
  have hnS : cnt (Fintype.card S) JT γ.s = nS S JT γ := rfl
  rw [hnB, hnS]
  unfold alphaB alphaS
  generalize P0 (y γ) (y γ) = Q0
  generalize PB (y γ) (y γ) = QB
  generalize PS (y γ) (y γ) = QS
  generalize PT (y γ) (y γ) = QT
  generalize nB B IT γ = n at *
  generalize nS S JT γ = m at *
  generalize (Fintype.card B : ℝ) = I at *
  generalize (Fintype.card S : ℝ) = J at *
  have hI1 : I - 1 ≠ 0 := by linarith
  have hJ1 : J - 1 ≠ 0 := by linarith
  have hn0 : n ≠ 0 := by linarith
  have hm0 : m ≠ 0 := by linarith
  have hn1 : n - 1 ≠ 0 := by linarith
  have hm1 : m - 1 ≠ 0 := by linarith
  field_simp
  ring

end Theorem

end ExperimentLib.MasoeroEtAl
