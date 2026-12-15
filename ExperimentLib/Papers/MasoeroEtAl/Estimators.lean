module

public import ExperimentLib.Papers.MasoeroEtAl.Setting
public import ExperimentLib.Papers.MasoeroEtAl.Moments

/-!
# Type estimators of an SMRD: unbiasedness and exact covariances

Under local interference and an SMRD, the outcome of pair `(i, j)` is `y_ij(γ)` for its type `γ`
(Lemma 3.5). The type estimator `Ȳ̂(γ)` averages `y_ij(γ)` over the `I_γ J_γ` pairs of type `γ`
(eq. (10)). This file proves Lemma 4.1 and Theorem 4.2 (unbiasedness), Lemma A.7 (the variance)
and Theorem A.9 (all covariances), and shows that Theorem 4.3 as printed in the main text and the
`(ib, cc)`, `(tt, is)` and `(is, cc)` formulas of Lemma A.8 are false.

## Main definitions

* `mu`, `rowMean`, `colMean`, `dB`, `dS`, `dBS`: the population mean and the buyer, seller and
  interaction deviations of a table `x : B → S → ℝ` (§4.3).
* `crossB`, `crossS`, `crossBS`; `sigB`, `sigS`, `sigBS`; `xiB`, `xiS`, `xiBS`; `zetaB`, `zetaS`,
  `zetaBS`: the paper's `Σ^x_γ`, `ξ^x_{γ,γ'}` and `ζ^x_{γ,γ'}`, and the cross moments they reduce
  to.
* `nB`, `nS`, `alphaB`, `alphaS`, `nuB`, `nuS`: `I_γ`, `J_γ`, `α^B_γ`, `α^S_γ`, `ν^B_{γ,γ'}`,
  `ν^S_{γ,γ'}` (Theorem 4.3).
* `ybarHat`, `tau`, `tauHat`: the type estimator, the estimand `τ(β)` and its plug-in estimator.
* `printedCov`: the right-hand side of Theorem 4.3 as printed; `printedCovA8IbCc`,
  `printedCovA8TtIs`, `printedCovA8IsCc`: three formulas of Lemma A.8 as printed.

## Main results

* `E_ybarHat`: **Lemma 4.1**; `E_tauHat`: **Theorem 4.2**.
* `Cov_ybarHat`: **Theorem A.9**, `Cov(Ȳ̂γ, Ȳ̂γ') = ν^B ζ^B + ν^S ζ^S + 2 ν^B ν^S ζ^{BS}`.
* `Var_ybarHat`: **Lemma A.7**, `Var(Ȳ̂γ) = α^B Σ^B + α^S Σ^S + α^B α^S Σ^{BS}`.
* `thm_4_3_printed_false`: the main-text Theorem 4.3 drops the factor `2` of the interaction term;
  a single-cell table refutes it.
* `lemma_A_8_ib_cc_printed_false`: Lemma A.8 gives the seller term of `Cov(Ȳ̂ib, Ȳ̂cc)` the wrong
  sign and the inverse ratio `J_C/J_T`; a single-column table refutes it.
* `lemma_A_8_tt_is_printed_false`: the `(tt, is)` interaction weight has `I` for `I − 1`; a
  single-cell table refutes it.
* `lemma_A_8_is_cc_printed_false`: the `(is, cc)` buyer weight has `I_C/I_T` for `I_T/I_C`; a
  single-row table refutes it whenever `I_T ≠ I − I_T`.
-/

@[expose] public section

open scoped BigOperators
open Finset Causalean.Experimentation.DesignBased Causalean.Experimentation.TwoStageInterference

set_option linter.unusedSectionVars false

namespace ExperimentLib.MasoeroEtAl

variable {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]

/-! ### Population quantities -/

/-- The [grand mean](goal) `ȳ(γ)` of [a table `x`](hyp:x), eq. (8). -/
noncomputable def mu (x : B → S → ℝ) : ℝ :=
  (∑ i, ∑ j, x i j) / ((Fintype.card B : ℝ) * Fintype.card S)

/-- The [mean of row `i`](goal) of [a table `x`](hyp:x), eq. (12). -/
noncomputable def rowMean (x : B → S → ℝ) (i : B) : ℝ := (∑ j, x i j) / Fintype.card S

/-- The [mean of column `j`](goal) of [a table `x`](hyp:x), eq. (12). -/
noncomputable def colMean (x : B → S → ℝ) (j : S) : ℝ := (∑ i, x i j) / Fintype.card B

/-- The [buyer deviation `δ^B_i`](goal) of [a table `x`](hyp:x). -/
noncomputable def dB (x : B → S → ℝ) (i : B) : ℝ := rowMean x i - mu x

/-- The [seller deviation `δ^S_j`](goal) of [a table `x`](hyp:x). -/
noncomputable def dS (x : B → S → ℝ) (j : S) : ℝ := colMean x j - mu x

/-- The [interaction deviation `δ^{BS}_ij`](goal) of [a table `x`](hyp:x). -/
noncomputable def dBS (x : B → S → ℝ) (i : B) (j : S) : ℝ :=
  x i j - rowMean x i - colMean x j + mu x

/-- The [buyer cross moment `(1/I) ∑ᵢ δ^B_i(x) δ^B_i(x')`](goal) of [two tables](hyp:x,x'). -/
noncomputable def crossB (x x' : B → S → ℝ) : ℝ := (∑ i, dB x i * dB x' i) / Fintype.card B

/-- The [seller cross moment `(1/J) ∑ⱼ δ^S_j(x) δ^S_j(x')`](goal) of [two tables](hyp:x,x'). -/
noncomputable def crossS (x x' : B → S → ℝ) : ℝ := (∑ j, dS x j * dS x' j) / Fintype.card S

/-- The [interaction cross moment `(1/(IJ)) ∑ δ^{BS}(x) δ^{BS}(x')`](goal) of [two
tables](hyp:x,x'). -/
noncomputable def crossBS (x x' : B → S → ℝ) : ℝ :=
  (∑ i, ∑ j, dBS x i j * dBS x' i j) / ((Fintype.card B : ℝ) * Fintype.card S)

/-- The [buyer variance `Σ^B_γ`](goal) of [a table `x`](hyp:x). -/
noncomputable def sigB (x : B → S → ℝ) : ℝ := crossB x x
/-- The [seller variance `Σ^S_γ`](goal) of [a table `x`](hyp:x). -/
noncomputable def sigS (x : B → S → ℝ) : ℝ := crossS x x
/-- The [interaction variance `Σ^{BS}_γ`](goal) of [a table `x`](hyp:x). -/
noncomputable def sigBS (x : B → S → ℝ) : ℝ := crossBS x x

/-- The [buyer term `ξ^B_{γ,γ'}`](goal) of eq. (13), for [two tables](hyp:x,x'). -/
noncomputable def xiB (x x' : B → S → ℝ) : ℝ :=
  (∑ i, (dB x i - dB x' i) ^ 2) / Fintype.card B
/-- The [seller term `ξ^S_{γ,γ'}`](goal) of eq. (13), for [two tables](hyp:x,x'). -/
noncomputable def xiS (x x' : B → S → ℝ) : ℝ :=
  (∑ j, (dS x j - dS x' j) ^ 2) / Fintype.card S
/-- The [interaction term `ξ^{BS}_{γ,γ'}`](goal) of eq. (13), for [two tables](hyp:x,x'). -/
noncomputable def xiBS (x x' : B → S → ℝ) : ℝ :=
  (∑ i, ∑ j, (dBS x i j - dBS x' i j) ^ 2) / ((Fintype.card B : ℝ) * Fintype.card S)

/-- [`ζ^B = Σ^B_γ + Σ^B_γ' − ξ^B`](goal) (Theorem 4.3), for [two tables](hyp:x,x'). -/
noncomputable def zetaB (x x' : B → S → ℝ) : ℝ := sigB x + sigB x' - xiB x x'
/-- [`ζ^S = Σ^S_γ + Σ^S_γ' − ξ^S`](goal), for [two tables](hyp:x,x'). -/
noncomputable def zetaS (x x' : B → S → ℝ) : ℝ := sigS x + sigS x' - xiS x x'
/-- [`ζ^{BS} = Σ^{BS}_γ + Σ^{BS}_γ' − ξ^{BS}`](goal), for [two tables](hyp:x,x'). -/
noncomputable def zetaBS (x x' : B → S → ℝ) : ℝ := sigBS x + sigBS x' - xiBS x x'

/-- [`ζ^B = 2 × buyer cross moment`](goal), for [two tables](hyp:x,x'). -/
theorem zetaB_eq (x x' : B → S → ℝ) : zetaB x x' = 2 * crossB x x' := by
  simp only [zetaB, xiB, sigB, crossB]
  rw [← add_div, ← sub_div, ← sum_add_distrib, ← sum_sub_distrib, mul_div_assoc', mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by ring

/-- [`ζ^S = 2 × seller cross moment`](goal), for [two tables](hyp:x,x'). -/
theorem zetaS_eq (x x' : B → S → ℝ) : zetaS x x' = 2 * crossS x x' := by
  simp only [zetaS, xiS, sigS, crossS]
  rw [← add_div, ← sub_div, ← sum_add_distrib, ← sum_sub_distrib, mul_div_assoc', mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by ring

/-- [`ζ^{BS} = 2 × interaction cross moment`](goal), for [two tables](hyp:x,x'). -/
theorem zetaBS_eq (x x' : B → S → ℝ) : zetaBS x x' = 2 * crossBS x x' := by
  simp only [zetaBS, xiBS, sigBS, crossBS]
  rw [← add_div, ← sub_div, mul_div_assoc']
  congr 1
  rw [← sum_add_distrib, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib, ← sum_sub_distrib, mul_sum]
  exact sum_congr rfl fun j _ => by ring

/-! ### Cross moments in terms of the four basic sums -/

section Basic

variable (hB : (Fintype.card B : ℝ) ≠ 0) (hS : (Fintype.card S : ℝ) ≠ 0)
include hB hS

/-- [The buyer cross moment is `(PB − PT/I)/(I J²)`](goal), for [nonempty sides](hyp:hB,hS). -/
theorem crossB_eq (x x' : B → S → ℝ) :
    crossB x x' = (PB x x' - PT x x' / Fintype.card B) /
      ((Fintype.card B : ℝ) * (Fintype.card S : ℝ) ^ 2) := by
  set T := ∑ i, ∑ j, x i j
  set T' := ∑ i, ∑ j, x' i j
  have h : ∀ i, dB x i * dB x' i =
      (∑ j, x i j) * (∑ j, x' i j) / (Fintype.card S : ℝ) ^ 2 -
        (∑ j, x i j) * (T' / ((Fintype.card B : ℝ) * (Fintype.card S : ℝ) ^ 2)) -
        (∑ j, x' i j) * (T / ((Fintype.card B : ℝ) * (Fintype.card S : ℝ) ^ 2)) +
        T * T' / ((Fintype.card B : ℝ) ^ 2 * (Fintype.card S : ℝ) ^ 2) := by
    intro i
    simp only [dB, rowMean, mu, T, T']
    field_simp
    ring
  unfold crossB
  rw [sum_congr rfl fun i _ => h i, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← sum_div,
    ← sum_mul, ← sum_mul, sum_const, card_univ, nsmul_eq_mul]
  simp only [PB, PT]
  rw [show (∑ i, ∑ j, x i j) = T from rfl, show (∑ i, ∑ j, x' i j) = T' from rfl]
  field_simp
  ring

/-- [The seller cross moment is `(PS − PT/J)/(J I²)`](goal), for [nonempty sides](hyp:hB,hS). -/
theorem crossS_eq (x x' : B → S → ℝ) :
    crossS x x' = (PS x x' - PT x x' / Fintype.card S) /
      ((Fintype.card S : ℝ) * (Fintype.card B : ℝ) ^ 2) := by
  set T := ∑ j, ∑ i, x i j
  set T' := ∑ j, ∑ i, x' i j
  have hT : (∑ i, ∑ j, x i j) = T := sum_comm
  have hT' : (∑ i, ∑ j, x' i j) = T' := sum_comm
  have h : ∀ j, dS x j * dS x' j =
      (∑ i, x i j) * (∑ i, x' i j) / (Fintype.card B : ℝ) ^ 2 -
        (∑ i, x i j) * (T' / ((Fintype.card S : ℝ) * (Fintype.card B : ℝ) ^ 2)) -
        (∑ i, x' i j) * (T / ((Fintype.card S : ℝ) * (Fintype.card B : ℝ) ^ 2)) +
        T * T' / ((Fintype.card B : ℝ) ^ 2 * (Fintype.card S : ℝ) ^ 2) := by
    intro j
    simp only [dS, colMean, mu, hT, hT']
    field_simp
    ring
  unfold crossS
  rw [sum_congr rfl fun j _ => h j, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← sum_div,
    ← sum_mul, ← sum_mul, sum_const, card_univ, nsmul_eq_mul]
  simp only [PS, PT, hT, hT']
  field_simp
  ring

/-- [The interaction deviations sum to zero along each row](goal), for [nonempty
sides](hyp:hB,hS). -/
theorem sum_dBS_row (x : B → S → ℝ) (i : B) : ∑ j, dBS x i j = 0 := by
  have hc : ∑ j, colMean x j = (∑ i, ∑ j, x i j) / Fintype.card B := by
    simp only [colMean]; rw [← sum_div, sum_comm]
  simp only [dBS, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hc]
  simp only [rowMean, mu]
  field_simp
  ring

/-- [The interaction deviations sum to zero along each column](goal), for [nonempty
sides](hyp:hB,hS). -/
theorem sum_dBS_col (x : B → S → ℝ) (j : S) : ∑ i, dBS x i j = 0 := by
  have hr : ∑ i, rowMean x i = (∑ i, ∑ j, x i j) / Fintype.card S := by
    simp only [rowMean]; rw [← sum_div]
  simp only [dBS, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hr]
  simp only [colMean, mu]
  field_simp
  ring

/-- [The interaction cross moment is `(P0 − PB/J − PS/I + PT/(IJ))/(IJ)`](goal), for [nonempty
sides](hyp:hB,hS). -/
theorem crossBS_eq (x x' : B → S → ℝ) :
    crossBS x x' = (P0 x x' - PB x x' / Fintype.card S - PS x x' / Fintype.card B +
      PT x x' / ((Fintype.card B : ℝ) * Fintype.card S)) /
      ((Fintype.card B : ℝ) * Fintype.card S) := by
  unfold crossBS
  congr 1
  -- orthogonality: replace the first factor by `x`
  have horth : ∑ i, ∑ j, dBS x i j * dBS x' i j = ∑ i, ∑ j, x i j * dBS x' i j := by
    have h1 : ∀ i j, dBS x i j * dBS x' i j = x i j * dBS x' i j -
        rowMean x i * dBS x' i j - colMean x j * dBS x' i j + mu x * dBS x' i j := by
      intro i j; simp only [dBS]; ring
    simp only [h1, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_dBS_row hB hS, mul_zero,
      sub_zero, add_zero]
    rw [sum_comm (f := fun i j => colMean x j * dBS x' i j)]
    simp only [← mul_sum, sum_dBS_col hB hS, mul_zero, sum_const_zero, sub_zero]
  rw [horth]
  have h2 : ∀ i j, x i j * dBS x' i j = x i j * x' i j -
      x i j * (∑ j', x' i j') / Fintype.card S - x i j * (∑ i', x' i' j) / Fintype.card B +
      x i j * ((∑ i', ∑ j', x' i' j') / ((Fintype.card B : ℝ) * Fintype.card S)) := by
    intro i j; simp only [dBS, rowMean, colMean, mu]; ring
  simp only [h2, sum_add_distrib, sum_sub_distrib, ← sum_div, ← sum_mul]
  rw [sum_comm (f := fun i j => x i j * ∑ i', x' i' j)]
  simp only [← sum_mul, P0, PB, PS, PT]
  ring

end Basic

/-! ### Type estimators -/

/-- [`I_γ`](goal): the number of buyers with a pair of [type `γ`](hyp:γ) when [`I_T` buyers are
selected](hyp:IT). -/
noncomputable def nB (B : Type*) [Fintype B] (IT : ℕ) (γ : Ty) : ℝ := cnt (Fintype.card B) IT γ.b

/-- [`J_γ`](goal): the number of sellers with a pair of [type `γ`](hyp:γ) when [`J_T` sellers are
selected](hyp:JT). -/
noncomputable def nS (S : Type*) [Fintype S] (JT : ℕ) (γ : Ty) : ℝ := cnt (Fintype.card S) JT γ.s

/-- The [weight `α^B_γ = (I − I_γ)/(I_γ (I − 1))`](goal) of eq. (14), for [type `γ`](hyp:γ). -/
noncomputable def alphaB (B : Type*) [Fintype B] (IT : ℕ) (γ : Ty) : ℝ :=
  ((Fintype.card B : ℝ) - nB B IT γ) / (nB B IT γ * ((Fintype.card B : ℝ) - 1))

/-- The [weight `α^S_γ = (J − J_γ)/(J_γ (J − 1))`](goal) of eq. (14), for [type `γ`](hyp:γ). -/
noncomputable def alphaS (S : Type*) [Fintype S] (JT : ℕ) (γ : Ty) : ℝ :=
  ((Fintype.card S : ℝ) - nS S JT γ) / (nS S JT γ * ((Fintype.card S : ℝ) - 1))

/-- [`ν^B_{γ,γ'}`](goal): `α^B_γ/2` when [`γ`, `γ'`](hyp:γ,γ') share the buyer side (`γ = γ'`
or `{γ, γ'} = {cc, is}` or `{ib, tt}`), and `−1/(2(I − 1))` otherwise. -/
noncomputable def nuB (B : Type*) [Fintype B] (IT : ℕ) (γ γ' : Ty) : ℝ :=
  if γ.b = γ'.b then alphaB B IT γ / 2 else -1 / (2 * ((Fintype.card B : ℝ) - 1))

/-- [`ν^S_{γ,γ'}`](goal): `α^S_γ/2` when [`γ`, `γ'`](hyp:γ,γ') share the seller side (`γ = γ'`
or `{γ, γ'} = {cc, ib}` or `{is, tt}`), and `−1/(2(J − 1))` otherwise. -/
noncomputable def nuS (S : Type*) [Fintype S] (JT : ℕ) (γ γ' : Ty) : ℝ :=
  if γ.s = γ'.s then alphaS S JT γ / 2 else -1 / (2 * ((Fintype.card S : ℝ) - 1))

/-- [The buyer side is shared exactly by the pairs the paper lists](goal) for `ν^B`, for [any two
types](hyp:γ,γ'). -/
lemma b_eq_iff (γ γ' : Ty) :
    γ.b = γ'.b ↔ γ = γ' ∨ (γ, γ') = (.cc, .is) ∨ (γ, γ') = (.is, .cc) ∨ (γ, γ') = (.ib, .tt) ∨
      (γ, γ') = (.tt, .ib) := by
  cases γ <;> cases γ' <;> simp [Ty.b]

/-- [The seller side is shared exactly by the pairs the paper lists](goal) for `ν^S`, for [any
two types](hyp:γ,γ'). -/
lemma s_eq_iff (γ γ' : Ty) :
    γ.s = γ'.s ↔ γ = γ' ∨ (γ, γ') = (.cc, .ib) ∨ (γ, γ') = (.ib, .cc) ∨ (γ, γ') = (.is, .tt) ∨
      (γ, γ') = (.tt, .is) := by
  cases γ <;> cases γ' <;> simp [Ty.s]

/-- The [type estimator `Ȳ̂(γ)`](goal) of eq. (10): the mean of `y_ij(γ)` over the `I_γ J_γ`
pairs of [type `γ`](hyp:γ) under [the assignment `w`](hyp:w), for [type-indexed outcomes
`y`](hyp:y). -/
noncomputable def ybarHat (IT JT : ℕ) (y : Ty → B → S → ℝ) (γ : Ty)
    (w : (B → Bool) × (S → Bool)) : ℝ :=
  twoStat γ.b γ.s (y γ) w / (nB B IT γ * nS S JT γ)

omit [DecidableEq B] [DecidableEq S] in
/-- [The selection indicators of `γ` are the indicator that the pair has type `γ`](goal), for
[any selections](hyp:wb,ws). -/
lemma bsel_mul_bsel_eq_tyOf (γ : Ty) (wb : B → Bool) (ws : S → Bool) (i : B) (j : S) :
    bsel γ.b (wb i) * bsel γ.s (ws j) = if tyOf wb ws i j = γ then 1 else 0 := by
  unfold tyOf
  cases γ <;> cases wb i <;> cases ws j <;> simp [Ty.b, Ty.s, Ty.ofSides]

/-- [`Ȳ̂(γ) = (1/(I_γ J_γ)) ∑ᵢ ∑ⱼ y_ij(γ) 1{Γ_ij = γ}`](goal), eq. (10) verbatim, for [any
assignment](hyp:w). -/
lemma ybarHat_eq_paper (IT JT : ℕ) (y : Ty → B → S → ℝ) (γ : Ty) (w : (B → Bool) × (S → Bool)) :
    ybarHat IT JT y γ w = (1 / (nB B IT γ * nS S JT γ)) *
      ∑ i, ∑ j, y γ i j * (if tyOf w.1 w.2 i j = γ then 1 else 0) := by
  unfold ybarHat twoStat
  rw [div_eq_inv_mul, one_div]
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← bsel_mul_bsel_eq_tyOf]; ring

/-- The [estimand `τ(β) = ∑_γ β_γ ȳ(γ)`](goal) of eq. (9), for [coefficients `β` and
type-indexed outcomes `y`](hyp:β,y). -/
noncomputable def tau (β : Ty → ℝ) (y : Ty → B → S → ℝ) : ℝ :=
  β .cc * mu (y .cc) + β .ib * mu (y .ib) + β .is * mu (y .is) + β .tt * mu (y .tt)

/-- The [plug-in estimator `τ̂(β) = ∑_γ β_γ Ȳ̂(γ)`](goal) of Theorem 4.2, for [coefficients
`β`](hyp:β). -/
noncomputable def tauHat (IT JT : ℕ) (β : Ty → ℝ) (y : Ty → B → S → ℝ)
    (w : (B → Bool) × (S → Bool)) : ℝ :=
  β .cc * ybarHat IT JT y .cc w + β .ib * ybarHat IT JT y .ib w +
    β .is * ybarHat IT JT y .is w + β .tt * ybarHat IT JT y .tt w

variable {IT JT : ℕ}

/-- The [SMRD hypotheses](goal) `0 < I_T < I` and `0 < J_T < J`, for [selected counts `I_T`,
`J_T`](hyp:IT,JT). -/
structure Interior (B S : Type*) [Fintype B] [Fintype S] (IT JT : ℕ) : Prop where
  IT_pos : 0 < IT
  IT_lt : IT < Fintype.card B
  JT_pos : 0 < JT
  JT_lt : JT < Fintype.card S

section Interior

lemma Interior.card_B_ge (h : Interior B S IT JT) : (2 : ℝ) ≤ Fintype.card B := by
  have := h.IT_pos; have := h.IT_lt
  exact_mod_cast (show 2 ≤ Fintype.card B by omega)

lemma Interior.card_S_ge (h : Interior B S IT JT) : (2 : ℝ) ≤ Fintype.card S := by
  have := h.JT_pos; have := h.JT_lt
  exact_mod_cast (show 2 ≤ Fintype.card S by omega)

lemma Interior.nB_pos (h : Interior B S IT JT) (γ : Ty) : 0 < nB B IT γ := by
  have h1 : (0 : ℝ) < IT := by exact_mod_cast h.IT_pos
  have h2 : (IT : ℝ) < Fintype.card B := by exact_mod_cast h.IT_lt
  unfold nB cnt; split_ifs <;> linarith

lemma Interior.nS_pos (h : Interior B S IT JT) (γ : Ty) : 0 < nS S JT γ := by
  have h1 : (0 : ℝ) < JT := by exact_mod_cast h.JT_pos
  have h2 : (JT : ℝ) < Fintype.card S := by exact_mod_cast h.JT_lt
  unfold nS cnt; split_ifs <;> linarith

lemma Interior.nB_lt (h : Interior B S IT JT) (γ : Ty) : nB B IT γ < Fintype.card B := by
  have h1 : (0 : ℝ) < IT := by exact_mod_cast h.IT_pos
  have h2 : (IT : ℝ) < Fintype.card B := by exact_mod_cast h.IT_lt
  unfold nB cnt; split_ifs <;> linarith

lemma Interior.nS_lt (h : Interior B S IT JT) (γ : Ty) : nS S JT γ < Fintype.card S := by
  have h1 : (0 : ℝ) < JT := by exact_mod_cast h.JT_pos
  have h2 : (JT : ℝ) < Fintype.card S := by exact_mod_cast h.JT_lt
  unfold nS cnt; split_ifs <;> linarith

lemma Interior.hI (h : Interior B S IT JT) : IT ≤ Fintype.card B := h.IT_lt.le
lemma Interior.hJ (h : Interior B S IT JT) : JT ≤ Fintype.card S := h.JT_lt.le

end Interior

variable (hint : Interior B S IT JT)
include hint

/-- **Lemma 4.1.** Under [an SMRD with `0 < I_T < I`, `0 < J_T < J`](hyp:hint), [the type
estimator is unbiased: `E[Ȳ̂(γ)] = ȳ(γ)`](goal), for [every type and all type-indexed
outcomes](hyp:γ,y). -/
theorem E_ybarHat (y : Ty → B → S → ℝ) (γ : Ty) :
    (smrd IT JT hint.hI hint.hJ).E (ybarHat IT JT y γ) = mu (y γ) := by
  have h1 := hint.nB_pos γ
  have h2 := hint.nS_pos γ
  have h3 : (0 : ℝ) < Fintype.card B := by linarith [hint.card_B_ge]
  have h4 : (0 : ℝ) < Fintype.card S := by linarith [hint.card_S_ge]
  unfold ybarHat
  simp only [div_eq_mul_inv]
  rw [FiniteDesign.E_mul_const, E_twoStat, piSide_eq_cnt, piSide_eq_cnt]
  simp only [mu, nB, nS] at *
  field_simp

/-- **Theorem 4.2.** Under [an SMRD with `0 < I_T < I`, `0 < J_T < J`](hyp:hint), [the plug-in
estimator is unbiased: `E[τ̂(β)] = τ(β)`](goal), for [all coefficients and outcomes](hyp:β,y). -/
theorem E_tauHat (β : Ty → ℝ) (y : Ty → B → S → ℝ) :
    (smrd IT JT hint.hI hint.hJ).E (tauHat IT JT β y) = tau β y := by
  unfold tauHat tau
  simp only [FiniteDesign.E_add, FiniteDesign.E_const_mul, E_ybarHat hint]

/-- **Theorem A.9** (the covariance characterization, with the factor `2` of the appendix).
Under [an SMRD with `0 < I_T < I`, `0 < J_T < J`](hyp:hint), [`Cov(Ȳ̂γ, Ȳ̂γ') = ν^B ζ^B + ν^S ζ^S +
2 ν^B ν^S ζ^{BS}`](goal), for [all types and outcomes](hyp:γ,γ',y). -/
theorem Cov_ybarHat (y : Ty → B → S → ℝ) (γ γ' : Ty) :
    (smrd IT JT hint.hI hint.hJ).Cov (ybarHat IT JT y γ) (ybarHat IT JT y γ') =
      nuB B IT γ γ' * zetaB (y γ) (y γ') + nuS S JT γ γ' * zetaS (y γ) (y γ') +
        2 * nuB B IT γ γ' * nuS S JT γ γ' * zetaBS (y γ) (y γ') := by
  have hB2 := hint.card_B_ge
  have hS2 := hint.card_S_ge
  have hB0 : (Fintype.card B : ℝ) ≠ 0 := by linarith
  have hS0 : (Fintype.card S : ℝ) ≠ 0 := by linarith
  have hB1 : (Fintype.card B : ℝ) - 1 ≠ 0 := by linarith
  have hS1 : (Fintype.card S : ℝ) - 1 ≠ 0 := by linarith
  have hBn : 2 ≤ Fintype.card B := by exact_mod_cast hB2
  have hSn : 2 ≤ Fintype.card S := by exact_mod_cast hS2
  have hITn : (0 : ℝ) < IT := by exact_mod_cast hint.IT_pos
  have hITl : (IT : ℝ) < Fintype.card B := by exact_mod_cast hint.IT_lt
  have hJTn : (0 : ℝ) < JT := by exact_mod_cast hint.JT_pos
  have hJTl : (JT : ℝ) < Fintype.card S := by exact_mod_cast hint.JT_lt
  have hITc : (Fintype.card B : ℝ) - IT ≠ 0 := by linarith
  have hJTc : (Fintype.card S : ℝ) - JT ≠ 0 := by linarith
  unfold ybarHat
  simp only [div_eq_mul_inv]
  have hc : ∀ (c c' : ℝ) (X Y : (B → Bool) × (S → Bool) → ℝ),
      (smrd IT JT hint.hI hint.hJ).Cov (fun w => X w * c) (fun w => Y w * c') =
        c * c' * (smrd IT JT hint.hI hint.hJ).Cov X Y := by
    intro c c' X Y
    rw [FiniteDesign.Cov_congr _ (fun w => mul_comm (X w) c) (fun w => mul_comm (Y w) c'),
      FiniteDesign.Cov_const_mul_left, FiniteDesign.Cov_const_mul_right]
    ring
  rw [hc, FiniteDesign.Cov_eq, E_twoStat_mul IT JT hint.hI hint.hJ hBn hSn, E_twoStat, E_twoStat,
    zetaB_eq, zetaS_eq, zetaBS_eq, crossB_eq hB0 hS0, crossS_eq hB0 hS0, crossBS_eq hB0 hS0]
  have hT : PT (y γ) (y γ') = (∑ i, ∑ j, y γ i j) * (∑ i, ∑ j, y γ' i j) := rfl
  rw [hT]
  generalize P0 (y γ) (y γ') = p0
  generalize PB (y γ) (y γ') = pb
  generalize PS (y γ) (y γ') = ps
  generalize (∑ i, ∑ j, y γ i j) = t
  generalize (∑ i, ∑ j, y γ' i j) = t'
  simp only [nuB, nuS, alphaB, alphaS, nB, nS, sgn, kap, piSide, cnt]
  cases γ <;> cases γ' <;>
    simp only [Ty.b, Ty.s, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] <;>
    field_simp <;> ring

/-- **Lemma A.7.** Under [an SMRD with `0 < I_T < I`, `0 < J_T < J`](hyp:hint),
[`Var(Ȳ̂γ) = α^B_γ Σ^B_γ + α^S_γ Σ^S_γ + α^B_γ α^S_γ Σ^{BS}_γ`](goal), for [every type and
outcomes](hyp:γ,y). -/
theorem Var_ybarHat (y : Ty → B → S → ℝ) (γ : Ty) :
    (smrd IT JT hint.hI hint.hJ).Var (ybarHat IT JT y γ) =
      alphaB B IT γ * sigB (y γ) + alphaS S JT γ * sigS (y γ) +
        alphaB B IT γ * alphaS S JT γ * sigBS (y γ) := by
  rw [← FiniteDesign.Cov_self, Cov_ybarHat hint, zetaB_eq, zetaS_eq, zetaBS_eq]
  simp only [nuB, nuS, ite_true, sigB, sigS, sigBS]
  ring

/-! ### Theorem 4.3 as printed -/

/-- The [right-hand side of Theorem 4.3 as printed in the main text](goal):
`ν^B ζ^B + ν^S ζ^S + ν^B ν^S ζ^{BS}`, without the factor `2` that Theorem A.9 has, for [types
`γ`, `γ'` and outcomes `y`](hyp:γ,γ',y). -/
noncomputable def printedCov (IT JT : ℕ) (y : Ty → B → S → ℝ) (γ γ' : Ty) : ℝ :=
  nuB B IT γ γ' * zetaB (y γ) (y γ') + nuS S JT γ γ' * zetaS (y γ) (y γ') +
    nuB B IT γ γ' * nuS S JT γ γ' * zetaBS (y γ) (y γ')

/-- [The printed Theorem 4.3 is off by `ν^B ν^S ζ^{BS}`](goal) under [an SMRD with
`0 < I_T < I`, `0 < J_T < J`](hyp:hint), for [all types and outcomes](hyp:γ,γ',y). -/
theorem Cov_ybarHat_sub_printedCov (y : Ty → B → S → ℝ) (γ γ' : Ty) :
    (smrd IT JT hint.hI hint.hJ).Cov (ybarHat IT JT y γ) (ybarHat IT JT y γ') -
        printedCov IT JT y γ γ' =
      nuB B IT γ γ' * nuS S JT γ γ' * zetaBS (y γ) (y γ') := by
  rw [Cov_ybarHat hint]; unfold printedCov; ring

/-- [`α^B_γ > 0`](goal) under [an SMRD with `0 < I_T < I`](hyp:hint), for [every type](hyp:γ). -/
lemma alphaB_pos (γ : Ty) : 0 < alphaB B IT γ := by
  have := hint.nB_pos γ; have := hint.nB_lt γ; have := hint.card_B_ge
  unfold alphaB
  apply div_pos <;> nlinarith

/-- [`α^S_γ > 0`](goal) under [an SMRD with `0 < J_T < J`](hyp:hint), for [every type](hyp:γ). -/
lemma alphaS_pos (γ : Ty) : 0 < alphaS S JT γ := by
  have := hint.nS_pos γ; have := hint.nS_lt γ; have := hint.card_S_ge
  unfold alphaS
  apply div_pos <;> nlinarith

/-- The [single-cell table](goal) `x_ij = 1{i = i₀} 1{j = j₀}`, for [a cell](hyp:i₀,j₀). -/
def cellTable (i₀ : B) (j₀ : S) : B → S → ℝ :=
  fun i j => (if i = i₀ then 1 else 0) * (if j = j₀ then 1 else 0)

/-- The [single-column table](goal) `x_ij = 1{j = j₀}`, for [a column](hyp:j₀). -/
def colTable (j₀ : S) : B → S → ℝ := fun _ j => if j = j₀ then 1 else 0

/-- The [single-row table](goal) `x_ij = 1{i = i₀}`, for [a row](hyp:i₀). -/
def rowTable (i₀ : B) : B → S → ℝ := fun i _ => if i = i₀ then 1 else 0

omit hint in
/-- [A single cell has `Σ^{BS} = (1 − 1/I)(1 − 1/J)/(IJ) > 0`](goal), for [at least two buyers and
two sellers](hyp:hB2,hS2). -/
theorem sigBS_cellTable_pos (hB2 : (2 : ℝ) ≤ Fintype.card B) (hS2 : (2 : ℝ) ≤ Fintype.card S)
    (i₀ : B) (j₀ : S) : 0 < sigBS (cellTable i₀ j₀) := by
  have hB0 : (Fintype.card B : ℝ) ≠ 0 := by linarith
  have hS0 : (Fintype.card S : ℝ) ≠ 0 := by linarith
  unfold sigBS
  rw [crossBS_eq hB0 hS0]
  have h0 : P0 (cellTable i₀ j₀) (cellTable i₀ j₀) = 1 := by simp [P0, cellTable]
  have hb : PB (cellTable i₀ j₀) (cellTable i₀ j₀) = 1 := by simp [PB, cellTable]
  have hs : PS (cellTable i₀ j₀) (cellTable i₀ j₀) = 1 := by simp [PS, cellTable]
  have ht : PT (cellTable i₀ j₀) (cellTable i₀ j₀) = 1 := by simp [PT, cellTable]
  rw [h0, hb, hs, ht]
  have : (1 : ℝ) - 1 / Fintype.card S - 1 / Fintype.card B +
      1 / ((Fintype.card B : ℝ) * Fintype.card S) =
      (1 - 1 / Fintype.card B) * (1 - 1 / Fintype.card S) := by ring
  rw [this]
  have h1 : 0 < 1 - 1 / (Fintype.card B : ℝ) := by
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  have h2 : 0 < 1 - 1 / (Fintype.card S : ℝ) := by
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  positivity

/-- **Theorem 4.3 as printed is false.** Under [any SMRD with `0 < I_T < I`,
`0 < J_T < J`](hyp:hint), [some outcomes make `Var(Ȳ̂tt)` differ from the printed
`ν^B ζ^B + ν^S ζ^S + ν^B ν^S ζ^{BS}`](goal): a single treated cell. The printed formula misses
half of the interaction term; Theorem A.9 is right. -/
theorem thm_4_3_printed_false :
    ∃ y : Ty → B → S → ℝ,
      (smrd IT JT hint.hI hint.hJ).Cov (ybarHat IT JT y .tt) (ybarHat IT JT y .tt) ≠
        printedCov IT JT y .tt .tt := by
  have hB : 0 < Fintype.card B := lt_of_le_of_lt (Nat.zero_le _) hint.IT_lt
  have hS : 0 < Fintype.card S := lt_of_le_of_lt (Nat.zero_le _) hint.JT_lt
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp hB
  obtain ⟨j₀⟩ := Fintype.card_pos_iff.mp hS
  refine ⟨fun _ => cellTable i₀ j₀, fun h => ?_⟩
  have hd := Cov_ybarHat_sub_printedCov hint (fun _ => cellTable i₀ j₀) .tt .tt
  rw [h, sub_self] at hd
  have hpos : 0 < nuB B IT .tt .tt * nuS S JT .tt .tt *
      zetaBS (cellTable i₀ j₀) (cellTable i₀ j₀) := by
    have h1 := alphaB_pos hint .tt
    have h2 := alphaS_pos hint .tt
    have h3 := sigBS_cellTable_pos hint.card_B_ge hint.card_S_ge i₀ j₀
    rw [zetaBS_eq]
    simp only [nuB, nuS, ite_true]
    unfold sigBS at h3
    positivity
  linarith

/-! ### Lemma A.8, the `(ib, cc)` covariance as printed -/

/-- The [`(ib, cc)` covariance of Lemma A.8 as printed](goal):
`−ζ^B/(2(I − 1)) − J_C ζ^S/(2 J_T (J − 1)) − J_C ζ^{BS}/(2 (I − 1) J_T (J − 1))`, for [outcome
tables `x` (type `ib`) and `x'` (type `cc`)](hyp:x,x'). -/
noncomputable def printedCovA8IbCc (JT : ℕ) (x x' : B → S → ℝ) : ℝ :=
  -(1 / (2 * ((Fintype.card B : ℝ) - 1))) * zetaB x x' -
    ((Fintype.card S : ℝ) - JT) / (2 * JT * ((Fintype.card S : ℝ) - 1)) * zetaS x x' -
    ((Fintype.card S : ℝ) - JT) /
      (2 * ((Fintype.card B : ℝ) - 1) * JT * ((Fintype.card S : ℝ) - 1)) * zetaBS x x'

omit hint in
/-- [A single column has `Σ^B = Σ^{BS} = 0` and `Σ^S = (J − 1)/J² > 0`](goal), for [at least one
buyer and two sellers](hyp:hB0,hS2). -/
theorem colTable_sigmas (hB0 : (Fintype.card B : ℝ) ≠ 0) (hS2 : (2 : ℝ) ≤ Fintype.card S)
    (j₀ : S) :
    crossB (colTable (B := B) j₀) (colTable j₀) = 0 ∧
      crossBS (colTable (B := B) j₀) (colTable j₀) = 0 ∧
      crossS (colTable (B := B) j₀) (colTable j₀) =
        ((Fintype.card S : ℝ) - 1) / (Fintype.card S : ℝ) ^ 2 := by
  have hS0 : (Fintype.card S : ℝ) ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [crossB_eq hB0 hS0]
    simp only [PB, PT, colTable, sum_ite_eq', mem_univ, ↓reduceIte, sum_const, card_univ,
      nsmul_eq_mul, mul_one]
    field_simp; ring
  · rw [crossBS_eq hB0 hS0]
    simp only [P0, PB, PS, PT, colTable, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ,
      ↓reduceIte, sum_const, card_univ, nsmul_eq_mul, ite_mul, zero_mul]
    field_simp; ring
  · rw [crossS_eq hB0 hS0]
    simp only [PS, PT, colTable, sum_const, card_univ, nsmul_eq_mul, mul_ite, mul_one, mul_zero,
      sum_ite_eq', mem_univ, ↓reduceIte]
    field_simp

/-- **Lemma A.8, `(ib, cc)` as printed, is false.** Under [any SMRD with `0 < I_T < I`,
`0 < J_T < J`](hyp:hint), when [both types have the single-column table as
outcomes](hyp:y), [the true covariance is positive and the printed one negative](goal). The
printed seller weight `−J_C/(2 J_T (J − 1))` has the wrong sign and the inverse ratio; the right
one is `ν^S_{ib,cc} = α^S_{ib}/2 = J_T/(2 J_C (J − 1))`. -/
theorem lemma_A_8_ib_cc_printed_false (j₀ : S) :
    let y : Ty → B → S → ℝ := fun _ => colTable j₀
    printedCovA8IbCc JT (y .ib) (y .cc) < 0 ∧
      0 < (smrd IT JT hint.hI hint.hJ).Cov (ybarHat IT JT y .ib) (ybarHat IT JT y .cc) := by
  intro y
  have hB2 := hint.card_B_ge
  have hS2 := hint.card_S_ge
  have hB0 : (Fintype.card B : ℝ) ≠ 0 := by linarith
  obtain ⟨hb, hbs, hs⟩ := colTable_sigmas (B := B) hB0 hS2 j₀
  have hJTn : (0 : ℝ) < JT := by exact_mod_cast hint.JT_pos
  have hJTl : (JT : ℝ) < Fintype.card S := by exact_mod_cast hint.JT_lt
  have hsp : 0 < ((Fintype.card S : ℝ) - 1) / (Fintype.card S : ℝ) ^ 2 := by
    apply div_pos <;> nlinarith
  constructor
  · simp only [printedCovA8IbCc, y, zetaB_eq, zetaS_eq, zetaBS_eq, hb, hbs, hs, mul_zero,
      sub_zero]
    have : 0 < ((Fintype.card S : ℝ) - JT) / (2 * JT * ((Fintype.card S : ℝ) - 1)) := by
      apply div_pos <;> nlinarith
    nlinarith
  · rw [Cov_ybarHat hint]
    simp only [y, zetaB_eq, zetaS_eq, zetaBS_eq, hb, hbs, hs, mul_zero, add_zero, zero_add]
    have h1 := alphaS_pos hint .ib
    simp only [nuS, Ty.s, ite_true]
    positivity

/-! ### Lemma A.8, the `(tt, is)` and `(is, cc)` covariances as printed -/

/-- The [`(tt, is)` covariance of Lemma A.8 as printed](goal):
`−ζ^B/(2(I − 1)) + J_C ζ^S/(2 J_T (J − 1)) − J_C ζ^{BS}/(2 I J_T (J − 1))`, for [outcome tables
`x` (type `tt`) and `x'` (type `is`)](hyp:x,x'). -/
noncomputable def printedCovA8TtIs (JT : ℕ) (x x' : B → S → ℝ) : ℝ :=
  -(1 / (2 * ((Fintype.card B : ℝ) - 1))) * zetaB x x' +
    ((Fintype.card S : ℝ) - JT) / (2 * JT * ((Fintype.card S : ℝ) - 1)) * zetaS x x' -
    ((Fintype.card S : ℝ) - JT) /
      (2 * (Fintype.card B : ℝ) * JT * ((Fintype.card S : ℝ) - 1)) * zetaBS x x'

/-- **Lemma A.8, `(tt, is)` as printed, is false.** Under [any SMRD with `0 < I_T < I`,
`0 < J_T < J`](hyp:hint), when [both types have a single-cell table as outcomes](hyp:y),
[the true covariance is strictly below the printed one](goal). The printed interaction weight
has `I` where `2ν^B ν^S = −J_C/(2(I − 1) J_T (J − 1))` has `I − 1`. -/
theorem lemma_A_8_tt_is_printed_false (i₀ : B) (j₀ : S) :
    let y : Ty → B → S → ℝ := fun _ => cellTable i₀ j₀
    (smrd IT JT hint.hI hint.hJ).Cov (ybarHat IT JT y .tt) (ybarHat IT JT y .is) <
      printedCovA8TtIs JT (y .tt) (y .is) := by
  intro y
  have hB2 := hint.card_B_ge
  have hS2 := hint.card_S_ge
  have hJTn : (0 : ℝ) < JT := by exact_mod_cast hint.JT_pos
  have hJTl : (JT : ℝ) < Fintype.card S := by exact_mod_cast hint.JT_lt
  have h3 := sigBS_cellTable_pos hB2 hS2 i₀ j₀
  unfold sigBS at h3
  rw [Cov_ybarHat hint]
  simp only [printedCovA8TtIs, y, nuB, nuS, Ty.b, Ty.s, alphaS, nS, cnt, Bool.true_eq_false,
    ite_true, ite_false, zetaBS_eq]
  generalize zetaB (cellTable i₀ j₀) (cellTable i₀ j₀) = zb
  generalize zetaS (cellTable i₀ j₀) (cellTable i₀ j₀) = zs
  generalize crossBS (cellTable i₀ j₀) (cellTable i₀ j₀) = c at h3 ⊢
  generalize (Fintype.card B : ℝ) = I at hB2 ⊢
  generalize (Fintype.card S : ℝ) = J at hS2 hJTl ⊢
  have hI1 : (0 : ℝ) < I - 1 := by linarith
  have hJ1 : (0 : ℝ) < J - 1 := by linarith
  have hd : -1 / (2 * (I - 1)) * zb + (J - JT) / (JT * (J - 1)) / 2 * zs +
        2 * (-1 / (2 * (I - 1))) * ((J - JT) / (JT * (J - 1)) / 2) * (2 * c) -
      (-(1 / (2 * (I - 1))) * zb + (J - JT) / (2 * JT * (J - 1)) * zs -
        (J - JT) / (2 * I * JT * (J - 1)) * (2 * c)) =
      -((J - JT) * c / (I * (I - 1) * JT * (J - 1))) := by
    field_simp
    ring
  have hpos : 0 < (J - JT) * c / (I * (I - 1) * JT * (J - 1)) := by
    apply div_pos
    · nlinarith
    · have : 0 < I := by linarith
      positivity
  linarith

/-- The [`(is, cc)` covariance of Lemma A.8 as printed](goal):
`I_C ζ^B/(2 I_T (I − 1)) − ζ^S/(2(J − 1)) − I_C ζ^{BS}/(2 I_T (I − 1)(J − 1))`, for [outcome
tables `x` (type `is`) and `x'` (type `cc`)](hyp:x,x'). -/
noncomputable def printedCovA8IsCc (IT : ℕ) (x x' : B → S → ℝ) : ℝ :=
  ((Fintype.card B : ℝ) - IT) / (2 * IT * ((Fintype.card B : ℝ) - 1)) * zetaB x x' -
    1 / (2 * ((Fintype.card S : ℝ) - 1)) * zetaS x x' -
    ((Fintype.card B : ℝ) - IT) /
      (2 * IT * ((Fintype.card B : ℝ) - 1) * ((Fintype.card S : ℝ) - 1)) * zetaBS x x'

omit hint in
/-- [A single row has `Σ^S = Σ^{BS} = 0` and `Σ^B = (I − 1)/I² > 0`](goal), for [two buyers and
at least one seller](hyp:hB2,hS0). -/
theorem rowTable_sigmas (hB2 : (2 : ℝ) ≤ Fintype.card B) (hS0 : (Fintype.card S : ℝ) ≠ 0)
    (i₀ : B) :
    crossS (rowTable (S := S) i₀) (rowTable i₀) = 0 ∧
      crossBS (rowTable (S := S) i₀) (rowTable i₀) = 0 ∧
      crossB (rowTable (S := S) i₀) (rowTable i₀) =
        ((Fintype.card B : ℝ) - 1) / (Fintype.card B : ℝ) ^ 2 := by
  have hB0 : (Fintype.card B : ℝ) ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [crossS_eq hB0 hS0]
    simp only [PS, PT, rowTable, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte,
      sum_const, card_univ, nsmul_eq_mul]
    field_simp; ring
  · rw [crossBS_eq hB0 hS0]
    simp only [P0, PB, PS, PT, rowTable, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ,
      ↓reduceIte, sum_const, card_univ, nsmul_eq_mul, ite_mul, zero_mul]
    field_simp; ring
  · rw [crossB_eq hB0 hS0]
    simp only [PB, PT, rowTable, sum_const, card_univ, nsmul_eq_mul, mul_ite, mul_one, mul_zero,
      sum_ite_eq', mem_univ, ↓reduceIte]
    field_simp

/-- **Lemma A.8, `(is, cc)` as printed, is false.** Under [any SMRD with `0 < I_T < I`,
`0 < J_T < J` and `I_T ≠ I − I_T`](hyp:hint,hne), when [both types have the single-row table as
outcomes](hyp:y), [the true and printed covariances differ](goal). The printed buyer weight
`I_C/(2 I_T (I − 1))` inverts `ν^B_{is,cc} = α^B_{is}/2 = I_T/(2 I_C (I − 1))`. -/
theorem lemma_A_8_is_cc_printed_false (hne : 2 * IT ≠ Fintype.card B) (i₀ : B) :
    let y : Ty → B → S → ℝ := fun _ => rowTable i₀
    (smrd IT JT hint.hI hint.hJ).Cov (ybarHat IT JT y .is) (ybarHat IT JT y .cc) ≠
      printedCovA8IsCc IT (y .is) (y .cc) := by
  intro y h
  have hB2 := hint.card_B_ge
  have hS2 := hint.card_S_ge
  have hS0 : (Fintype.card S : ℝ) ≠ 0 := by linarith
  obtain ⟨hs, hbs, hb⟩ := rowTable_sigmas (S := S) hB2 hS0 i₀
  have hITn : (0 : ℝ) < IT := by exact_mod_cast hint.IT_pos
  have hITl : (IT : ℝ) < Fintype.card B := by exact_mod_cast hint.IT_lt
  have hne' : (2 : ℝ) * IT ≠ Fintype.card B := by exact_mod_cast hne
  rw [Cov_ybarHat hint] at h
  simp only [printedCovA8IsCc, y, nuB, nuS, Ty.b, Ty.s, alphaB, nB, cnt, Bool.false_eq_true,
    ite_true, ite_false, zetaB_eq, zetaS_eq, zetaBS_eq, hs, hbs, hb, mul_zero, add_zero,
    sub_zero] at h
  generalize (Fintype.card B : ℝ) = I at hB2 hITl hne' h
  have hI1 : (0 : ℝ) < I - 1 := by linarith
  have hIC : (0 : ℝ) < I - IT := by linarith
  have hI0 : (0 : ℝ) < I := by linarith
  have hz : (0 : ℝ) < 2 * ((I - 1) / I ^ 2) := by positivity
  have hsq : (I - (I - IT)) * IT = (I - IT) * (I - IT) := by
    field_simp at h
    nlinarith [h]
  apply hne'
  nlinarith [hsq]

end ExperimentLib.MasoeroEtAl
