module

public import ExperimentLib.Papers.MasoeroEtAl.VarianceEstimator

/-!
# The printed variance estimator, Theorem 4.5, and Lemma A.18

This file shows that the estimator `Σ̂(γ)` as printed in Theorem 4.4 is biased downward, proves
Theorem 4.5 (a conservative variance estimator for the spillover contrast) for the corrected
`Σ̂(γ)`, refutes it for the printed one, and shows that the general estimator of Lemma A.18
(eq. (15)) is not conservative. A conservative replacement for Lemma A.18 is proved.

## Main definitions

* `biasB`, `biasS`: the factors by which the printed `Σ̂(γ)` undershoots.
* `vHi`, `vHiPrinted`: `2(Σ̂(γ) + Σ̂(γ'))`, the estimator of Theorem 4.5 for `γ = ib`, `γ' = cc`.
* `youngHat`: the estimator of Lemma A.18, `∑_γ β_γ² Σ̂_γ + ∑_{γ ≠ γ'} β_γ β_γ' (Σ̂_γ + Σ̂_γ')`.
* `l1Hat`: the replacement `(∑_γ |β_γ|)(∑_γ |β_γ| Σ̂_γ)`.

## Main results

* `E_sigmaHatPrinted`, `E_sigmaHatPrinted_le`: `E[Σ̂_printed(γ)] = Var(Ȳ̂γ) − biasB E[R̂^B] −
  biasS E[R̂^S] ≤ Var(Ȳ̂γ)`.
* `thm_4_4_printed_false`: for every SMRD and type, a single-column table makes the printed
  `Σ̂(γ)` strictly biased downward.
* `thm_4_5`: **Theorem 4.5** with the corrected `Σ̂`.
* `thm_4_5_printed_false`: with the printed `Σ̂`, Theorem 4.5 fails.
* `lemma_A_18_printed_false`: Lemma A.18 fails with the printed `Σ̂`.
* `lemma_A_18_false`: with the corrected `Σ̂`, the Lemma A.18 estimator of the average treatment
  effect `ȳ(tt) − ȳ(cc)` has negative expectation for a single treated cell.
* `E_l1Hat_ge`: `(∑|β|)(∑|β| Σ̂)` is conservative for every `β`.
-/

@[expose] public section

open scoped BigOperators
open Finset Causalean.Experimentation.DesignBased Causalean.Experimentation.TwoStageInterference

set_option linter.unusedSectionVars false

namespace ExperimentLib.MasoeroEtAl

/-! ### Generic variance facts -/

section Generic

variable {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω)

/-- [`Var X + Var Y + 2 Cov(X, Y) ≥ 0`](goal) under [any finite design](hyp:D): it is
`Var(X + Y)`. -/
lemma var_add_var_add_cov_nonneg (X Y : Ω → ℝ) : 0 ≤ D.Var X + D.Var Y + 2 * D.Cov X Y := by
  have h := D.E_nonneg (fun z => sq_nonneg ((X z - D.E X) + (Y z - D.E Y)))
  have e : D.E (fun z => ((X z - D.E X) + (Y z - D.E Y)) ^ 2) =
      D.Var X + D.Var Y + 2 * D.Cov X Y := by
    simp only [FiniteDesign.Var, FiniteDesign.Cov]
    rw [← FiniteDesign.E_const_mul, ← FiniteDesign.E_add, ← FiniteDesign.E_add]
    exact FiniteDesign.E_congr _ fun z => by ring
  linarith

/-- [`Var X + Var Y − 2 Cov(X, Y) ≥ 0`](goal) under [any finite design](hyp:D): it is
`Var(X − Y)`. -/
lemma var_add_var_sub_cov_nonneg (X Y : Ω → ℝ) : 0 ≤ D.Var X + D.Var Y - 2 * D.Cov X Y := by
  rw [← FiniteDesign.Var_sub]
  exact D.E_nonneg fun _ => sq_nonneg _

/-- [`|c c' Cov(X, Y)| ≤ |c||c'|(Var X + Var Y)/2`](goal) under [any finite design](hyp:D). -/
lemma mul_cov_le (c c' : ℝ) (X Y : Ω → ℝ) :
    c * c' * D.Cov X Y ≤ |c| * |c'| * ((D.Var X + D.Var Y) / 2) := by
  have h1 := var_add_var_add_cov_nonneg D X Y
  have h2 := var_add_var_sub_cov_nonneg D X Y
  have hc : |D.Cov X Y| ≤ (D.Var X + D.Var Y) / 2 := by
    rw [abs_le]; constructor <;> linarith
  calc c * c' * D.Cov X Y ≤ |c * c' * D.Cov X Y| := le_abs_self _
    _ = |c| * |c'| * |D.Cov X Y| := by rw [abs_mul, abs_mul]
    _ ≤ |c| * |c'| * ((D.Var X + D.Var Y) / 2) := by
      apply mul_le_mul_of_nonneg_left hc; positivity

/-- **Variance of a linear combination, bounded.** [`Var(∑ cᵢXᵢ) ≤ (∑|cᵢ|)(∑|cᵢ| Var Xᵢ)`](goal)
under [any finite design](hyp:D), for [any finite family](hyp:s,c,X). -/
theorem var_linear_comb_le {ι : Type*} (s : Finset ι) (c : ι → ℝ) (X : ι → Ω → ℝ) :
    D.Var (fun z => ∑ i ∈ s, c i * X i z) ≤
      (∑ i ∈ s, |c i|) * ∑ i ∈ s, |c i| * D.Var (X i) := by
  rw [FiniteDesign.Var_linear_comb]
  calc ∑ i ∈ s, ∑ j ∈ s, c i * c j * D.Cov (X i) (X j)
      ≤ ∑ i ∈ s, ∑ j ∈ s, |c i| * |c j| * ((D.Var (X i) + D.Var (X j)) / 2) :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => mul_cov_le D _ _ _ _
    _ = (∑ i ∈ s, |c i|) * ∑ i ∈ s, |c i| * D.Var (X i) := by
      have h : ∀ i j, |c i| * |c j| * ((D.Var (X i) + D.Var (X j)) / 2) =
          (|c j| * (|c i| * D.Var (X i))) / 2 + (|c i| * (|c j| * D.Var (X j))) / 2 := by
        intro i j; ring
      simp only [h, sum_add_distrib, ← sum_div, ← sum_mul, ← mul_sum]
      ring

end Generic

variable {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]

/-! ### The printed estimator of Theorem 4.4 -/

/-- The [row-residual bias factor of the printed `Σ̂(γ)`](goal):
`α^B/(1 − α^B) · (J − J_γ)/(J_γ − 1) · (1/(J − 1) − 1/J)`, for [type `γ`](hyp:γ). -/
noncomputable def biasB (B S : Type*) [Fintype B] [Fintype S] (IT JT : ℕ) (γ : Ty) : ℝ :=
  alphaB B IT γ / (1 - alphaB B IT γ) *
    (((Fintype.card S : ℝ) - nS S JT γ) / (nS S JT γ - 1)) *
    (1 / ((Fintype.card S : ℝ) - 1) - 1 / Fintype.card S)

/-- The [column-residual bias factor of the printed `Σ̂(γ)`](goal):
`α^S/(1 − α^S) · (I − I_γ)/(I_γ − 1) · (1/(I − 1) − 1/I)`, for [type `γ`](hyp:γ). -/
noncomputable def biasS (B S : Type*) [Fintype B] [Fintype S] (IT JT : ℕ) (γ : Ty) : ℝ :=
  alphaS S JT γ / (1 - alphaS S JT γ) *
    (((Fintype.card B : ℝ) - nB B IT γ) / (nB B IT γ - 1)) *
    (1 / ((Fintype.card B : ℝ) - 1) - 1 / Fintype.card B)

/-- [The printed `Σ̂(γ)` is the corrected one minus `biasB R̂^B + biasS R̂^S`](goal), pointwise,
for [any assignment](hyp:w). -/
lemma sigmaHatPrinted_eq (IT JT : ℕ) (y : Ty → B → S → ℝ) (γ : Ty)
    (w : (B → Bool) × (S → Bool)) :
    sigmaHatPrinted IT JT y γ w = sigmaHat IT JT y γ w -
      biasB B S IT JT γ * resBHat IT JT y γ w - biasS B S IT JT γ * resSHat IT JT y γ w := by
  unfold sigmaHatPrinted sigmaHat sigmaHatGen biasB biasS
  ring

section Printed

variable {IT JT : ℕ} (hint : Interior B S IT JT) (y : Ty → B → S → ℝ) (γ : Ty)
include hint

/-- [`E[R̂^B] = E[T₄]/(I_γ J_γ) − E[T₁]/I_γ`](goal) under [an SMRD](hyp:hint). -/
lemma E_resBHat : (smrd IT JT hint.hI hint.hJ).E (resBHat IT JT y γ) =
    (smrd IT JT hint.hI hint.hJ).E (T4 y γ) / (nB B IT γ * nS S JT γ) -
      (smrd IT JT hint.hI hint.hJ).E (T1 JT y γ) / nB B IT γ := by
  rw [E_smrd_congr_supp IT JT hint.hI hint.hJ
    (G := fun w => T4 y γ w / (nB B IT γ * nS S JT γ) - T1 JT y γ w / nB B IT γ)
    (fun wb ws hwb hws => resBHat_eq hint y γ hwb hws)]
  simp only [div_eq_mul_inv]
  rw [FiniteDesign.E_sub, FiniteDesign.E_mul_const, FiniteDesign.E_mul_const]

/-- [`E[R̂^S] = E[T₄]/(I_γ J_γ) − E[T₂]/J_γ`](goal) under [an SMRD](hyp:hint). -/
lemma E_resSHat : (smrd IT JT hint.hI hint.hJ).E (resSHat IT JT y γ) =
    (smrd IT JT hint.hI hint.hJ).E (T4 y γ) / (nB B IT γ * nS S JT γ) -
      (smrd IT JT hint.hI hint.hJ).E (T2 IT y γ) / nS S JT γ := by
  rw [E_smrd_congr_supp IT JT hint.hI hint.hJ
    (G := fun w => T4 y γ w / (nB B IT γ * nS S JT γ) - T2 IT y γ w / nS S JT γ)
    (fun wb ws hwb hws => resSHat_eq hint y γ hwb hws)]
  simp only [div_eq_mul_inv]
  rw [FiniteDesign.E_sub, FiniteDesign.E_mul_const, FiniteDesign.E_mul_const]

omit hint in
/-- [`R̂^B ≥ 0`](goal) for [any assignment](hyp:w) when [the type has buyers and
sellers](hyp:hint). -/
lemma resBHat_nonneg (hint : Interior B S IT JT) (w : (B → Bool) × (S → Bool)) :
    0 ≤ resBHat IT JT y γ w := by
  have := hint.nB_pos γ
  have := hint.nS_pos γ
  unfold resBHat aW bW
  apply div_nonneg _ (by positivity)
  exact sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (bsel_nonneg _ _) (bsel_nonneg _ _)) (sq_nonneg _)

omit hint in
/-- [`R̂^S ≥ 0`](goal) for [any assignment](hyp:w) when [the type has buyers and
sellers](hyp:hint). -/
lemma resSHat_nonneg (hint : Interior B S IT JT) (w : (B → Bool) × (S → Bool)) :
    0 ≤ resSHat IT JT y γ w := by
  have := hint.nB_pos γ
  have := hint.nS_pos γ
  unfold resSHat aW bW
  apply div_nonneg _ (by positivity)
  exact sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (bsel_nonneg _ _) (bsel_nonneg _ _)) (sq_nonneg _)

/-- [`biasB > 0`](goal) under [an SMRD with at least two buyers and two sellers of type
`γ`](hyp:hint,hn,hm). -/
lemma biasB_pos (hn : 2 ≤ nB B IT γ) (hm : 2 ≤ nS S JT γ) : 0 < biasB B S IT JT γ := by
  have h1 := alphaB_pos hint γ
  have h2 := hint.nS_lt γ
  have hS2 := hint.card_S_ge
  have hB2 := hint.card_B_ge
  have h3 : 0 < 1 - alphaB B IT γ := by
    rw [one_sub_alphaB hint γ]
    apply div_pos <;> nlinarith
  have h4 : 0 < 1 / ((Fintype.card S : ℝ) - 1) - 1 / Fintype.card S := by
    rw [div_sub_div _ _ (by linarith) (by linarith)]
    apply div_pos <;> nlinarith
  unfold biasB
  have h5 : 0 < ((Fintype.card S : ℝ) - nS S JT γ) / (nS S JT γ - 1) := by
    apply div_pos <;> linarith
  positivity

/-- [`biasS > 0`](goal) under [an SMRD with at least two buyers and two sellers of type
`γ`](hyp:hint,hn,hm). -/
lemma biasS_pos (hn : 2 ≤ nB B IT γ) (hm : 2 ≤ nS S JT γ) : 0 < biasS B S IT JT γ := by
  have h1 := alphaS_pos hint γ
  have h2 := hint.nB_lt γ
  have hS2 := hint.card_S_ge
  have hB2 := hint.card_B_ge
  have h3 : 0 < 1 - alphaS S JT γ := by
    rw [one_sub_alphaS hint γ]
    apply div_pos <;> nlinarith
  have h4 : 0 < 1 / ((Fintype.card B : ℝ) - 1) - 1 / Fintype.card B := by
    rw [div_sub_div _ _ (by linarith) (by linarith)]
    apply div_pos <;> nlinarith
  unfold biasS
  have h5 : 0 < ((Fintype.card B : ℝ) - nB B IT γ) / (nB B IT γ - 1) := by
    apply div_pos <;> linarith
  positivity

/-- **The printed estimator of Theorem 4.4 is biased.** Under [an SMRD with at least two buyers
and two sellers of type `γ`](hyp:hint,hn,hm),
[`E[Σ̂_printed(γ)] = Var(Ȳ̂γ) − biasB E[R̂^B] − biasS E[R̂^S]`](goal). -/
theorem E_sigmaHatPrinted (hn : 2 ≤ nB B IT γ) (hm : 2 ≤ nS S JT γ) :
    (smrd IT JT hint.hI hint.hJ).E (sigmaHatPrinted IT JT y γ) =
      (smrd IT JT hint.hI hint.hJ).Var (ybarHat IT JT y γ) -
        biasB B S IT JT γ * (smrd IT JT hint.hI hint.hJ).E (resBHat IT JT y γ) -
        biasS B S IT JT γ * (smrd IT JT hint.hI hint.hJ).E (resSHat IT JT y γ) := by
  rw [FiniteDesign.E_congr _ (sigmaHatPrinted_eq IT JT y γ), FiniteDesign.E_sub,
    FiniteDesign.E_sub, FiniteDesign.E_const_mul, FiniteDesign.E_const_mul,
    E_sigmaHat hint y γ hn hm]

/-- [`E[Σ̂_printed(γ)] ≤ Var(Ȳ̂γ)`](goal): the printed estimator is never biased upward, under
[an SMRD with at least two buyers and two sellers of type `γ`](hyp:hint,hn,hm). -/
theorem E_sigmaHatPrinted_le (hn : 2 ≤ nB B IT γ) (hm : 2 ≤ nS S JT γ) :
    (smrd IT JT hint.hI hint.hJ).E (sigmaHatPrinted IT JT y γ) ≤
      (smrd IT JT hint.hI hint.hJ).Var (ybarHat IT JT y γ) := by
  rw [E_sigmaHatPrinted hint y γ hn hm]
  have h1 := biasB_pos hint γ hn hm
  have h2 := biasS_pos hint γ hn hm
  have h3 := (smrd IT JT hint.hI hint.hJ).E_nonneg (resBHat_nonneg y γ hint)
  have h4 := (smrd IT JT hint.hI hint.hJ).E_nonneg (resSHat_nonneg y γ hint)
  nlinarith

/-- [A table with `Q₀ = Q_B = I` and `Q_S = Q_T = I²`](goal) (such as a single column, or its
negative) has [`E[R̂^B] = (J_γ − 1)/(J J_γ)` and `E[R̂^S] = 0`](goal), under [an
SMRD](hyp:hint). -/
theorem E_res_of_colLike (h0 : P0 (y γ) (y γ) = Fintype.card B)
    (hb : PB (y γ) (y γ) = Fintype.card B) (hs : PS (y γ) (y γ) = (Fintype.card B : ℝ) ^ 2) :
    (smrd IT JT hint.hI hint.hJ).E (resBHat IT JT y γ) =
        (nS S JT γ - 1) / (Fintype.card S * nS S JT γ) ∧
      (smrd IT JT hint.hI hint.hJ).E (resSHat IT JT y γ) = 0 := by
  have hB2 := hint.card_B_ge
  have hS2 := hint.card_S_ge
  have hn := hint.nB_pos γ
  have hm := hint.nS_pos γ
  rw [E_resBHat hint y γ, E_resSHat hint y γ, E_T4 hint y γ, E_T1 hint y γ, E_T2 hint y γ,
    h0, hb, hs, piSide_eq_cnt, piSide_eq_cnt, kap_eq_cnt (Fintype.card B) IT γ.b,
    kap_eq_cnt (Fintype.card S) JT γ.s]
  have hnB : cnt (Fintype.card B) IT γ.b = nB B IT γ := rfl
  have hnS : cnt (Fintype.card S) JT γ.s = nS S JT γ := rfl
  rw [hnB, hnS]
  generalize nB B IT γ = n at *
  generalize nS S JT γ = m at *
  generalize (Fintype.card B : ℝ) = I at *
  generalize (Fintype.card S : ℝ) = J at *
  have hI1 : I - 1 ≠ 0 := by linarith
  have hJ1 : J - 1 ≠ 0 := by linarith
  have hI0 : I ≠ 0 := by linarith
  have hJ0 : J ≠ 0 := by linarith
  have hn0 : n ≠ 0 := by linarith
  have hm0 : m ≠ 0 := by linarith
  constructor
  · field_simp; ring
  · field_simp; ring

omit hint in
/-- [The single-column table has `Q₀ = Q_B = I`, `Q_S = Q_T = I²`](goal), for [any
column](hyp:j₀). -/
lemma colTable_P (j₀ : S) :
    P0 (colTable (B := B) j₀) (colTable j₀) = Fintype.card B ∧
      PB (colTable (B := B) j₀) (colTable j₀) = Fintype.card B ∧
      PS (colTable (B := B) j₀) (colTable j₀) = (Fintype.card B : ℝ) ^ 2 ∧
      PT (colTable (B := B) j₀) (colTable j₀) = (Fintype.card B : ℝ) ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [P0, PB, PS, PT, colTable, sq]

/-- **Theorem 4.4 as printed is false.** Under [any SMRD with at least two buyers and two
sellers of type `γ`](hyp:hint,hn,hm), when [type `γ` has the single-column table as
outcomes](hyp:j₀), [the printed `Σ̂(γ)` has expectation strictly below
`Var(Ȳ̂γ)`](goal). -/
theorem thm_4_4_printed_false (hn : 2 ≤ nB B IT γ) (hm : 2 ≤ nS S JT γ) (j₀ : S) :
    (smrd IT JT hint.hI hint.hJ).E (sigmaHatPrinted IT JT (fun _ => colTable j₀) γ) <
      (smrd IT JT hint.hI hint.hJ).Var (ybarHat IT JT (fun _ => colTable j₀) γ) := by
  obtain ⟨h0, hb, hs, -⟩ := colTable_P (B := B) j₀
  obtain ⟨hR, hC⟩ := E_res_of_colLike hint (fun _ => colTable j₀) γ h0 hb hs
  rw [E_sigmaHatPrinted hint _ γ hn hm, hR, hC]
  have h1 := biasB_pos hint γ hn hm
  have hS2 := hint.card_S_ge
  have h2 : 0 < (nS S JT γ - 1) / (Fintype.card S * nS S JT γ) := by
    apply div_pos <;> nlinarith
  nlinarith

end Printed

/-! ### Theorem 4.5 -/

/-- The [estimator `2(Σ̂(γ) + Σ̂(γ'))` of Theorem 4.5](goal) with the corrected `Σ̂`, for [types
`γ`, `γ'`](hyp:γ,γ'). The theorem takes `γ = ib`, `γ' = cc`. -/
noncomputable def vHi (IT JT : ℕ) (y : Ty → B → S → ℝ) (γ γ' : Ty)
    (w : (B → Bool) × (S → Bool)) : ℝ :=
  2 * (sigmaHat IT JT y γ w + sigmaHat IT JT y γ' w)

/-- The [estimator `2(Σ̂(γ) + Σ̂(γ'))` of Theorem 4.5](goal) with the printed `Σ̂`, for [types
`γ`, `γ'`](hyp:γ,γ'). -/
noncomputable def vHiPrinted (IT JT : ℕ) (y : Ty → B → S → ℝ) (γ γ' : Ty)
    (w : (B → Bool) × (S → Bool)) : ℝ :=
  2 * (sigmaHatPrinted IT JT y γ w + sigmaHatPrinted IT JT y γ' w)

section Thm45

variable {IT JT : ℕ} (hint : Interior B S IT JT) (y : Ty → B → S → ℝ)
include hint

/-- **Theorem 4.5 (with the corrected `Σ̂`).** Under [an SMRD with at least two buyers and two
sellers of types `γ` and `γ'`](hyp:hint,hn,hm,hn',hm'), [`2(Σ̂(γ) + Σ̂(γ'))` is conservative
for `Var(Ȳ̂γ − Ȳ̂γ')`](goal). The paper's case is `γ = ib`, `γ' = cc`, the buyer spillover
`τ̂^B_spill`. -/
theorem thm_4_5 (γ γ' : Ty) (hn : 2 ≤ nB B IT γ) (hm : 2 ≤ nS S JT γ)
    (hn' : 2 ≤ nB B IT γ') (hm' : 2 ≤ nS S JT γ') :
    (smrd IT JT hint.hI hint.hJ).Var (fun w => ybarHat IT JT y γ w - ybarHat IT JT y γ' w) ≤
      (smrd IT JT hint.hI hint.hJ).E (vHi IT JT y γ γ') := by
  unfold vHi
  rw [FiniteDesign.E_const_mul, FiniteDesign.E_add, E_sigmaHat hint y γ hn hm,
    E_sigmaHat hint y γ' hn' hm', FiniteDesign.Var_sub]
  have := var_add_var_add_cov_nonneg (smrd IT JT hint.hI hint.hJ) (ybarHat IT JT y γ)
    (ybarHat IT JT y γ')
  linarith

/-- The [outcomes of the Theorem 4.5 counterexample](goal): [a single column `j₀`](hyp:j₀) with
outcome `1` under `ib`, `−1` under `cc`, and `0` under the other types. -/
def spillTable (j₀ : S) : Ty → B → S → ℝ := fun γ i j =>
  if γ = .ib then colTable j₀ i j else if γ = .cc then -colTable j₀ i j else 0

omit hint in
lemma spillTable_ib (j₀ : S) : spillTable (B := B) j₀ .ib = colTable j₀ := rfl

omit hint in
lemma spillTable_cc (j₀ : S) :
    spillTable (B := B) j₀ .cc = fun i j => -colTable j₀ i j := rfl

/-- **Theorem 4.5 with the printed `Σ̂` is false.** Under [any SMRD with at least two selected
and two unselected buyers and at least two unselected sellers](hyp:hint,hn,hn',hm), for [the
single-column outcomes `spillTable j₀`](hyp:j₀), [`E[2(Σ̂_printed(ib) + Σ̂_printed(cc))] <
Var(Ȳ̂ib − Ȳ̂cc)`](goal). -/
theorem thm_4_5_printed_false (hn : 2 ≤ nB B IT .ib) (hn' : 2 ≤ nB B IT .cc)
    (hm : 2 ≤ nS S JT .ib) (j₀ : S) :
    (smrd IT JT hint.hI hint.hJ).E (vHiPrinted IT JT (spillTable j₀) .ib .cc) <
      (smrd IT JT hint.hI hint.hJ).Var
        (fun w => ybarHat IT JT (spillTable j₀) .ib w - ybarHat IT JT (spillTable j₀) .cc w) := by
  have hm' : 2 ≤ nS S JT .cc := hm
  obtain ⟨h0, hb, hs, ht⟩ := colTable_P (B := B) j₀
  have hneg : ∀ (P : (B → S → ℝ) → (B → S → ℝ) → ℝ),
      (P = P0 ∨ P = PB ∨ P = PS ∨ P = PT) →
      P (fun i j => -colTable j₀ i j) (fun i j => -colTable j₀ i j) =
        P (colTable j₀) (colTable j₀) ∧
      P (colTable j₀) (fun i j => -colTable j₀ i j) = -P (colTable j₀) (colTable j₀) := by
    rintro P (rfl | rfl | rfl | rfl) <;>
      simp [P0, PB, PS, PT, sum_neg_distrib, neg_mul, mul_neg]
  obtain ⟨n0, m0⟩ := hneg P0 (Or.inl rfl)
  obtain ⟨nb, mb⟩ := hneg PB (Or.inr (Or.inl rfl))
  obtain ⟨ns, ms⟩ := hneg PS (Or.inr (Or.inr (Or.inl rfl)))
  obtain ⟨nt, mt⟩ := hneg PT (Or.inr (Or.inr (Or.inr rfl)))
  -- the printed estimators
  obtain ⟨hR, hC⟩ := E_res_of_colLike hint (spillTable j₀) .ib
    (by rw [spillTable_ib]; exact h0) (by rw [spillTable_ib]; exact hb)
    (by rw [spillTable_ib]; exact hs)
  obtain ⟨hR', hC'⟩ := E_res_of_colLike hint (spillTable j₀) .cc
    (by rw [spillTable_cc, n0]; exact h0) (by rw [spillTable_cc, nb]; exact hb)
    (by rw [spillTable_cc, ns]; exact hs)
  unfold vHiPrinted
  rw [FiniteDesign.E_const_mul, FiniteDesign.E_add, E_sigmaHatPrinted hint _ _ hn hm,
    E_sigmaHatPrinted hint _ _ hn' hm', hR, hC, hR', hC', FiniteDesign.Var_sub]
  -- `Var(Ȳ̂ib) + Var(Ȳ̂cc) + 2 Cov = 0`
  have hzero : (smrd IT JT hint.hI hint.hJ).Var (ybarHat IT JT (spillTable j₀) .ib) +
      (smrd IT JT hint.hI hint.hJ).Var (ybarHat IT JT (spillTable j₀) .cc) +
      2 * (smrd IT JT hint.hI hint.hJ).Cov (ybarHat IT JT (spillTable j₀) .ib)
        (ybarHat IT JT (spillTable j₀) .cc) = 0 := by
    have hB2 := hint.card_B_ge
    have hS2 := hint.card_S_ge
    have hB0 : (Fintype.card B : ℝ) ≠ 0 := by linarith
    have hS0 : (Fintype.card S : ℝ) ≠ 0 := by linarith
    rw [Var_ybarHat hint, Var_ybarHat hint, Cov_ybarHat hint, zetaB_eq, zetaS_eq, zetaBS_eq]
    simp only [sigB, sigS, sigBS, crossB_eq hB0 hS0, crossS_eq hB0 hS0, crossBS_eq hB0 hS0,
      spillTable_ib, spillTable_cc, n0, nb, ns, nt, m0, mb, ms, mt, h0, hb, hs, ht]
    simp only [nuB, nuS, alphaB, alphaS, nB, nS, cnt, Ty.b, Ty.s, Bool.false_eq_true,
      Bool.true_eq_false, ↓reduceIte]
    have hJT : (JT : ℝ) < Fintype.card S := by exact_mod_cast hint.JT_lt
    have hJT0 : (Fintype.card S : ℝ) - JT ≠ 0 := by linarith
    have hS1 : (Fintype.card S : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  have h1 := biasB_pos hint .ib hn hm
  have h2 := biasB_pos hint .cc hn' hm'
  have hS2 := hint.card_S_ge
  have h3 : 0 < (nS S JT .ib - 1) / (Fintype.card S * nS S JT .ib) := by
    apply div_pos <;> nlinarith
  have h4 : (nS S JT .cc - 1) / (Fintype.card S * nS S JT .cc) =
      (nS S JT .ib - 1) / (Fintype.card S * nS S JT .ib) := rfl
  rw [h4]
  nlinarith

end Thm45

/-! ### Lemma A.18 -/

/-- The [estimator of Lemma A.18 (eq. (15))](goal):
`∑_γ β_γ² Σ̂_γ + ∑_{γ ≠ γ'} β_γ β_γ' (Σ̂_γ + Σ̂_γ')`, the second sum over ordered pairs, for
[coefficients `β` and per-type variance estimates `σ`](hyp:β,σ). -/
noncomputable def youngHat (β σ : Ty → ℝ) : ℝ :=
  ∑ γ, β γ ^ 2 * σ γ + ∑ γ, ∑ γ', if γ = γ' then 0 else β γ * β γ' * (σ γ + σ γ')

/-- The [estimator of Lemma A.18 read with unordered pairs](goal):
`∑_γ β_γ² Σ̂_γ + ∑_{γ < γ'} β_γ β_γ' (Σ̂_γ + Σ̂_γ')`, written as half the ordered sum, for
[coefficients `β` and per-type variance estimates `σ`](hyp:β,σ). The paper writes the second sum
as `2∑_{γ ≠ γ'}` in its general variance formula, so the reading is ambiguous. -/
noncomputable def youngHatUnordered (β σ : Ty → ℝ) : ℝ :=
  ∑ γ, β γ ^ 2 * σ γ + (1 / 2) * ∑ γ, ∑ γ', if γ = γ' then 0 else β γ * β γ' * (σ γ + σ γ')

/-- The [conservative replacement `(∑_γ |β_γ|)(∑_γ |β_γ| σ_γ)`](goal) for [coefficients `β` and
per-type variance estimates `σ`](hyp:β,σ). -/
noncomputable def l1Hat (β σ : Ty → ℝ) : ℝ := (∑ γ, |β γ|) * ∑ γ, |β γ| * σ γ

/-- The [average treatment effect coefficients](goal) `β = (−1, 0, 0, 1)` on `(cc, ib, is, tt)`,
so that `τ(β) = ȳ(tt) − ȳ(cc)`. -/
def ateCoef : Ty → ℝ
  | .cc => -1
  | .ib => 0
  | .is => 0
  | .tt => 1

/-- [For the average treatment effect, the Lemma A.18 estimator is `−(σ_cc + σ_tt)`](goal), for
[any per-type variance estimates](hyp:σ). -/
lemma youngHat_ate (σ : Ty → ℝ) : youngHat ateCoef σ = -(σ .cc + σ .tt) := by
  simp only [youngHat, Ty.sum_eq, ateCoef]
  simp
  ring

/-- [For the average treatment effect, the unordered reading of the Lemma A.18 estimator is
`0`](goal), for [any per-type variance estimates](hyp:σ). -/
lemma youngHatUnordered_ate (σ : Ty → ℝ) : youngHatUnordered ateCoef σ = 0 := by
  simp only [youngHatUnordered, Ty.sum_eq, ateCoef]
  simp
  ring

/-- The [single-treated-cell outcomes](goal): [cell `(i₀, j₀)`](hyp:i₀,j₀) has outcome `1`
under `tt`; everything else is `0`. -/
def ateTable (i₀ : B) (j₀ : S) : Ty → B → S → ℝ := fun γ =>
  if γ = .tt then cellTable i₀ j₀ else fun _ _ => 0

/-- [For a single treated cell, `τ̂` of the average treatment effect is `Ȳ̂tt`](goal), since
[the `cc` outcomes vanish](hyp:i₀,j₀). -/
lemma tauHat_ateTable {IT JT : ℕ} (i₀ : B) (j₀ : S) :
    tauHat IT JT ateCoef (ateTable i₀ j₀) = ybarHat IT JT (ateTable i₀ j₀) .tt := by
  funext w
  simp [tauHat, ateCoef, ateTable, ybarHat, twoStat]

section LemmaA18

variable {IT JT : ℕ} (hint : Interior B S IT JT)
include hint

/-- [A table of zeros has `Var(Ȳ̂γ) = 0`](goal) under [an SMRD](hyp:hint), for [outcomes that
vanish for type `γ`](hyp:h). -/
lemma Var_ybarHat_zero (y : Ty → B → S → ℝ) (γ : Ty) (h : y γ = fun _ _ => 0) :
    (smrd IT JT hint.hI hint.hJ).Var (ybarHat IT JT y γ) = 0 := by
  rw [Var_ybarHat hint, h]
  simp [sigB, sigS, sigBS, crossB, crossS, crossBS, dB, dS, dBS, rowMean, colMean, mu]

/-- [`Var(Ȳ̂tt) > 0` for a single treated cell](goal) under [an SMRD](hyp:hint). -/
lemma Var_ybarHat_ateTable_pos (i₀ : B) (j₀ : S) :
    0 < (smrd IT JT hint.hI hint.hJ).Var (ybarHat IT JT (ateTable i₀ j₀) .tt) := by
  rw [Var_ybarHat hint]
  have h1 := alphaB_pos hint .tt
  have h2 := alphaS_pos hint .tt
  have h3 := sigBS_cellTable_pos hint.card_B_ge hint.card_S_ge i₀ j₀
  have hB : 0 ≤ sigB (cellTable i₀ j₀) := by
    unfold sigB crossB
    apply div_nonneg (sum_nonneg fun i _ => mul_self_nonneg _) (Nat.cast_nonneg _)
  have hS : 0 ≤ sigS (cellTable i₀ j₀) := by
    unfold sigS crossS
    apply div_nonneg (sum_nonneg fun i _ => mul_self_nonneg _) (Nat.cast_nonneg _)
  show 0 < alphaB B IT .tt * sigB (cellTable i₀ j₀) + alphaS S JT .tt * sigS (cellTable i₀ j₀) +
    alphaB B IT .tt * alphaS S JT .tt * sigBS (cellTable i₀ j₀)
  positivity

/-- **Lemma A.18 (eq. (15)) is false.** Under [any SMRD with at least two buyers and two
sellers of types `cc` and `tt`](hyp:hint,hn,hm,hn',hm'), for [a single treated
cell](hyp:i₀,j₀), [the Lemma A.18 estimator of the average treatment effect, built from the
unbiased `Σ̂`, has negative expectation, and `Var(τ̂) > 0`](goal). -/
theorem lemma_A_18_false (hn : 2 ≤ nB B IT .cc) (hm : 2 ≤ nS S JT .cc)
    (hn' : 2 ≤ nB B IT .tt) (hm' : 2 ≤ nS S JT .tt) (i₀ : B) (j₀ : S) :
    (smrd IT JT hint.hI hint.hJ).E
        (fun w => youngHat ateCoef (fun γ => sigmaHat IT JT (ateTable i₀ j₀) γ w)) < 0 ∧
      0 < (smrd IT JT hint.hI hint.hJ).Var (tauHat IT JT ateCoef (ateTable i₀ j₀)) := by
  constructor
  · simp only [youngHat_ate]
    rw [FiniteDesign.E_neg, FiniteDesign.E_add, E_sigmaHat hint _ _ hn hm,
      E_sigmaHat hint _ _ hn' hm', Var_ybarHat_zero hint _ .cc rfl]
    have := Var_ybarHat_ateTable_pos hint i₀ j₀
    linarith
  · rw [tauHat_ateTable]
    exact Var_ybarHat_ateTable_pos hint i₀ j₀

/-- The [single-treated-column outcomes](goal): [column `j₀`](hyp:j₀) has outcome `1` under `tt`;
everything else is `0`. -/
def ateColTable (j₀ : S) : Ty → B → S → ℝ := fun γ =>
  if γ = .tt then colTable j₀ else fun _ _ => 0

/-- **Lemma A.18 (eq. (15)) with the printed `Σ̂` is false.** Under [any SMRD with at least two
buyers and two sellers of type `tt`](hyp:hint,hn,hm), for [a single treated column](hyp:j₀), [the
Lemma A.18 estimator of the average treatment effect, built from the `Σ̂` printed in Theorem 4.4,
has negative expectation, and `Var(τ̂) > 0`](goal). -/
theorem lemma_A_18_printed_false (hn : 2 ≤ nB B IT .tt) (hm : 2 ≤ nS S JT .tt) (j₀ : S) :
    (smrd IT JT hint.hI hint.hJ).E
        (fun w => youngHat ateCoef
          (fun γ => sigmaHatPrinted IT JT (ateColTable (B := B) j₀) γ w)) < 0 ∧
      0 < (smrd IT JT hint.hI hint.hJ).Var
        (tauHat IT JT ateCoef (ateColTable (B := B) j₀)) := by
  have hB2 := hint.card_B_ge
  have hS2 := hint.card_S_ge
  have hB0 : (Fintype.card B : ℝ) ≠ 0 := by linarith
  have hnl := hint.nB_lt .tt
  have hml := hint.nS_lt .tt
  obtain ⟨h0, hb, hs, -⟩ := colTable_P (B := B) j₀
  obtain ⟨hR, hC⟩ := E_res_of_colLike hint (ateColTable (B := B) j₀) .tt h0 hb hs
  obtain ⟨hsB, hsBS, hsS⟩ := colTable_sigmas (B := B) hB0 hS2 j₀
  have hV : (smrd IT JT hint.hI hint.hJ).Var (ybarHat IT JT (ateColTable (B := B) j₀) .tt) =
      alphaS S JT .tt * (((Fintype.card S : ℝ) - 1) / (Fintype.card S : ℝ) ^ 2) := by
    rw [Var_ybarHat hint, show ateColTable (B := B) j₀ .tt = colTable j₀ from rfl]
    simp only [sigB, sigS, sigBS, hsB, hsBS, hsS]
    ring
  have hVpos : 0 < (smrd IT JT hint.hI hint.hJ).Var
      (ybarHat IT JT (ateColTable (B := B) j₀) .tt) := by
    rw [hV]
    have h1 := alphaS_pos hint .tt
    have h2 : 0 < ((Fintype.card S : ℝ) - 1) / (Fintype.card S : ℝ) ^ 2 := by
      apply div_pos <;> nlinarith
    positivity
  have hcc : ∀ w, sigmaHatPrinted IT JT (ateColTable (B := B) j₀) .cc w = 0 := fun w => by
    simp [sigmaHatPrinted, sigmaHatGen, sigBHat, sigSHat, sigBSHat, resBHat, resSHat, rowHat,
      colHat, ybarHat, twoStat, ateColTable]
  have htau : tauHat IT JT ateCoef (ateColTable (B := B) j₀) =
      ybarHat IT JT (ateColTable (B := B) j₀) .tt := by
    funext w
    simp [tauHat, ateCoef, ateColTable, ybarHat, twoStat]
  refine ⟨?_, htau ▸ hVpos⟩
  simp only [youngHat_ate, hcc, zero_add]
  rw [FiniteDesign.E_neg, neg_lt_zero, E_sigmaHatPrinted hint _ _ hn hm, hR, hC, mul_zero, sub_zero,
    sub_pos, hV]
  unfold biasB alphaS
  rw [one_sub_alphaB hint .tt]
  unfold alphaB
  generalize nB B IT .tt = n at *
  generalize nS S JT .tt = m at *
  generalize (Fintype.card B : ℝ) = I at *
  generalize (Fintype.card S : ℝ) = J at *
  have e1 : (J - m) / (m * (J - 1)) * ((J - 1) / J ^ 2) -
      (I - n) / (n * (I - 1)) / (I * (n - 1) / (n * (I - 1))) * ((J - m) / (m - 1)) *
        (1 / (J - 1) - 1 / J) * ((m - 1) / (J * m)) =
      (J - m) / (m * J ^ 2) * (1 - (I - n) / (I * (n - 1) * (J - 1))) := by
    have : n - 1 ≠ 0 := by linarith
    have : m - 1 ≠ 0 := by linarith
    have : I - 1 ≠ 0 := by linarith
    have : J - 1 ≠ 0 := by linarith
    have : J ≠ 0 := by linarith
    have : n ≠ 0 := by linarith
    have : m ≠ 0 := by linarith
    field_simp
    ring
  have h1 : (I - n) / (I * (n - 1) * (J - 1)) < 1 := by
    have h2 : I ≤ I * (n - 1) := by nlinarith
    have h3 : I * (n - 1) ≤ I * (n - 1) * (J - 1) := by nlinarith
    rw [div_lt_one (by nlinarith)]
    linarith
  have h2 : 0 < (J - m) / (m * J ^ 2) := div_pos (by linarith) (by positivity)
  have h3 := mul_pos h2 (sub_pos.2 h1)
  rw [← e1] at h3
  linarith

/-- **Lemma A.18 read with unordered pairs is also false.** Under [an SMRD](hyp:hint), for [a single
treated cell](hyp:i₀,j₀), [the expectation of the unordered estimator is strictly below
`Var(τ̂)`](goal); the estimator is identically `0` for the average treatment effect. -/
theorem lemma_A_18_unordered_false (i₀ : B) (j₀ : S) :
    (smrd IT JT hint.hI hint.hJ).E
        (fun w => youngHatUnordered ateCoef (fun γ => sigmaHat IT JT (ateTable i₀ j₀) γ w)) <
      (smrd IT JT hint.hI hint.hJ).Var (tauHat IT JT ateCoef (ateTable i₀ j₀)) := by
  simp only [youngHatUnordered_ate]
  rw [tauHat_ateTable]
  have := Var_ybarHat_ateTable_pos hint i₀ j₀
  simpa [FiniteDesign.E_const] using this

/-- **Replacement for Lemma A.18.** Under [an SMRD with at least two buyers and two sellers of
every type](hyp:hint,hn,hm), [`(∑|β|)(∑|β| Σ̂)` is conservative for `Var(τ̂(β))`](goal), for
[every `β` and all outcomes](hyp:β,y). -/
theorem E_l1Hat_ge (hn : ∀ γ, 2 ≤ nB B IT γ) (hm : ∀ γ, 2 ≤ nS S JT γ) (β : Ty → ℝ)
    (y : Ty → B → S → ℝ) :
    (smrd IT JT hint.hI hint.hJ).Var (tauHat IT JT β y) ≤
      (smrd IT JT hint.hI hint.hJ).E (fun w => l1Hat β (fun γ => sigmaHat IT JT y γ w)) := by
  have htau : tauHat IT JT β y = fun w => ∑ γ, β γ * ybarHat IT JT y γ w := by
    funext w; rw [Ty.sum_eq]; rfl
  rw [htau]
  unfold l1Hat
  rw [FiniteDesign.E_const_mul, FiniteDesign.E_sum]
  simp only [FiniteDesign.E_const_mul, E_sigmaHat hint y _ (hn _) (hm _)]
  exact var_linear_comb_le _ _ _ _

end LemmaA18

end ExperimentLib.MasoeroEtAl
