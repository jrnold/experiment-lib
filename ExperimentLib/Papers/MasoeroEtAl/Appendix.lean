module

public import ExperimentLib.Papers.MasoeroEtAl.Bounds

/-!
# Appendix A lemmas

The intermediate results of Appendix A: the linear representation of `Ȳ̂γ` (Lemma A.2), the
moments of the demeaned selection indicators (Lemma A.3), simple random sampling without
replacement (Lemma A.10), and the expectations of the sample variance components (Lemmas A.11,
A.12, A.13, A.15) with the sum-of-squares decomposition (Lemma A.14).

## Main definitions

* `bB`, `bS`: the paper's `B^B_γ` and `B^S_γ` (eq. (A.8)), in closed form: the average variance
  of a partial row (column) mean over a uniform subset of `J_γ` columns (`I_γ` rows). The paper
  writes them as averages over all subsets; the closed form is the SRSWOR variance of Lemma A.10.
* `srsMean`, `srsVar`: the plug-in mean and variance of one arm of a completely randomized
  experiment (Lemma A.10).

## Main results

* `lemma_A_2`: on the support, `Ȳ̂γ = ȳ + (1/I_γ)∑ δ^B + (1/J_γ)∑ δ^S + (1/(I_γ J_γ))∑∑ δ^{BS}`
  over the selected rows and columns.
* `lemma_A_3_*`: `E[D_i] = 0`, `Var(D_i) = I_T I_C/I²`, `Cov(D_i, D_i') = −I_T I_C/(I²(I − 1))`,
  and buyer and seller indicators are uncorrelated.
* `lemma_A_10_*`: unbiased mean, its variance, the expected sample variance, and the unbiased
  variance estimator, for either arm of a completely randomized experiment.
* `lemma_A_11` to `lemma_A_15`: the expectations of `∑(r̂ᵢ − ȳ)²`, `Σ̂^B`, `Σ̂^S`, `Σ̂^{BS}`, and
  the
  decomposition `∑∑(x − x̄)² = J∑(r̄ᵢ − x̄)² + I∑(c̄ⱼ − x̄)² + ∑∑(x − r̄ᵢ − c̄ⱼ + x̄)²`.
* `lemma_A_14_printed_false`: Lemma A.14 as printed has `J` in place of `I` on the column term.
-/

@[expose] public section

open scoped BigOperators
open Finset Causalean.Experimentation.DesignBased Causalean.Experimentation.TwoStageInterference

set_option linter.unusedSectionVars false

namespace ExperimentLib.MasoeroEtAl

/-! ### Lemma A.3: demeaned selection indicators -/

section Demeaned

variable {U : Type*} [Fintype U] [DecidableEq U] (K : ℕ) (hK : K ≤ Fintype.card U)

/-- [`linStat true` of a unit vector is that unit's indicator](goal), for [any unit `i` and
selection `z`](hyp:i,z). -/
lemma linStat_single (i : U) (z : U → Bool) :
    linStat true (fun u => if u = i then (1 : ℝ) else 0) z = bsel true (z i) := by
  simp [linStat]

/-- **Lemma A.3, mean.** [`E[W_i − K/N] = 0`](goal) under [`crdOn K`](hyp:hK). -/
theorem lemma_A_3_mean (i : U) :
    (crdOn K hK).E (fun z => bsel true (z i) - (K : ℝ) / Fintype.card U) = 0 := by
  rw [FiniteDesign.E_sub, E_bsel, FiniteDesign.E_const]
  simp [piSide]

/-- **Lemma A.3, covariance.** For [`N ≥ 2` units and `i`, `i'`](hyp:hN,i,i'),
[`Cov(W_i, W_i') = K(N − K)/N²` if `i = i'` and `−K(N − K)/(N²(N − 1))` otherwise](goal), under
[`crdOn K`](hyp:hK). Demeaning does not change covariances. -/
theorem lemma_A_3_cov (hN : 2 ≤ Fintype.card U) (i i' : U) :
    (crdOn K hK).Cov (fun z => bsel true (z i)) (fun z => bsel true (z i')) =
      if i = i' then (K : ℝ) * ((Fintype.card U : ℝ) - K) / (Fintype.card U : ℝ) ^ 2
      else -((K : ℝ) * ((Fintype.card U : ℝ) - K) /
        ((Fintype.card U : ℝ) ^ 2 * ((Fintype.card U : ℝ) - 1))) := by
  have hN' : (2 : ℝ) ≤ Fintype.card U := by exact_mod_cast hN
  have h0 : (Fintype.card U : ℝ) ≠ 0 := by linarith
  have h1 : (Fintype.card U : ℝ) - 1 ≠ 0 := by linarith
  rw [FiniteDesign.Cov_eq]
  have hprod := E_linStat_mul K hK hN true true (fun u => if u = i then (1 : ℝ) else 0)
    (fun u => if u = i' then (1 : ℝ) else 0)
  simp only [linStat_single] at hprod
  rw [hprod, E_bsel, E_bsel]
  by_cases h : i = i'
  · subst h; simp [sgn, kap, piSide]; field_simp
  · have h' : i' ≠ i := Ne.symm h
    simp [sgn, kap, piSide, h, h']; field_simp

/-- **Lemma A.3, independence.** [Buyer and seller indicators are uncorrelated](goal) under [the
SMRD](hyp:hI,hJ), for [any functions of each side](hyp:f,g). -/
theorem lemma_A_3_indep {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]
    (IT JT : ℕ) (hI : IT ≤ Fintype.card B) (hJ : JT ≤ Fintype.card S) (f : (B → Bool) → ℝ)
    (g : (S → Bool) → ℝ) :
    (smrd IT JT hI hJ).Cov (fun w => f w.1) (fun w => g w.2) = 0 := by
  rw [FiniteDesign.Cov_eq, E_smrd, E_smrd, E_smrd]
  simp only [FiniteDesign.E_const_mul, FiniteDesign.E_const]
  rw [FiniteDesign.E_mul_const]
  ring

end Demeaned

/-! ### Lemma A.10: one arm of a completely randomized experiment -/

section SRS

variable {U : Type*} [Fintype U] [DecidableEq U] (K : ℕ) (hK : K ≤ Fintype.card U)

/-- The [plug-in mean of arm `s`](goal) `(1/n_s) ∑_{zᵢ = s} yᵢ` for [arm `s`, outcomes `y`,
selection `z`](hyp:s,y,z). -/
noncomputable def srsMean (s : Bool) (y : U → ℝ) (z : U → Bool) : ℝ :=
  linStat s y z / cnt (Fintype.card U) K s

/-- The [plug-in variance of arm `s`](goal) `(1/n_s) ∑_{zᵢ = s} (yᵢ − Ȳ̂)²` for [arm `s`,
outcomes `y`, selection `z`](hyp:s,y,z). -/
noncomputable def srsVar (s : Bool) (y : U → ℝ) (z : U → Bool) : ℝ :=
  (∑ i, bsel s (z i) * (y i - srsMean K s y z) ^ 2) / cnt (Fintype.card U) K s

/-- The [population mean `ȳ`](goal) of [outcomes `y`](hyp:y). -/
noncomputable def popMean (y : U → ℝ) : ℝ := (∑ i, y i) / Fintype.card U

/-- The [population variance `s_y = (1/N) ∑ (yᵢ − ȳ)²`](goal) of [outcomes `y`](hyp:y). -/
noncomputable def popVar (y : U → ℝ) : ℝ := (∑ i, (y i - popMean y) ^ 2) / Fintype.card U

/-- [`N s_y = ∑ y² − (∑ y)²/N`](goal) for [a nonempty population](hyp:hN). -/
lemma popVar_mul (hN : (Fintype.card U : ℝ) ≠ 0) (y : U → ℝ) :
    (Fintype.card U : ℝ) * popVar y = ∑ i, y i ^ 2 - (∑ i, y i) ^ 2 / Fintype.card U := by
  have h := sum_mul_sub_sq (fun _ => (1 : ℝ)) y (Fintype.card U) (popMean y)
    (by simp) (by simp only [one_mul, popMean]; field_simp)
  simp only [one_mul] at h
  unfold popVar
  rw [h, popMean]
  field_simp

variable (s : Bool) (hn : 2 ≤ cnt (Fintype.card U) K s) (hN : 2 ≤ Fintype.card U)
include hn hN

/-- **Lemma A.10, mean.** [`E[Ȳ̂] = ȳ`](goal) under [`crdOn K` with at least two units in arm
`s`](hyp:hn,hN). -/
theorem lemma_A_10_mean (y : U → ℝ) : (crdOn K hK).E (srsMean K s y) = popMean y := by
  have hN' : (2 : ℝ) ≤ Fintype.card U := by exact_mod_cast hN
  have hn0 : cnt (Fintype.card U) K s ≠ 0 := by linarith
  unfold srsMean popMean
  simp only [div_eq_mul_inv]
  rw [FiniteDesign.E_mul_const, E_linStat, piSide_eq_cnt]
  field_simp

/-- **Lemma A.10, variance.** [`Var(Ȳ̂) = (N − n)/(n(N − 1)) s_y`](goal) under [`crdOn K` with at
least two units in arm `s`](hyp:hn,hN). -/
theorem lemma_A_10_var (y : U → ℝ) :
    (crdOn K hK).Var (srsMean K s y) =
      ((Fintype.card U : ℝ) - cnt (Fintype.card U) K s) /
        (cnt (Fintype.card U) K s * ((Fintype.card U : ℝ) - 1)) * popVar y := by
  have hN' : (2 : ℝ) ≤ Fintype.card U := by exact_mod_cast hN
  have h0 : (Fintype.card U : ℝ) ≠ 0 := by linarith
  have h1 : (Fintype.card U : ℝ) - 1 ≠ 0 := by linarith
  have hn0 : cnt (Fintype.card U) K s ≠ 0 := by linarith
  rw [FiniteDesign.Var_eq, lemma_A_10_mean K hK s hn hN]
  have hsq : (fun z => srsMean K s y z ^ 2) = fun z =>
      (cnt (Fintype.card U) K s ^ 2)⁻¹ * (linStat s y z * linStat s y z) := by
    funext z; simp only [srsMean]; ring
  rw [hsq, FiniteDesign.E_const_mul, E_linStat_mul K hK hN, (by simp [sgn] : sgn s s = 1),
    piSide_eq_cnt,
    kap_eq_cnt _ _ s]
  have hv := popVar_mul h0 y
  have hp : popVar y = (∑ i, y i ^ 2 - (∑ i, y i) ^ 2 / Fintype.card U) / Fintype.card U := by
    rw [← hv]; field_simp
  rw [hp, popMean]
  simp only [sq]
  field_simp
  ring

/-- **Lemma A.10, sample variance.** [`E[Ŝ] = (n − 1)/n · N/(N − 1) · s_y`](goal) under
[`crdOn K` with at least two units in arm `s`](hyp:hn,hN). -/
theorem lemma_A_10_sampleVar (y : U → ℝ) :
    (crdOn K hK).E (srsVar K s y) =
      (cnt (Fintype.card U) K s - 1) / cnt (Fintype.card U) K s *
        ((Fintype.card U : ℝ) / ((Fintype.card U : ℝ) - 1)) * popVar y := by
  have hN' : (2 : ℝ) ≤ Fintype.card U := by exact_mod_cast hN
  have h0 : (Fintype.card U : ℝ) ≠ 0 := by linarith
  have h1 : (Fintype.card U : ℝ) - 1 ≠ 0 := by linarith
  have hn0 : cnt (Fintype.card U) K s ≠ 0 := by linarith
  -- on the support, `Ŝ = (1/n) ∑ 1{z = s} y² − Ȳ̂²`
  have hsupp : ∀ z, (crdOn K hK).p z ≠ 0 → srsVar K s y z =
      linStat s (fun i => y i ^ 2) z / cnt (Fintype.card U) K s - srsMean K s y z ^ 2 := by
    intro z hz
    unfold srsVar
    rw [sum_mul_sub_sq _ _ (cnt (Fintype.card U) K s) _ (sum_bsel_of_supp K hK s z hz)
      (by simp only [srsMean]; field_simp; rfl)]
    simp only [linStat]
    field_simp
  have hE : (crdOn K hK).E (srsVar K s y) = (crdOn K hK).E (fun z =>
      linStat s (fun i => y i ^ 2) z / cnt (Fintype.card U) K s - srsMean K s y z ^ 2) := by
    simp only [FiniteDesign.E]
    refine sum_congr rfl fun z _ => ?_
    by_cases hp : (crdOn K hK).p z = 0
    · rw [hp, zero_mul, zero_mul]
    · rw [hsupp z hp]
  rw [hE, FiniteDesign.E_sub]
  simp only [div_eq_mul_inv]
  rw [FiniteDesign.E_mul_const, E_linStat]
  have hsq : (fun z => (srsMean K s y z) ^ 2) = fun z =>
      (cnt (Fintype.card U) K s ^ 2)⁻¹ * (linStat s y z * linStat s y z) := by
    funext z; simp only [srsMean]; ring
  rw [hsq, FiniteDesign.E_const_mul, E_linStat_mul K hK hN, (by simp [sgn] : sgn s s = 1),
    piSide_eq_cnt,
    kap_eq_cnt _ _ s]
  have hv := popVar_mul h0 y
  have hp : popVar y = (∑ i, y i ^ 2 - (∑ i, y i) ^ 2 / Fintype.card U) / Fintype.card U := by
    rw [← hv]; field_simp
  rw [hp]
  simp only [sq]
  field_simp
  ring

/-- **Lemma A.10, variance estimator.** [`(N − n)/((n − 1)N) · Ŝ` is unbiased for
`Var(Ȳ̂)`](goal) under [`crdOn K` with at least two units in arm `s`](hyp:hn,hN). -/
theorem lemma_A_10_unbiased (y : U → ℝ) :
    (crdOn K hK).E (fun z => ((Fintype.card U : ℝ) - cnt (Fintype.card U) K s) /
        ((cnt (Fintype.card U) K s - 1) * Fintype.card U) * srsVar K s y z) =
      (crdOn K hK).Var (srsMean K s y) := by
  have hN' : (2 : ℝ) ≤ Fintype.card U := by exact_mod_cast hN
  have h0 : (Fintype.card U : ℝ) ≠ 0 := by linarith
  have h1 : (Fintype.card U : ℝ) - 1 ≠ 0 := by linarith
  have hn0 : cnt (Fintype.card U) K s ≠ 0 := by linarith
  have hn1 : cnt (Fintype.card U) K s - 1 ≠ 0 := by linarith
  rw [FiniteDesign.E_const_mul, lemma_A_10_sampleVar K hK s hn hN, lemma_A_10_var K hK s hn hN]
  field_simp

end SRS

/-! ### Lemmas A.2 and A.11 to A.15 -/

variable {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]

/-- The [paper's `B^B_γ`](goal) (eq. (A.8)) in closed form,
`(1/I) ∑ᵢ (J − J_γ)/(J_γ (J − 1)) · (1/J) ∑ⱼ (y_ij − ȳᵢ)²`: the mean over buyers of the
variance of a partial row mean over a uniform subset of `J_γ` sellers, for [type
`γ`](hyp:γ). -/
noncomputable def bB (JT : ℕ) (x : B → S → ℝ) (γ : Ty) : ℝ :=
  ((Fintype.card S : ℝ) - nS S JT γ) / (nS S JT γ * ((Fintype.card S : ℝ) - 1)) *
    ((∑ i, ∑ j, (x i j - rowMean x i) ^ 2) / ((Fintype.card B : ℝ) * Fintype.card S))

/-- The [paper's `B^S_γ`](goal) (eq. (A.8)) in closed form, the seller analogue of `bB`, for
[type `γ`](hyp:γ). -/
noncomputable def bS (IT : ℕ) (x : B → S → ℝ) (γ : Ty) : ℝ :=
  ((Fintype.card B : ℝ) - nB B IT γ) / (nB B IT γ * ((Fintype.card B : ℝ) - 1)) *
    ((∑ i, ∑ j, (x i j - colMean x j) ^ 2) / ((Fintype.card B : ℝ) * Fintype.card S))

section Population

variable (hB : (Fintype.card B : ℝ) ≠ 0) (hS : (Fintype.card S : ℝ) ≠ 0)
include hB hS

/-- [`∑∑ (x − x̄ᵢ)² = Q₀ − Q_B/J`](goal) for [nonempty sides](hyp:hB,hS). -/
lemma sumsq_row (x : B → S → ℝ) :
    ∑ i, ∑ j, (x i j - rowMean x i) ^ 2 = P0 x x - PB x x / Fintype.card S := by
  have h : ∀ i, ∑ j, (x i j - rowMean x i) ^ 2 =
      ∑ j, x i j * x i j - (∑ j, x i j) * (∑ j, x i j) / Fintype.card S := by
    intro i
    have := sum_mul_sub_sq (fun _ => (1 : ℝ)) (x i) (Fintype.card S) (rowMean x i)
      (by simp) (by simp only [one_mul, rowMean]; field_simp)
    simp only [one_mul] at this
    rw [this, rowMean]; field_simp
  rw [sum_congr rfl fun i _ => h i, sum_sub_distrib, ← sum_div]
  rfl

/-- [`∑∑ (x − x̄ⱼ)² = Q₀ − Q_S/I`](goal) for [nonempty sides](hyp:hB,hS). -/
lemma sumsq_col (x : B → S → ℝ) :
    ∑ i, ∑ j, (x i j - colMean x j) ^ 2 = P0 x x - PS x x / Fintype.card B := by
  have h : ∀ j, ∑ i, (x i j - colMean x j) ^ 2 =
      ∑ i, x i j * x i j - (∑ i, x i j) * (∑ i, x i j) / Fintype.card B := by
    intro j
    have := sum_mul_sub_sq (fun _ => (1 : ℝ)) (fun i => x i j) (Fintype.card B) (colMean x j)
      (by simp) (by simp only [one_mul, colMean]; field_simp)
    simp only [one_mul] at this
    rw [this, colMean]; field_simp
  rw [sum_comm, sum_congr rfl fun j _ => h j, sum_sub_distrib, ← sum_div, sum_comm]
  rfl

/-- [`∑∑ (x − x̄)² = Q₀ − Q_T/(IJ)`](goal) for [nonempty sides](hyp:hB,hS). -/
lemma sumsq_mu (x : B → S → ℝ) :
    ∑ i, ∑ j, (x i j - mu x) ^ 2 = P0 x x - PT x x / ((Fintype.card B : ℝ) * Fintype.card S) := by
  have h : ∀ i j, (x i j - mu x) ^ 2 = x i j * x i j - 2 * mu x * x i j + mu x ^ 2 := by
    intro i j; ring
  simp only [h, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
  unfold P0 PT mu
  field_simp
  ring

/-- **Lemma A.14 (corrected).** [`∑∑(x − x̄)² = J ∑ᵢ (x̄ᵢ − x̄)² + I ∑ⱼ (x̄ⱼ − x̄)² + ∑∑ (x − x̄ᵢ −
x̄ⱼ + x̄)²`](goal), for [nonempty sides](hyp:hB,hS). The paper prints `J` on the column term. -/
theorem lemma_A_14 (x : B → S → ℝ) :
    ∑ i, ∑ j, (x i j - mu x) ^ 2 =
      Fintype.card S * ∑ i, dB x i ^ 2 + Fintype.card B * ∑ j, dS x j ^ 2 +
        ∑ i, ∑ j, dBS x i j ^ 2 := by
  have e1 : ∑ i, dB x i ^ 2 = Fintype.card B * crossB x x := by
    unfold crossB; field_simp
  have e2 : ∑ j, dS x j ^ 2 = Fintype.card S * crossS x x := by
    unfold crossS; field_simp
  have e3 : ∑ i, ∑ j, dBS x i j ^ 2 = Fintype.card B * Fintype.card S * crossBS x x := by
    unfold crossBS; field_simp
  rw [e1, e2, e3, crossB_eq hB hS, crossS_eq hB hS, crossBS_eq hB hS, sumsq_mu hB hS]
  field_simp
  ring

end Population

/-- [The right-hand side of Lemma A.14 as printed](goal):
`J ∑ᵢ (x̄ᵢ − x̄)² + J ∑ⱼ (x̄ⱼ − x̄)² + ∑∑ (x − x̄ᵢ − x̄ⱼ + x̄)²`, for [a table `x`](hyp:x). -/
noncomputable def lemmaA14PrintedRHS (x : B → S → ℝ) : ℝ :=
  Fintype.card S * ∑ i, dB x i ^ 2 + Fintype.card S * ∑ j, dS x j ^ 2 +
    ∑ i, ∑ j, dBS x i j ^ 2

/-- **Lemma A.14 as printed is false.** When [`I ≠ J` and `J ≥ 2`](hyp:hIJ,hS2), [the
single-column table violates the printed identity](goal). -/
theorem lemma_A_14_printed_false (hB : (Fintype.card B : ℝ) ≠ 0)
    (hIJ : (Fintype.card B : ℝ) ≠ Fintype.card S) (hS2 : (2 : ℝ) ≤ Fintype.card S) (j₀ : S) :
    lemmaA14PrintedRHS (colTable (B := B) j₀) ≠
      ∑ i : B, ∑ j, (colTable (B := B) j₀ i j - mu (colTable (B := B) j₀)) ^ 2 := by
  have hS : (Fintype.card S : ℝ) ≠ 0 := by linarith
  rw [lemma_A_14 hB hS]
  unfold lemmaA14PrintedRHS
  intro h
  have hd : ((Fintype.card S : ℝ) - Fintype.card B) * ∑ j, dS (colTable (B := B) j₀) j ^ 2 = 0 := by
    linarith
  have hpos : 0 < ∑ j, dS (colTable (B := B) j₀) j ^ 2 := by
    have e : ∑ j, dS (colTable (B := B) j₀) j ^ 2 =
        Fintype.card S * crossS (colTable (B := B) j₀) (colTable j₀) := by
      unfold crossS; field_simp
    rw [e, (colTable_sigmas hB hS2 j₀).2.2]
    apply mul_pos (by linarith)
    apply div_pos <;> nlinarith
  rcases mul_eq_zero.mp hd with h1 | h1
  · exact hIJ (by linarith)
  · linarith

section Expectations

variable {IT JT : ℕ} (hint : Interior B S IT JT) (y : Ty → B → S → ℝ) (γ : Ty)
include hint

/-- **Lemma A.2.** On [the support of the SMRD](hyp:hwb,hws), [`Ȳ̂γ = ȳ + (1/I_γ) ∑_{I_γ} δ^B +
(1/J_γ) ∑_{J_γ} δ^S + (1/(I_γ J_γ)) ∑∑ δ^{BS}`](goal). -/
theorem lemma_A_2 {wb : B → Bool} {ws : S → Bool} (hwb : (crdOn IT hint.hI).p wb ≠ 0)
    (hws : (crdOn JT hint.hJ).p ws ≠ 0) :
    ybarHat IT JT y γ (wb, ws) = mu (y γ) +
      (∑ i, aW γ (wb, ws) i * dB (y γ) i) / nB B IT γ +
      (∑ j, bW γ (wb, ws) j * dS (y γ) j) / nS S JT γ +
      (∑ i, ∑ j, aW γ (wb, ws) i * bW γ (wb, ws) j * dBS (y γ) i j) /
        (nB B IT γ * nS S JT γ) := by
  have h1 := (hint.nB_pos γ).ne'
  have h2 := (hint.nS_pos γ).ne'
  have ha := sum_aW hint γ hwb hws
  have hb := sum_bW hint γ hwb hws
  have hx : ∀ i j, y γ i j = mu (y γ) + dB (y γ) i + dS (y γ) j + dBS (y γ) i j := by
    intro i j; simp only [dB, dS, dBS]; ring
  unfold ybarHat
  rw [twoStat_eq_aW_bW hint]
  have e : ∀ i j, aW γ (wb, ws) i * bW γ (wb, ws) j * y γ i j =
      (aW γ (wb, ws) i * mu (y γ)) * bW γ (wb, ws) j +
        (aW γ (wb, ws) i * dB (y γ) i) * bW γ (wb, ws) j +
        aW γ (wb, ws) i * (bW γ (wb, ws) j * dS (y γ) j) +
        aW γ (wb, ws) i * bW γ (wb, ws) j * dBS (y γ) i j := by
    intro i j; rw [hx i j]; ring
  simp only [e, sum_add_distrib, ← mul_sum, ← sum_mul]
  rw [ha, hb]
  field_simp

/-- [`E[Ȳ̂γ²] = Var(Ȳ̂γ) + ȳ²`](goal) under [an SMRD](hyp:hint). -/
lemma E_ybarHat_sq_eq : (smrd IT JT hint.hI hint.hJ).E (fun w => ybarHat IT JT y γ w ^ 2) =
    (smrd IT JT hint.hI hint.hJ).Var (ybarHat IT JT y γ) + mu (y γ) ^ 2 := by
  rw [FiniteDesign.Var_eq, E_ybarHat hint]; ring

/-- [`E[T₁]/I_γ = Σ^B + B^B + ȳ²`](goal) under [an SMRD](hyp:hint). -/
lemma E_T1_div : (smrd IT JT hint.hI hint.hJ).E (T1 JT y γ) / nB B IT γ =
    sigB (y γ) + bB JT (y γ) γ + mu (y γ) ^ 2 := by
  have hB2 := hint.card_B_ge
  have hS2 := hint.card_S_ge
  have hB0 : (Fintype.card B : ℝ) ≠ 0 := by linarith
  have hS0 : (Fintype.card S : ℝ) ≠ 0 := by linarith
  rw [E_T1 hint y γ, sigB, crossB_eq hB0 hS0, bB, sumsq_row hB0 hS0]
  have hmu : mu (y γ) ^ 2 = PT (y γ) (y γ) / ((Fintype.card B : ℝ) * Fintype.card S) ^ 2 := by
    unfold mu PT; ring
  rw [hmu, piSide_eq_cnt, piSide_eq_cnt, kap_eq_cnt (Fintype.card S) JT γ.s]
  have hnB : cnt (Fintype.card B) IT γ.b = nB B IT γ := rfl
  have hnS : cnt (Fintype.card S) JT γ.s = nS S JT γ := rfl
  rw [hnB, hnS]
  have hn := (hint.nB_pos γ).ne'
  have hm := (hint.nS_pos γ).ne'
  have hS1 : (Fintype.card S : ℝ) - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- [`E[T₂]/J_γ = Σ^S + B^S + ȳ²`](goal) under [an SMRD](hyp:hint). -/
lemma E_T2_div : (smrd IT JT hint.hI hint.hJ).E (T2 IT y γ) / nS S JT γ =
    sigS (y γ) + bS IT (y γ) γ + mu (y γ) ^ 2 := by
  have hB2 := hint.card_B_ge
  have hS2 := hint.card_S_ge
  have hB0 : (Fintype.card B : ℝ) ≠ 0 := by linarith
  have hS0 : (Fintype.card S : ℝ) ≠ 0 := by linarith
  rw [E_T2 hint y γ, sigS, crossS_eq hB0 hS0, bS, sumsq_col hB0 hS0]
  have hmu : mu (y γ) ^ 2 = PT (y γ) (y γ) / ((Fintype.card B : ℝ) * Fintype.card S) ^ 2 := by
    unfold mu PT; ring
  rw [hmu, piSide_eq_cnt, piSide_eq_cnt, kap_eq_cnt (Fintype.card B) IT γ.b]
  have hnB : cnt (Fintype.card B) IT γ.b = nB B IT γ := rfl
  have hnS : cnt (Fintype.card S) JT γ.s = nS S JT γ := rfl
  rw [hnB, hnS]
  have hn := (hint.nB_pos γ).ne'
  have hm := (hint.nS_pos γ).ne'
  have hB1 : (Fintype.card B : ℝ) - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- [`E[T₄]/(I_γ J_γ) = Q₀/(IJ)`](goal) under [an SMRD](hyp:hint). -/
lemma E_T4_div : (smrd IT JT hint.hI hint.hJ).E (T4 y γ) / (nB B IT γ * nS S JT γ) =
    P0 (y γ) (y γ) / ((Fintype.card B : ℝ) * Fintype.card S) := by
  have hB2 := hint.card_B_ge
  have hS2 := hint.card_S_ge
  have hn := (hint.nB_pos γ).ne'
  have hm := (hint.nS_pos γ).ne'
  rw [E_T4 hint y γ, piSide_eq_cnt, piSide_eq_cnt]
  have hnB : cnt (Fintype.card B) IT γ.b = nB B IT γ := rfl
  have hnS : cnt (Fintype.card S) JT γ.s = nS S JT γ := rfl
  rw [hnB, hnS]
  have hB0 : (Fintype.card B : ℝ) ≠ 0 := by linarith
  have hS0 : (Fintype.card S : ℝ) ≠ 0 := by linarith
  field_simp

/-- **Lemma A.11.** [`E[∑_{i ∈ I_γ} (r̂ᵢ − ȳ)²] = I_γ (Σ^B + B^B)`](goal) under [an
SMRD](hyp:hint). -/
theorem lemma_A_11 :
    (smrd IT JT hint.hI hint.hJ).E
        (fun w => ∑ i, aW γ w i * (rowHat JT y γ w i - mu (y γ)) ^ 2) =
      nB B IT γ * (sigB (y γ) + bB JT (y γ) γ) := by
  have hn := (hint.nB_pos γ).ne'
  rw [E_smrd_congr_supp IT JT hint.hI hint.hJ
    (G := fun w => T1 JT y γ w - 2 * mu (y γ) * (nB B IT γ * ybarHat IT JT y γ w) +
      mu (y γ) ^ 2 * nB B IT γ)
    (fun wb ws hwb hws => by
      have h : ∀ i, aW γ (wb, ws) i * (rowHat JT y γ (wb, ws) i - mu (y γ)) ^ 2 =
          aW γ (wb, ws) i * rowHat JT y γ (wb, ws) i ^ 2 -
            2 * mu (y γ) * (aW γ (wb, ws) i * rowHat JT y γ (wb, ws) i) +
            mu (y γ) ^ 2 * aW γ (wb, ws) i := by intro i; ring
      rw [sum_congr rfl fun i _ => h i, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
        sum_aW_rowHat hint y γ, sum_aW hint γ hwb hws]
      rfl)]
  rw [FiniteDesign.E_add, FiniteDesign.E_sub, FiniteDesign.E_const, FiniteDesign.E_const_mul,
    FiniteDesign.E_const_mul, E_ybarHat hint]
  have := E_T1_div hint y γ
  field_simp at this ⊢
  linarith

/-- **Lemma A.12.** [`E[Σ̂^B] = Σ^B − Var(Ȳ̂γ) + B^B`](goal) under [an SMRD](hyp:hint). -/
theorem lemma_A_12 :
    (smrd IT JT hint.hI hint.hJ).E (sigBHat IT JT y γ) =
      sigB (y γ) - (smrd IT JT hint.hI hint.hJ).Var (ybarHat IT JT y γ) + bB JT (y γ) γ := by
  rw [E_smrd_congr_supp IT JT hint.hI hint.hJ
    (G := fun w => T1 JT y γ w / nB B IT γ - ybarHat IT JT y γ w ^ 2)
    (fun wb ws hwb hws => sigBHat_eq hint y γ hwb hws)]
  simp only [div_eq_mul_inv]
  rw [FiniteDesign.E_sub, FiniteDesign.E_mul_const, ← div_eq_mul_inv, E_T1_div hint y γ,
    E_ybarHat_sq_eq hint y γ]
  ring

/-- **Lemma A.13.** [`E[Σ̂^S] = Σ^S − Var(Ȳ̂γ) + B^S`](goal) under [an SMRD](hyp:hint). -/
theorem lemma_A_13 :
    (smrd IT JT hint.hI hint.hJ).E (sigSHat IT JT y γ) =
      sigS (y γ) - (smrd IT JT hint.hI hint.hJ).Var (ybarHat IT JT y γ) + bS IT (y γ) γ := by
  rw [E_smrd_congr_supp IT JT hint.hI hint.hJ
    (G := fun w => T2 IT y γ w / nS S JT γ - ybarHat IT JT y γ w ^ 2)
    (fun wb ws hwb hws => sigSHat_eq hint y γ hwb hws)]
  simp only [div_eq_mul_inv]
  rw [FiniteDesign.E_sub, FiniteDesign.E_mul_const, ← div_eq_mul_inv, E_T2_div hint y γ,
    E_ybarHat_sq_eq hint y γ]
  ring

/-- **Lemma A.15.** [`E[Σ̂^{BS}] = Σ^{BS} + Var(Ȳ̂γ) − B^B − B^S`](goal) under [an
SMRD](hyp:hint). -/
theorem lemma_A_15 :
    (smrd IT JT hint.hI hint.hJ).E (sigBSHat IT JT y γ) =
      sigBS (y γ) + (smrd IT JT hint.hI hint.hJ).Var (ybarHat IT JT y γ) -
        bB JT (y γ) γ - bS IT (y γ) γ := by
  have hB2 := hint.card_B_ge
  have hS2 := hint.card_S_ge
  have hB0 : (Fintype.card B : ℝ) ≠ 0 := by linarith
  have hS0 : (Fintype.card S : ℝ) ≠ 0 := by linarith
  rw [E_smrd_congr_supp IT JT hint.hI hint.hJ
    (G := fun w => T4 y γ w / (nB B IT γ * nS S JT γ) - T1 JT y γ w / nB B IT γ -
      (T2 IT y γ w / nS S JT γ - ybarHat IT JT y γ w ^ 2))
    (fun wb ws hwb hws => by
      rw [sigBSHat_eq hint y γ hwb hws, resBHat_eq hint y γ hwb hws, sigSHat_eq hint y γ hwb hws])]
  simp only [div_eq_mul_inv]
  rw [FiniteDesign.E_sub, FiniteDesign.E_sub, FiniteDesign.E_sub, FiniteDesign.E_mul_const,
    FiniteDesign.E_mul_const, FiniteDesign.E_mul_const, ← div_eq_mul_inv, ← div_eq_mul_inv,
    ← div_eq_mul_inv, E_T1_div hint y γ, E_T2_div hint y γ, E_T4_div hint y γ,
    E_ybarHat_sq_eq hint y γ]
  -- `Σ^{BS} = Q₀/(IJ) − ȳ² − Σ^B − Σ^S` (Lemma A.14 divided by `IJ`)
  have hsq := lemma_A_14 hB0 hS0 (y γ)
  rw [sumsq_mu hB0 hS0] at hsq
  have e1 : ∑ i, dB (y γ) i ^ 2 = Fintype.card B * sigB (y γ) := by
    unfold sigB crossB; field_simp
  have e2 : ∑ j, dS (y γ) j ^ 2 = Fintype.card S * sigS (y γ) := by
    unfold sigS crossS; field_simp
  have e3 : ∑ i, ∑ j, dBS (y γ) i j ^ 2 = Fintype.card B * Fintype.card S * sigBS (y γ) := by
    unfold sigBS crossBS; field_simp
  have hmu : mu (y γ) ^ 2 = PT (y γ) (y γ) / ((Fintype.card B : ℝ) * Fintype.card S) ^ 2 := by
    unfold mu PT; ring
  rw [e1, e2, e3] at hsq
  have key : sigBS (y γ) = P0 (y γ) (y γ) / ((Fintype.card B : ℝ) * Fintype.card S) -
      mu (y γ) ^ 2 - sigB (y γ) - sigS (y γ) := by
    rw [hmu]
    field_simp
    field_simp at hsq
    linarith
  rw [key]
  ring

end Expectations

end ExperimentLib.MasoeroEtAl
