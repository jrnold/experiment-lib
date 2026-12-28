/-
M37: Pollmann, "Causal Inference for Spatial Treatments" (arXiv:2011.00373 v3), the asymptotic
parts of Theorem 1. See `docs/notes/pollmann-proof-check.md`.

* **Theorem 1(i), finite form.** `tauHat_sub_tauTilde`: with `T, W_t, C, W_c` the four sums of
  `τ̂` and `W̄ = ∑_s π_s ∑ᵢ wᵢ(s)`,
  `τ̂ − τ̃ = (T/W_t − μ_t)(1 − W_t/W̄) − (C/W_c − μ_c)(1 − W_c/W̄)` exactly (the paper's
  mean-value expansion is not needed). With nonnegative weights and `|Yᵢ| ≤ B`,
  `abs_tauHat_sub_tauTilde_le` gives `|τ̂ − τ̃| ≤ 2B(|W_t/W̄ − 1| + |W_c/W̄ − 1|)`.
* **Theorem 1(i)** `tendstoInProb_tauHat_sub_tauTilde`: along a sequence of populations with
  independent assignment, `π_s ∈ (0, 1 − c]`, nonnegative weights with `∑ᵢ wᵢ(s) ≤ M`, `|Yᵢ| ≤ B`,
  `n̄ ≥ n_min > 0` and `|𝕊| → ∞`, `τ̂ − τ̃ → 0` in probability. The proof is Chebyshev on
  `W_t/W̄` and `W_c/W̄`, whose variances are at most `M²/(|𝕊| n_min²)` and
  `M²/(c²|𝕊| n_min²)` (`var_treatedWeight_le`, `var_controlWeight_le`). The paper's proof
  gives the stronger `O_p(1/|𝕊|)`, which normality of `τ̂` needs; the statement says only
  `o_p(1)`, and that is what is proved here.
* **Theorem 1(v) under Assumption 3(a)** `tauTilde_clt`: `τ̃ − τ_marg = (1/|𝕊|) ∑ᵢ Zᵢ`
  (`tauTilde_eq_sum`), each `Zᵢ` reads only the locations with `wᵢ(s) ≠ 0` or within `d₀`
  (`zTerm_local`), so individuals whose read sets are disjoint are independent
  (`spatialDepGraph`). With bounded outcomes and weights, a dependency degree `mₙ` with
  `mₙ⁴/|𝕊| → 0`, `|𝕀| ≤ ρ|𝕊|` and `√|𝕊| σ ≥ σ_min > 0`, the growing-degree dependency-graph CLT
  (`Statistics/DesignBased/GrowingDegreeCLT.lean`) gives `(τ̃ − τ_marg)/σ ⇒ N(0, 1)`. The paper
  proves (v) under the weaker Assumption 3(b) through Jenish and Prucha's mixing CLT; that version
  is not formalized.
* **Theorem 4** `tendstoInProb_typeMean_sq_err`: with probabilities constant within types
  (Assumption 5), `E ∑_s (π̂_s − π_s)² = ∑_s π_s(1 − π_s)/n_{Z_s} ≤ |ℤ|/4` (`E_sum_sq_typeMean_le`),
  so by Markov `|𝕊|^{-1} ∑_s (π̂_s − π_s)² = o_p(|𝕊|^{-1/2})` when `|ℤ| = o(√|𝕊|)`.
  `typeMean_rate_and_zero` is the theorem as printed, with the sum over the candidate set and
  `π̂_s = 0` outside it (`Pr_typeMean_eq_zero`).
-/
module

public import ExperimentLib.Statistics.DesignBased.GrowingDegreeCLT
public import ExperimentLib.Papers.Pollmann.PollmannVariance
public import Causalean.Experimentation.DesignBased.InProb
public import Causalean.Stat.FiniteDesign.Chebyshev
public import Causalean.Experimentation.DesignBased.EdgeVarianceBound
public import ExperimentLib.Core.Probability.GrowingDegreeCLT
public import Causalean.Stat.FiniteDesign.MeasureBridge
public import Causalean.Stat.FiniteDesign.ProductMeasure
public import PaperLib.Probability.Distributions.StdNormal.Basic

@[expose] public section

open scoped BigOperators
open Finset Filter Topology
open Causalean.Experimentation.DesignBased

namespace ExperimentLib
namespace Pollmann

open Spatial

variable {C I : Type*} [Fintype C] [DecidableEq C] [Fintype I]

/-! ### Theorem 1(i): the exact difference `τ̂ − τ̃` -/

section Finite

variable (D : FiniteDesign (C → Bool)) (w : I → C → ℝ) (Y : I → (C → Bool) → ℝ)

/-- **Theorem 1(i), exact form.** For [any design](hyp:D) with [`W̄ = ∑_s π_s ∑ᵢ wᵢ(s) ≠
0`](hyp:hW), if [an empty treated weight forces an empty treated total](hyp:hT) and [likewise for
the controls](hyp:hC) (both hold for nonnegative weights), then [`τ̂ − τ̃ = (T/W_t − μ_t)(1 −
W_t/W̄) − (C/W_c − μ_c)(1 − W_c/W̄)`](goal). -/
theorem tauHat_sub_tauTilde (hW : attDen D w ≠ 0) (z : C → Bool)
    (hT : treatedWeight w z = 0 → treatedSum w Y z = 0)
    (hC : controlWeight D w z = 0 → controlSum D w Y z = 0) :
    tauHat D w Y z - tauTilde D w Y z
      = (treatedSum w Y z / treatedWeight w z - muT D w Y)
          * (1 - treatedWeight w z / attDen D w)
        - (controlSum D w Y z / controlWeight D w z - muC D w Y)
          * (1 - controlWeight D w z / attDen D w) := by
  have hcard : (Fintype.card C : ℝ) ≠ 0 := by
    intro h
    apply hW
    have hC0 : Fintype.card C = 0 := by exact_mod_cast h
    have : IsEmpty C := Fintype.card_eq_zero_iff.mp hC0
    simp [attDen]
  have hq : (1 / (Fintype.card C : ℝ)) * (nBar D w)⁻¹ = 1 / attDen D w := by
    unfold nBar; field_simp
  rw [tauTilde_eq, tauMarg_eq_muT_sub_muC, hq]
  set T := treatedSum w Y z
  set Wt := treatedWeight w z
  set Cs := controlSum D w Y z
  set Wc := controlWeight D w z
  set Wb := attDen D w
  have hTW : T / Wt * Wt = T := by
    by_cases h : Wt = 0
    · rw [h, hT h]; simp
    · exact div_mul_cancel₀ T h
  have hCW : Cs / Wc * Wc = Cs := by
    by_cases h : Wc = 0
    · rw [h, hC h]; simp
    · exact div_mul_cancel₀ Cs h
  unfold tauHat
  have e1 : (T / Wt - muT D w Y) * (1 - Wt / Wb) = T / Wt - muT D w Y - (T / Wt * Wt) / Wb
      + muT D w Y * Wt / Wb := by ring
  have e2 : (Cs / Wc - muC D w Y) * (1 - Wc / Wb) = Cs / Wc - muC D w Y - (Cs / Wc * Wc) / Wb
      + muC D w Y * Wc / Wb := by ring
  rw [e1, e2, hTW, hCW]
  ring

/-- A ratio `X/W` with [`W ≥ 0`](hyp:hW) and [`|X| ≤ B W`](hyp:h) has [`|X/W| ≤ B`](goal) for
[`B ≥ 0`](hyp:hB) (with `0/0 = 0`). -/
lemma abs_div_le_of_abs_le_mul {X W B : ℝ} (hW : 0 ≤ W) (hB : 0 ≤ B) (h : |X| ≤ B * W) :
    |X / W| ≤ B := by
  rcases hW.lt_or_eq with hW | hW
  · rw [abs_div, abs_of_pos hW, div_le_iff₀ hW]; exact h
  · rw [← hW, div_zero, abs_zero]; exact hB

variable {w Y}
variable (hw : ∀ i s, 0 ≤ w i s) {B : ℝ} (hY : ∀ i z, |Y i z| ≤ B)
include hw hY

omit [DecidableEq C] in
/-- A weighted sum of outcomes over a weighted set of locations is at most `B` times the
weight. -/
@[nolint unusedArguments]
lemma abs_wsum_le (c : C → (C → Bool) → ℝ) (hc : ∀ s z, 0 ≤ c s z) (f : I → (C → Bool) → ℝ)
    (hf : ∀ i z, |f i z| ≤ B) (z : C → Bool) :
    |∑ s, c s z * ∑ i, w i s * f i z| ≤ B * ∑ s, c s z * ∑ i, w i s := by
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  rw [abs_mul, abs_of_nonneg (hc s z)]
  have : |∑ i, w i s * f i z| ≤ B * ∑ i, w i s := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_of_nonneg (hw i s), mul_comm]
    exact mul_le_mul_of_nonneg_right (hf i z) (hw i s)
  calc c s z * |∑ i, w i s * f i z| ≤ c s z * (B * ∑ i, w i s) :=
        mul_le_mul_of_nonneg_left this (hc s z)
    _ = B * (c s z * ∑ i, w i s) := by ring

omit [DecidableEq C] in
@[nolint unusedArguments]
lemma treatedSum_eq (z : C → Bool) (f : I → (C → Bool) → ℝ) :
    (∑ s, if z s = true then ∑ i, w i s * f i z else 0)
      = ∑ s, (if z s = true then 1 else 0) * ∑ i, w i s * f i z := by
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs <;> simp

omit hw hY in
lemma controlSum_eq (z : C → Bool) (f : I → (C → Bool) → ℝ) :
    (∑ s, if z s = true then 0 else candOdds D s * ∑ i, w i s * f i z)
      = ∑ s, (if z s = true then 0 else candOdds D s) * ∑ i, w i s * f i z := by
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs <;> simp

omit hY [DecidableEq C] in
lemma treatedWeight_nonneg (z : C → Bool) : 0 ≤ treatedWeight w z :=
  Finset.sum_nonneg fun s _ => by
    split_ifs
    · exact Finset.sum_nonneg fun i _ => hw i s
    · exact le_rfl

omit hY in
lemma controlWeight_nonneg (z : C → Bool) : 0 ≤ controlWeight D w z :=
  Finset.sum_nonneg fun s _ => by
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (candOdds_nonneg D s) (Finset.sum_nonneg fun i _ => hw i s)

omit [DecidableEq C] in
lemma abs_treatedSum_le (z : C → Bool) :
    |treatedSum w Y z| ≤ B * treatedWeight w z := by
  have h := abs_wsum_le hw hY (fun s z => if z s = true then 1 else 0)
    (fun s z => by split_ifs <;> norm_num) Y hY z
  unfold treatedSum treatedWeight
  rw [treatedSum_eq hw hY z Y]
  convert h using 2
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs <;> simp

lemma abs_removedSum_le (z : C → Bool) :
    |removedSum w Y z| ≤ B * treatedWeight w z := by
  unfold removedSum treatedWeight
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  split_ifs with hz
  · rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_of_nonneg (hw i s), mul_comm]
    exact mul_le_mul_of_nonneg_right (hY i _) (hw i s)
  · simp

lemma abs_controlSum_le (z : C → Bool) :
    |controlSum D w Y z| ≤ B * controlWeight D w z := by
  have h := abs_wsum_le hw hY (fun s z => if z s = true then 0 else candOdds D s)
    (fun s z => by split_ifs; exacts [le_rfl, candOdds_nonneg D s]) Y hY z
  unfold controlSum controlWeight
  rw [controlSum_eq D z Y]
  convert h using 2
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs <;> simp

omit hY [Fintype I] in
/-- If [`|X| ≤ B W` pointwise](hyp:h), then [`|E X| ≤ B E W`](goal). -/
@[nolint unusedArguments]
lemma abs_E_le_mul_E {X W : (C → Bool) → ℝ} (h : ∀ z, |X z| ≤ B * W z) :
    |D.E X| ≤ B * D.E W := by
  rw [← FiniteDesign.E_const_mul]
  refine abs_le.mpr ⟨?_, D.E_mono fun z => (abs_le.mp (h z)).2⟩
  rw [← FiniteDesign.E_neg]
  exact D.E_mono fun z => by linarith [(abs_le.mp (h z)).1]

lemma abs_muT_le (hB : 0 ≤ B) : |muT D w Y| ≤ B :=
  abs_div_le_of_abs_le_mul (D.E_nonneg fun z => treatedWeight_nonneg hw z) hB
    (abs_E_le_mul_E D hw (abs_treatedSum_le hw hY))

lemma abs_muC_le (hB : 0 ≤ B) : |muC D w Y| ≤ B :=
  abs_div_le_of_abs_le_mul (D.E_nonneg fun z => treatedWeight_nonneg hw z) hB
    (abs_E_le_mul_E D hw (abs_removedSum_le hw hY))

/-- **Theorem 1(i), bound.** With [nonnegative weights](hyp:hw), [`|Yᵢ| ≤ B`](hyp:hY) and
[`W̄ ≠ 0`](hyp:hW), under [any design](hyp:D), [`|τ̂ − τ̃| ≤ 2B(|1 − W_t/W̄| + |1 −
W_c/W̄|)`](goal). -/
theorem abs_tauHat_sub_tauTilde_le (hB : 0 ≤ B) (hW : attDen D w ≠ 0) (z : C → Bool) :
    |tauHat D w Y z - tauTilde D w Y z|
      ≤ 2 * B * (|1 - treatedWeight w z / attDen D w| + |1 - controlWeight D w z
      / attDen D w|) := by
  have hT : treatedWeight w z = 0 → treatedSum w Y z = 0 := fun h0 => by
    have := abs_treatedSum_le hw hY z
    rw [h0, mul_zero] at this
    exact abs_nonpos_iff.mp this
  have hC : controlWeight D w z = 0 → controlSum D w Y z = 0 := fun h0 => by
    have := abs_controlSum_le D hw hY z
    rw [h0, mul_zero] at this
    exact abs_nonpos_iff.mp this
  rw [tauHat_sub_tauTilde D w Y hW z hT hC]
  have ha : |treatedSum w Y z / treatedWeight w z - muT D w Y| ≤ 2 * B :=
    (abs_sub _ _).trans (by
      linarith [abs_div_le_of_abs_le_mul (treatedWeight_nonneg hw z) hB
        (abs_treatedSum_le hw hY z), abs_muT_le D hw hY hB])
  have hb : |controlSum D w Y z / controlWeight D w z - muC D w Y| ≤ 2 * B :=
    (abs_sub _ _).trans (by
      linarith [abs_div_le_of_abs_le_mul (controlWeight_nonneg D hw z) hB
        (abs_controlSum_le D hw hY z), abs_muC_le D hw hY hB])
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right ha (abs_nonneg _))
    (mul_le_mul_of_nonneg_right hb (abs_nonneg _))

end Finite

/-! ### Variances of the two weights under independent assignment -/

section Weights

variable (π : C → ℝ) (hp0 : ∀ s, 0 ≤ π s) (hp1 : ∀ s, π s < 1)

/-- Under independent assignment, [`Var(∑_s a_s 1(s ∈ S)) = ∑_s a_s² π_s(1 − π_s)`](goal), for
[coefficients](hyp:a). -/
lemma var_lin_treatInd (a : C → ℝ) :
    (bern π hp0 hp1).Var (fun z => ∑ s, a s * treatInd s z)
      = ∑ s, a s ^ 2 * (π s * (1 - π s)) := by
  rw [FiniteDesign.Var_linear_comb]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single s]
  · rw [FiniteDesign.Cov_self, bernoulliDesign_Var_treatInd]; ring
  · intro t _ hts
    rw [bernoulliDesign_Cov_treatInd _ _ _ (Ne.symm hts), mul_zero]
  · intro h; exact absurd (Finset.mem_univ s) h

omit [DecidableEq C] in
lemma treatedWeight_eq_lin (w : I → C → ℝ) (z : C → Bool) :
    treatedWeight w z = ∑ s, (∑ i, w i s) * treatInd s z := by
  unfold treatedWeight treatInd
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs <;> simp_all

lemma controlWeight_eq_lin (D : FiniteDesign (C → Bool)) (w : I → C → ℝ) (z : C → Bool) :
    controlWeight D w z = (∑ s, candOdds D s * ∑ i, w i s)
      + ∑ s, (-(candOdds D s * ∑ i, w i s)) * treatInd s z := by
  unfold controlWeight treatInd
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs <;> simp_all

omit [DecidableEq C] [Fintype C] in
lemma pq_le_one (s : C) (h0 : 0 ≤ π s) (h1 : π s < 1) : π s * (1 - π s) ≤ 1 := by
  nlinarith

variable {w : I → C → ℝ} (hw : ∀ i s, 0 ≤ w i s) {M : ℝ} (hM : ∀ s, ∑ i, w i s ≤ M)
include hw hM

omit [DecidableEq C] [Fintype C] in
lemma sq_wsum_le (s : C) : (∑ i, w i s) ^ 2 ≤ M ^ 2 := by
  have h0 : 0 ≤ ∑ i, w i s := Finset.sum_nonneg fun i _ => hw i s
  exact pow_le_pow_left₀ h0 (hM s) 2

/-- Under independent assignment, with [nonnegative weights](hyp:hw) and [`∑ᵢ wᵢ(s) ≤
M`](hyp:hM), [`Var W_t ≤ |𝕊| M²`](goal). -/
theorem var_treatedWeight_le :
    (bern π hp0 hp1).Var (treatedWeight w) ≤ Fintype.card C * M ^ 2 := by
  rw [(bern π hp0 hp1).Var_congr (treatedWeight_eq_lin w), var_lin_treatInd]
  calc ∑ s, (∑ i, w i s) ^ 2 * (π s * (1 - π s)) ≤ ∑ _s : C, M ^ 2 * 1 :=
        Finset.sum_le_sum fun s _ => mul_le_mul (sq_wsum_le hw hM s) (pq_le_one π s (hp0 s) (hp1 s))
          (by nlinarith [hp0 s, hp1 s]) (sq_nonneg _)
    _ = Fintype.card C * M ^ 2 := by simp

/-- Under independent assignment with [`π_s ≤ 1 − c`](hyp:hpc), [nonnegative weights](hyp:hw) and
[`∑ᵢ wᵢ(s) ≤ M`](hyp:hM), [`Var W_c ≤ |𝕊| M²/c²`](goal). -/
theorem var_controlWeight_le {c : ℝ} (hc : 0 < c) (hpc : ∀ s, π s ≤ 1 - c) :
    (bern π hp0 hp1).Var (controlWeight (bern π hp0 hp1) w) ≤ Fintype.card C * (M ^ 2 / c ^ 2) := by
  rw [(bern π hp0 hp1).Var_congr (controlWeight_eq_lin _ w), var_const_add, var_lin_treatInd]
  calc ∑ s, (-(candOdds (bern π hp0 hp1) s * ∑ i, w i s)) ^ 2 * (π s * (1 - π s))
      ≤ ∑ _s : C, M ^ 2 / c ^ 2 := Finset.sum_le_sum fun s _ => by
        rw [neg_sq, mul_pow, candOdds, candProb_bernoulli]
        have h1 : 0 < 1 - π s := by linarith [hp1 s]
        have hc1 : c ≤ 1 - π s := by linarith [hpc s]
        have hq : (π s / (1 - π s)) ^ 2 * (π s * (1 - π s)) ≤ 1 / c ^ 2 := by
          rw [div_pow, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have hp1' : π s ≤ 1 := (hp1 s).le
          have : π s ^ 2 * (π s * (1 - π s)) * c ^ 2 ≤ (1 - π s) ^ 2 := by
            have e1 : π s ^ 2 * (π s * (1 - π s)) ≤ 1 - π s := by
              have : π s ^ 3 ≤ 1 := pow_le_one₀ (hp0 s) hp1'
              nlinarith [hp0 s]
            have e2 : c ^ 2 ≤ (1 - π s) := by
              have hc1' : c ≤ 1 := by linarith [hp0 s]
              nlinarith
            calc π s ^ 2 * (π s * (1 - π s)) * c ^ 2 ≤ (1 - π s) * c ^ 2 :=
                  mul_le_mul_of_nonneg_right e1 (sq_nonneg _)
              _ ≤ (1 - π s) * (1 - π s) := mul_le_mul_of_nonneg_left e2 h1.le
              _ = (1 - π s) ^ 2 := by ring
          linarith
        calc (π s / (1 - π s)) ^ 2 * (∑ i, w i s) ^ 2 * (π s * (1 - π s))
            = (∑ i, w i s) ^ 2 * ((π s / (1 - π s)) ^ 2 * (π s * (1 - π s))) := by ring
          _ ≤ M ^ 2 * (1 / c ^ 2) := mul_le_mul (sq_wsum_le hw hM s) hq
              (mul_nonneg (sq_nonneg _) (mul_nonneg (hp0 s) h1.le)) (sq_nonneg _)
          _ = M ^ 2 / c ^ 2 := by ring
    _ = Fintype.card C * (M ^ 2 / c ^ 2) := by simp

end Weights

/-! ### Theorem 1(i): `τ̂ − τ̃ → 0` in probability -/

section Thm1i

variable {C I : ℕ → Type*} [∀ n, Fintype (C n)] [∀ n, DecidableEq (C n)] [∀ n, Fintype (I n)]

/-- The [independent-assignment design of population `n`](goal), with [probabilities](hyp:π) in
[`(0, 1 − c]`](hyp:hp0,hp1) for [some `c > 0`](hyp:hc). -/
noncomputable abbrev bernSeq (π : ∀ n, C n → ℝ) {c : ℝ} (hc : 0 < c) (hp0 : ∀ n s, 0 < π n s)
    (hp1 : ∀ n s, π n s ≤ 1 - c) (n : ℕ) : FiniteDesign (C n → Bool) :=
  bern (π n) (fun s => (hp0 n s).le) (fun s => (hp1 n s).trans_lt (by linarith))

/-- **Theorem 1(i).** Along a sequence of populations with independent assignment (Assumption
1, [`π_s ∈ (0, 1 − c]`](hyp:hp0,hp1)), [nonnegative weights](hyp:hw) with [`∑ᵢ wᵢ(s) ≤
M`](hyp:hM), [outcomes bounded by `B`](hyp:hY), [`n̄(d) ≥ n_min > 0`](hyp:hnmin,hn) and [`|𝕊| →
∞`](hyp:hC), [`τ̂(d) − τ̃(d) → 0` in probability](goal). Assumption 3 is not needed. -/
theorem tendstoInProb_tauHat_sub_tauTilde (π : ∀ n, C n → ℝ) {c : ℝ} (hc : 0 < c)
    (hp0 : ∀ n s, 0 < π n s)
    (hp1 : ∀ n s, π n s ≤ 1 - c) (w : ∀ n, I n → C n → ℝ) (hw : ∀ n i s, 0 ≤ w n i s) (M : ℝ)
    (hM : ∀ n s, ∑ i, w n i s ≤ M) (Y : ∀ n, I n → (C n → Bool) → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hY : ∀ n i z, |Y n i z| ≤ B) (nmin : ℝ) (hnmin : 0 < nmin)
    (hn : ∀ n, nmin ≤ nBar (bernSeq π hc hp0 hp1 n) (w n))
    (hC : Tendsto (fun n => (Fintype.card (C n) : ℝ)) atTop atTop) :
    FiniteDesign.TendstoInProb (bernSeq π hc hp0 hp1)
      (fun n z => tauHat (bernSeq π hc hp0 hp1 n) (w n) (Y n) z
        - tauTilde (bernSeq π hc hp0 hp1 n) (w n) (Y n) z) (fun _ => 0) := by
  intro ε hε
  set D := bernSeq π hc hp0 hp1
  set δ := ε / (4 * (B + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  set K := (M ^ 2 / nmin ^ 2 + M ^ 2 / c ^ 2 / nmin ^ 2) / δ ^ 2
  have hlim : Tendsto (fun n => K * (Fintype.card (C n) : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hC).const_mul K
  refine squeeze_zero (fun n => (D n).Pr_nonneg _) (fun n => ?_) hlim
  -- the population quantities
  have hlt : ∀ s, π n s < 1 := fun s => (hp1 n s).trans_lt (by linarith)
  set Wb := attDen (D n) (w n)
  set N := (Fintype.card (C n) : ℝ)
  have hN : 0 < N := by
    rcases (Nat.cast_nonneg (Fintype.card (C n)) : (0 : ℝ) ≤ _).lt_or_eq with h | h
    · exact h
    · have := hn n
      unfold nBar at this
      rw [← h, div_zero] at this
      linarith
  have hWb : nmin * N ≤ Wb := by
    have := hn n
    unfold nBar at this
    rwa [le_div_iff₀ hN] at this
  have hWb0 : 0 < Wb := lt_of_lt_of_le (by positivity) hWb
  have hp0' : ∀ s, 0 ≤ π n s := fun s => (hp0 n s).le
  have hEt : (D n).E (fun z => treatedWeight (w n) z / Wb) = 1 := by
    simp only [div_eq_mul_inv]
    rw [FiniteDesign.E_mul_const, E_treatedWeight, mul_inv_cancel₀ hWb0.ne']
  have hEc : (D n).E (fun z => controlWeight (D n) (w n) z / Wb) = 1 := by
    simp only [div_eq_mul_inv]
    rw [FiniteDesign.E_mul_const, E_controlWeight (w n) (π n) hp0' hlt, mul_inv_cancel₀ hWb0.ne']
  have hscale : ∀ V : ℝ, 0 ≤ V → Wb⁻¹ ^ 2 * V ≤ (nmin * N)⁻¹ ^ 2 * V := fun V hV =>
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_nonneg.mpr hWb0.le)
      (inv_anti₀ (by positivity) hWb) 2) hV
  have hVt : (D n).Var (fun z => treatedWeight (w n) z / Wb) ≤ M ^ 2 / nmin ^ 2 * N⁻¹ := by
    rw [(D n).Var_congr (fun z => div_eq_inv_mul (treatedWeight (w n) z) Wb),
      FiniteDesign.Var_const_mul]
    have hv : (D n).Var (treatedWeight (w n)) ≤ N * M ^ 2 :=
      var_treatedWeight_le (π n) hp0' hlt (hw n) (hM n)
    refine (hscale _ ((D n).Var_nonneg _)).trans ?_
    calc (nmin * N)⁻¹ ^ 2 * (D n).Var (treatedWeight (w n)) ≤ (nmin * N)⁻¹ ^ 2 * (N * M ^ 2) :=
          mul_le_mul_of_nonneg_left hv (sq_nonneg _)
      _ = M ^ 2 / nmin ^ 2 * N⁻¹ := by field_simp
  have hVc : (D n).Var (fun z => controlWeight (D n) (w n) z / Wb)
      ≤ M ^ 2 / c ^ 2 / nmin ^ 2 * N⁻¹ := by
    rw [(D n).Var_congr (fun z => div_eq_inv_mul (controlWeight (D n) (w n) z) Wb),
      FiniteDesign.Var_const_mul]
    have hv : (D n).Var (controlWeight (D n) (w n)) ≤ N * (M ^ 2 / c ^ 2) :=
      var_controlWeight_le (π n) hp0' hlt (hw n) (hM n) hc (hp1 n)
    refine (hscale _ ((D n).Var_nonneg _)).trans ?_
    calc (nmin * N)⁻¹ ^ 2 * (D n).Var (controlWeight (D n) (w n))
        ≤ (nmin * N)⁻¹ ^ 2 * (N * (M ^ 2 / c ^ 2)) := mul_le_mul_of_nonneg_left hv (sq_nonneg _)
      _ = M ^ 2 / c ^ 2 / nmin ^ 2 * N⁻¹ := by field_simp
  have ht := (D n).chebyshev (fun z => treatedWeight (w n) z / Wb) hδ0
  have hc' := (D n).chebyshev (fun z => controlWeight (D n) (w n) z / Wb) hδ0
  rw [hEt] at ht
  rw [hEc] at hc'
  have hor := FiniteDesign.Pr_or_le (D n) (fun z => δ ≤ |treatedWeight (w n) z / Wb - 1|)
    (fun z => δ ≤ |controlWeight (D n) (w n) z / Wb - 1|)
  have hsub : (D n).Pr (fun z => ε ≤ |tauHat (D n) (w n) (Y n) z - tauTilde (D n) (w n) (Y n) z
        - 0|)
      ≤ (D n).Pr (fun z => δ ≤ |treatedWeight (w n) z / Wb - 1|
          ∨ δ ≤ |controlWeight (D n) (w n) z / Wb - 1|) := by
    refine (D n).Pr_mono _ _ fun z hz => ?_
    by_contra hne
    push Not at hne
    obtain ⟨h1, h2⟩ := hne
    have hb := abs_tauHat_sub_tauTilde_le (D n) (hw n) (hY n) hB hWb0.ne' z
    rw [abs_sub_comm 1, abs_sub_comm 1] at hb
    rw [sub_zero] at hz
    have hs : 0 ≤ |treatedWeight (w n) z / Wb - 1| + |controlWeight (D n) (w n) z / Wb - 1| :=
      by positivity
    have : 2 * B * (|treatedWeight (w n) z / Wb - 1| + |controlWeight (D n) (w n) z / Wb - 1|)
        < ε := by
      have hε' : ε = 2 * (B + 1) * (2 * δ) := by rw [hδ]; field_simp; ring
      rw [hε']
      calc 2 * B * (|treatedWeight (w n) z / Wb - 1| + |controlWeight (D n) (w n) z / Wb - 1|)
          ≤ 2 * (B + 1) * (|treatedWeight (w n) z / Wb - 1|
              + |controlWeight (D n) (w n) z / Wb - 1|) :=
            mul_le_mul_of_nonneg_right (by linarith) hs
        _ < 2 * (B + 1) * (2 * δ) := mul_lt_mul_of_pos_left (by linarith) (by linarith)
    linarith
  calc _ ≤ _ := hsub
    _ ≤ _ := hor
    _ ≤ (D n).Var (fun z => treatedWeight (w n) z / Wb) / δ ^ 2
        + (D n).Var (fun z => controlWeight (D n) (w n) z / Wb) / δ ^ 2 := add_le_add ht hc'
    _ ≤ M ^ 2 / nmin ^ 2 * N⁻¹ / δ ^ 2 + M ^ 2 / c ^ 2 / nmin ^ 2 * N⁻¹ / δ ^ 2 :=
        add_le_add (div_le_div_of_nonneg_right hVt (sq_nonneg _))
          (div_le_div_of_nonneg_right hVc (sq_nonneg _))
    _ = K * N⁻¹ := by simp only [K]; ring

end Thm1i

/-! ### Theorem 1(v): the per-individual decomposition of `τ̃` -/

section Local

variable (D : FiniteDesign (C → Bool)) (w : I → C → ℝ) (Y : I → (C → Bool) → ℝ)

/-- [Individual `i`'s term `Zᵢ`](goal) of `τ̃ − τ_marg` (times `|𝕊|`):
`∑_s (wᵢ(s, d)/n̄)(1(s ∈ S)(Yᵢ − μ_t) − 1(s ∉ S) π_s/(1 − π_s)(Yᵢ − μ_c))`, for [a
design](hyp:D), [weights](hyp:w), [potential outcomes](hyp:Y) and [an individual](hyp:i). -/
noncomputable def zTerm (i : I) (z : C → Bool) : ℝ :=
  ∑ s, w i s / nBar D w * ((if z s = true then Y i z - muT D w Y else 0)
    - (if z s = true then 0 else candOdds D s * (Y i z - muC D w Y)))

/-- [`τ̃ = τ_marg + (1/|𝕊|) ∑ᵢ Zᵢ`](goal), for [any design](hyp:D). -/
lemma tauTilde_eq_sum (z : C → Bool) :
    tauTilde D w Y z = tauMarg D w Y + (1 / (Fintype.card C : ℝ)) * ∑ i, zTerm D w Y i z := by
  unfold tauTilde zTerm
  rw [Finset.sum_comm]

/-- The [locations individual `i`'s term reads](goal): those with [positive weight](hyp:w) and
those within [`d₀`](hyp:d0) under [a distance](hyp:dist). -/
noncomputable def readSet (dist : C → I → ℝ) (d0 : ℝ) (i : I) : Finset C :=
  univ.filter fun s => w i s ≠ 0 ∨ dist s i ≤ d0

/-- Under [no effect beyond `d₀`](hyp:h), [`Zᵢ` depends only on the assignment of
`readSet i`](goal). -/
lemma zTerm_local {dist : C → I → ℝ} {d0 : ℝ} (h : NoEffectBeyond dist d0 Y) (i : I)
    (z z' : C → Bool) (hz : ∀ s ∈ readSet w dist d0 i, z s = z' s) :
    zTerm D w Y i z = zTerm D w Y i z' := by
  have hY : Y i z = Y i z' := by
    rw [eq_restrictNear_of_noEffectBeyond h i z, eq_restrictNear_of_noEffectBeyond h i z']
    congr 1
    funext s
    unfold restrictNear
    split_ifs with hs
    · exact hz s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hs⟩)
    · rfl
  unfold zTerm
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hw : w i s = 0
  · simp [hw]
  · rw [hz s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hw⟩), hY]

/-- With [nonnegative weights](hyp:hw) summing to [at most `W` per individual](hyp:hWi),
[`|Yᵢ| ≤ B`](hyp:hY), [`n̄ ≥ n_min > 0`](hyp:hn) and [odds at most `1/c`](hyp:hodds),
[`|Zᵢ| ≤ (W/n_min) · 2B(1 + 1/c)`](goal). -/
lemma abs_zTerm_le (hw : ∀ i s, 0 ≤ w i s) {B : ℝ} (hB : 0 ≤ B) (hY : ∀ i z, |Y i z| ≤ B)
    {W nmin c : ℝ} (hWi : ∀ i, ∑ s, w i s ≤ W) (hnmin : 0 < nmin) (hn : nmin ≤ nBar D w)
    (hc : 0 < c) (hodds : ∀ s, candOdds D s ≤ 1 / c) (i : I) (z : C → Bool) :
    |zTerm D w Y i z| ≤ W / nmin * (2 * B * (1 + 1 / c)) := by
  have hmuT := abs_muT_le D hw hY hB
  have hmuC := abs_muC_le D hw hY hB
  have hnb : 0 < nBar D w := lt_of_lt_of_le hnmin hn
  have hK : 0 ≤ 2 * B * (1 + 1 / c) := by positivity
  unfold zTerm
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ s, |w i s / nBar D w * ((if z s = true then Y i z - muT D w Y else 0)
      - (if z s = true then 0 else candOdds D s * (Y i z - muC D w Y)))|
      ≤ w i s / nmin * (2 * B * (1 + 1 / c)) := by
    intro s
    rw [abs_mul, abs_of_nonneg (div_nonneg (hw i s) hnb.le)]
    have hin : |(if z s = true then Y i z - muT D w Y else 0)
        - (if z s = true then 0 else candOdds D s * (Y i z - muC D w Y))| ≤ 2 * B
        * (1 + 1 / c) := by
      have hY1 := hY i z
      have h0 := candOdds_nonneg D s
      split_ifs
      · rw [sub_zero]
        refine (abs_sub _ _).trans ?_
        have : 0 ≤ 2 * B * (1 / c) := by positivity
        nlinarith
      · rw [zero_sub, abs_neg, abs_mul, abs_of_nonneg h0]
        have hd : |Y i z - muC D w Y| ≤ 2 * B := (abs_sub _ _).trans (by linarith)
        calc candOdds D s * |Y i z - muC D w Y| ≤ (1 / c) * (2 * B) :=
              mul_le_mul (hodds s) hd (abs_nonneg _) (by positivity)
          _ ≤ 2 * B * (1 + 1 / c) := by nlinarith [show 0 ≤ 1 / c by positivity]
    exact mul_le_mul (div_le_div_of_nonneg_left (hw i s) hnmin hn) hin (abs_nonneg _)
      (div_nonneg (hw i s) hnmin.le)
  refine (Finset.sum_le_sum fun s _ => hterm s).trans ?_
  rw [← Finset.sum_mul, ← Finset.sum_div]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hWi i) hnmin.le) hK

end Local

/-! ### Theorem 1(v): the CLT under Assumption 3(a) -/

section Thm1v

open MeasureTheory ProbabilityTheory in
/-- The [dependency graph](goal) of [a family](hyp:X) in which [each member depends only on the
locations `Γᵢ`](hyp:hX), under independent assignment with [probabilities](hyp:π) in
[`[0, 1)`](hyp:hp0,hp1): `i` and `j` are adjacent iff `i = j` or `Γᵢ` and `Γⱼ` meet. -/
noncomputable def spatialDepGraph {C I : Type*} [Fintype C] [DecidableEq C]
    (π : C → ℝ) (hp0 : ∀ s, 0 ≤ π s) (hp1 : ∀ s, π s < 1) (Γ : I → Finset C)
    (X : I → (C → Bool) → ℝ)
    (hX : ∀ i (z z' : C → Bool), (∀ s ∈ Γ i, z s = z' s) → X i z = X i z') :
    Causalean.Mathlib.Probability.SteinMethod.DepGraph X (bern π hp0 hp1).toMeasure where
  G i j := i = j ∨ ¬ Disjoint (Γ i) (Γ j)
  decG := Classical.decRel _
  refl i := Or.inl rfl
  symm i j h := h.elim (fun h => Or.inl h.symm) (fun h => Or.inr fun hd => h hd.symm)
  meas i := measurable_of_countable _
  indep A B hAB := by
    classical
    have hdisj : Disjoint (A.biUnion Γ) (B.biUnion Γ) := by
      rw [Finset.disjoint_biUnion_left]
      intro a ha
      rw [Finset.disjoint_biUnion_right]
      intro b hb
      have := hAB a ha b hb
      push Not at this
      exact this.2
    unfold bern bernoulliDesign
    exact indepFun_prodDesign_of_depends_on_disjoint_blocks _ hdisj _ _
      (fun v v' h => funext fun k => hX k v v' fun c hc =>
        h c (Finset.mem_biUnion.mpr ⟨k, k.2, hc⟩))
      (fun v v' h => funext fun k => hX k v v' fun c hc =>
        h c (Finset.mem_biUnion.mpr ⟨k, k.2, hc⟩))

variable {C I : ℕ → Type*} [∀ n, Fintype (C n)] [∀ n, DecidableEq (C n)] [∀ n, Fintype (I n)]
  [∀ n, DecidableEq (I n)]

open MeasureTheory ProbabilityTheory in
/-- **Theorem 1(v) under Assumption 3(a).** Consider a sequence of populations with independent
assignment (Assumption 1, [`π_s ∈ (0, 1 − c]`](hyp:hp0,hp1)), [nonnegative weights](hyp:hw) with
[`∑_s wᵢ(s) ≤ W` per individual](hyp:hWi), [outcomes bounded by `B`](hyp:hY), [no effect beyond
`d₀`](hyp:h3a) (Assumption 3(a)), [`n̄ ≥ n_min > 0`](hyp:hnmin,hn), and suppose [each individual's
read set meets those of at most `mₙ` individuals](hyp:hdeg) (itself included),
[`|𝕀| ≤ ρ|𝕊|`](hyp:hI), [`mₙ⁴/|𝕊| → 0`](hyp:hrate) and [`√|𝕊| σ ≥ σ_min > 0`](hyp:hσmin,hσ) (the
paper's `1/σ = O(√|𝕊|)`). Then [`(τ̃(d) − τ_marg(d))/σ ⇒ N(0, 1)`](goal): its CDF converges
pointwise to `Φ`. Here `σ² = Var τ̃(d)`. The proof is the dependency-graph CLT of
`Statistics/DesignBased/GrowingDegreeCLT.lean` in place of Jenish and Prucha's mixing CLT. -/
theorem tauTilde_clt (π : ∀ n, C n → ℝ) {c : ℝ} (hc : 0 < c) (hp0 : ∀ n s, 0 < π n s)
    (hp1 : ∀ n s, π n s ≤ 1 - c) (w : ∀ n, I n → C n → ℝ) (hw : ∀ n i s, 0 ≤ w n i s) (W : ℝ)
    (hW : 0 ≤ W) (hWi : ∀ n i, ∑ s, w n i s ≤ W) (Y : ∀ n, I n → (C n → Bool) → ℝ) (B : ℝ)
    (hB : 0 ≤ B)
    (hY : ∀ n i z, |Y n i z| ≤ B) (dist : ∀ n, C n → I n → ℝ) (d0 : ℝ)
    (h3a : ∀ n, NoEffectBeyond (dist n) d0 (Y n)) (nmin : ℝ) (hnmin : 0 < nmin)
    (hn : ∀ n, nmin ≤ nBar (bernSeq π hc hp0 hp1 n) (w n)) (m : ℕ → ℕ) (hm1 : ∀ n, 1 ≤ m n)
    (hdeg : ∀ n i, (univ.filter fun j => i = j ∨
      ¬ Disjoint (readSet (w n) (dist n) d0 i) (readSet (w n) (dist n) d0 j)).card ≤ m n)
    (ρ : ℝ) (hI : ∀ n, (Fintype.card (I n) : ℝ) ≤ ρ * Fintype.card (C n))
    (hrate : Tendsto (fun n => (m n : ℝ) ^ 4 / Fintype.card (C n)) atTop (𝓝 0))
    (σmin : ℝ) (hσmin : 0 < σmin)
    (hσ : ∀ n, σmin ≤ Real.sqrt (Fintype.card (C n)) * Real.sqrt
      ((bernSeq π hc hp0 hp1 n).Var (tauTilde (bernSeq π hc hp0 hp1 n) (w n) (Y n)))) :
    ∀ x : ℝ, Tendsto (fun n => (bernSeq π hc hp0 hp1 n).Pr (fun z =>
        (tauTilde (bernSeq π hc hp0 hp1 n) (w n) (Y n) z
            - tauMarg (bernSeq π hc hp0 hp1 n) (w n) (Y n))
          / Real.sqrt ((bernSeq π hc hp0 hp1 n).Var
            (tauTilde (bernSeq π hc hp0 hp1 n) (w n) (Y n))) ≤ x))
      atTop (𝓝 (ProbabilityTheory.stdNormalCDF x)) := by
  classical
  set Dn := bernSeq π hc hp0 hp1
  set T : ∀ n, (C n → Bool) → ℝ := fun n => tauTilde (Dn n) (w n) (Y n)
  set τm : ℕ → ℝ := fun n => tauMarg (Dn n) (w n) (Y n)
  set sd : ℕ → ℝ := fun n => Real.sqrt ((Dn n).Var (T n))
  set N : ℕ → ℝ := fun n => (Fintype.card (C n) : ℝ)
  set Z : ∀ n, I n → (C n → Bool) → ℝ := fun n => zTerm (Dn n) (w n) (Y n)
  have hlt : ∀ n s, π n s < 1 := fun n s => (hp1 n s).trans_lt (by linarith)
  have hp0' : ∀ n s, 0 ≤ π n s := fun n s => (hp0 n s).le
  have hN : ∀ n, 0 < N n := fun n => by
    rcases (Nat.cast_nonneg (Fintype.card (C n)) : (0 : ℝ) ≤ _).lt_or_eq with h | h
    · exact h
    · have := hσ n
      rw [← h, Real.sqrt_zero, zero_mul] at this
      linarith
  have hsd : ∀ n, 0 < sd n := fun n => by
    rcases (Real.sqrt_nonneg _ : 0 ≤ sd n).lt_or_eq with h | h
    · exact h
    · have := hσ n
      change σmin ≤ Real.sqrt (N n) * sd n at this
      have h0 : sd n = 0 := h.symm
      rw [h0, mul_zero] at this
      linarith
  have hlow : ∀ n, σmin * Real.sqrt (N n) ≤ N n * sd n := fun n => by
    have h := hσ n
    change σmin ≤ Real.sqrt (N n) * sd n at h
    have hs := Real.sqrt_nonneg (N n)
    calc σmin * Real.sqrt (N n) ≤ (Real.sqrt (N n) * sd n) * Real.sqrt (N n) :=
          mul_le_mul_of_nonneg_right h hs
      _ = (Real.sqrt (N n) * Real.sqrt (N n)) * sd n := by ring
      _ = N n * sd n := by rw [Real.mul_self_sqrt (hN n).le]
  -- the bound on each term
  set K : ℝ := W / nmin * (2 * B * (1 + 1 / c))
  have hodds : ∀ n s, candOdds (Dn n) s ≤ 1 / c := fun n s => by
    simp only [Dn, candOdds, candProb_bernoulli]
    exact div_le_div₀ zero_le_one (by linarith [hp1 n s, hc]) hc (by linarith [hp1 n s])
  have hZb : ∀ n i z, |Z n i z| ≤ K := fun n i z =>
    abs_zTerm_le (Dn n) (w n) (Y n) (hw n) hB (hY n) (hWi n) hnmin (hn n) hc (hodds n) i z
  have hK0 : 0 ≤ K := by positivity
  -- the decomposition of `τ̃`
  have hT : ∀ n z, T n z = τm n + (1 / N n) * ∑ i, Z n i z := fun n z =>
    tauTilde_eq_sum (Dn n) (w n) (Y n) z
  have hET : ∀ n, (Dn n).E (T n) = τm n := fun n =>
    E_tauTilde_eq_tauMarg (w n) (Y n) (π n) (hp0' n) (hlt n)
  have hEZ : ∀ n, ∑ i, (Dn n).E (Z n i) = 0 := fun n => by
    have h1 := hET n
    rw [(Dn n).E_congr (hT n), FiniteDesign.E_add, FiniteDesign.E_const,
      FiniteDesign.E_const_mul, FiniteDesign.E_sum] at h1
    have h2 : (1 / N n) * ∑ i, (Dn n).E (Z n i) = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd h (by have := hN n; positivity)
    · exact h
  -- the standardized summands
  set X' : ∀ n, I n → (C n → Bool) → ℝ :=
    fun n i z => (Z n i z - (Dn n).E (Z n i)) / (N n * sd n)
  have hX'dep : ∀ n i (z z' : C n → Bool),
      (∀ s ∈ readSet (w n) (dist n) d0 i, z s = z' s) → X' n i z = X' n i z' :=
    fun n i z z' h => by
      simp only [X', Z]
      rw [zTerm_local (Dn n) (w n) (Y n) (h3a n) i z z' h]
  set DG := fun n => spatialDepGraph (π n) (hp0' n) (hlt n) (readSet (w n) (dist n) d0) (X' n)
    (hX'dep n)
  have hdeg' : ∀ n i, ((DG n).nbhd i).card ≤ m n := fun n i => by
    refine le_trans (Finset.card_le_card fun j hj => ?_) (hdeg n i)
    rw [Causalean.Mathlib.Probability.SteinMethod.DepGraph.mem_nbhd_iff] at hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
  set Bn : ℕ → ℝ := fun n => 2 * K / (σmin * Real.sqrt (N n))
  have hBn : ∀ n, 0 ≤ Bn n := fun n => by positivity
  have hbound : ∀ n i z, |X' n i z| ≤ Bn n := by
    intro n i z
    have hEZb : |(Dn n).E (Z n i)| ≤ K := (Dn n).abs_E_le (hZb n i)
    have hnum : |Z n i z - (Dn n).E (Z n i)| ≤ 2 * K :=
      (abs_sub _ _).trans (by linarith [hZb n i z])
    have hden : 0 < N n * sd n := mul_pos (hN n) (hsd n)
    have hsq : 0 < Real.sqrt (N n) := Real.sqrt_pos.mpr (hN n)
    simp only [X', Bn]
    rw [abs_div, abs_of_pos hden, div_le_div_iff₀ hden (by positivity)]
    calc |Z n i z - (Dn n).E (Z n i)| * (σmin * Real.sqrt (N n))
        ≤ 2 * K * (σmin * Real.sqrt (N n)) :=
          mul_le_mul_of_nonneg_right hnum (by positivity)
      _ ≤ 2 * K * (N n * sd n) := mul_le_mul_of_nonneg_left (hlow n) (by positivity)
  have hsum : ∀ n z, Causalean.Mathlib.Probability.SteinMethod.depSum (X' n) z
      = (T n z - τm n) / sd n := fun n z => by
    simp only [Causalean.Mathlib.Probability.SteinMethod.depSum, X']
    rw [← Finset.sum_div, Finset.sum_sub_distrib, hEZ n, hT n z]
    have := (hN n).ne'
    have := (hsd n).ne'
    field_simp
    ring
  have hmean : ∀ n i, (Dn n).E (X' n i) = 0 := fun n i => by
    simp only [X', div_eq_mul_inv]
    rw [FiniteDesign.E_mul_const, FiniteDesign.E_sub, FiniteDesign.E_const, sub_self, zero_mul]
  -- the rates
  set c1 : ℝ := ρ * (2 * K / σmin) ^ 4
  set c2 : ℝ := ρ * (2 * K / σmin) ^ 3
  have hm1R : ∀ n, (1 : ℝ) ≤ m n := fun n => by exact_mod_cast hm1 n
  have hrate1 : Tendsto (fun n => (m n : ℝ) ^ 3 * (Fintype.card (I n) : ℝ) * (Bn n) ^ 4)
      atTop (𝓝 0) := by
    have hlim : Tendsto (fun n => c1 * ((m n : ℝ) ^ 4 / N n)) atTop (𝓝 0) := by
      simpa using hrate.const_mul c1
    refine squeeze_zero (fun n => by positivity) (fun n => ?_) hlim
    have hsN : Real.sqrt (N n) ^ 4 = N n ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (hN n).le]
    have h34 : (m n : ℝ) ^ 3 ≤ (m n : ℝ) ^ 4 := pow_le_pow_right₀ (hm1R n) (by norm_num)
    have hB4 : Bn n ^ 4 = (2 * K / σmin) ^ 4 / N n ^ 2 := by
      simp only [Bn, div_pow, mul_pow, hsN]
      field_simp
    rw [hB4]
    have hNn := hN n
    calc (m n : ℝ) ^ 3 * (Fintype.card (I n) : ℝ) * ((2 * K / σmin) ^ 4 / N n ^ 2)
        ≤ (m n : ℝ) ^ 4 * (ρ * N n) * ((2 * K / σmin) ^ 4 / N n ^ 2) := by
          gcongr
          exact hI n
      _ = c1 * ((m n : ℝ) ^ 4 / N n) := by simp only [c1]; field_simp
  have hrate2 : Tendsto (fun n => (m n : ℝ) ^ 2 * (Fintype.card (I n) : ℝ) * (Bn n) ^ 3)
      atTop (𝓝 0) := by
    have hlim : Tendsto (fun n => c2 * Real.sqrt ((m n : ℝ) ^ 4 / N n)) atTop (𝓝 0) := by
      have := ((Real.continuous_sqrt.tendsto 0).comp hrate).const_mul c2
      simpa using this
    refine squeeze_zero (fun n => by positivity) (fun n => ?_) hlim
    have hNn := hN n
    have hsq := Real.sqrt_pos.mpr hNn
    have hsN : Real.sqrt (N n) ^ 3 = N n * Real.sqrt (N n) := by
      rw [pow_succ, sq, Real.mul_self_sqrt hNn.le]
    have hsq4 : Real.sqrt ((m n : ℝ) ^ 4 / N n) = (m n : ℝ) ^ 2 / Real.sqrt (N n) := by
      rw [Real.sqrt_div' _ hNn.le, show (m n : ℝ) ^ 4 = ((m n : ℝ) ^ 2) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    have hB3 : Bn n ^ 3 = (2 * K / σmin) ^ 3 / (N n * Real.sqrt (N n)) := by
      simp only [Bn, div_pow, mul_pow, hsN]
      field_simp
    rw [hB3, hsq4]
    calc (m n : ℝ) ^ 2 * (Fintype.card (I n) : ℝ) * ((2 * K / σmin) ^ 3 / (N n * Real.sqrt (N n)))
        ≤ (m n : ℝ) ^ 2 * (ρ * N n) * ((2 * K / σmin) ^ 3 / (N n * Real.sqrt (N n))) := by
          gcongr
          exact hI n
      _ = c2 * ((m n : ℝ) ^ 2 / Real.sqrt (N n)) := by simp only [c2]; field_simp
  have hclt := Statistics.DesignBased.design_cdf_clt_of_depGraph_growing Dn T
    (fun n => Real.sqrt_pos.mp (hsd n)) X' DG m hdeg' Bn hBn hbound hrate1 hrate2
    hmean (fun n z => by rw [hET n]; exact hsum n z)
  intro x
  simpa only [hET] using hclt x

end Thm1v

/-! ### Theorem 4: the type-mean propensity estimator -/

section TypeMeanRate

variable {T : Type*} [DecidableEq T] (Zt : C → T)

omit [DecidableEq C] in
lemma typeMean_eq_lin (z : C → Bool) (s : C) :
    typeMean Zt z s = ∑ t, (if Zt t = Zt s then 1 / typeCount Zt s else 0) * treatInd t z := by
  unfold typeMean treatInd
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs <;> simp [div_eq_mul_inv]

omit [DecidableEq C] in
lemma sum_sameType (s : C) (f : C → ℝ) (hf : ∀ t, Zt t = Zt s → f t = f s) :
    ∑ t, (if Zt t = Zt s then f t else 0) = typeCount Zt s * f s := by
  rw [← Finset.sum_filter, Finset.sum_congr rfl fun t ht => hf t (Finset.mem_filter.mp ht).2,
    Finset.sum_const, nsmul_eq_mul]
  rfl

omit [DecidableEq C] in
/-- Each location type contributes one: [`∑_s 1/n_{Z_s}` is the number of types
present](goal). -/
lemma sum_inv_typeCount : ∑ s, 1 / typeCount Zt s = ((univ.image Zt).card : ℝ) := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ.image Zt) (g := Zt)
    (fun s _ => Finset.mem_image_of_mem Zt (Finset.mem_univ s))]
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_congr rfl fun τ hτ => ?_
  obtain ⟨s0, -, hs0⟩ := Finset.mem_image.mp hτ
  have hc : ∀ s ∈ univ.filter (fun s => Zt s = τ), 1 / typeCount Zt s = 1 / typeCount Zt s0 := by
    intro s hs
    have : Zt s = Zt s0 := by rw [(Finset.mem_filter.mp hs).2, hs0]
    simp only [typeCount, this]
  rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
  have hcard : ((univ.filter fun s => Zt s = τ).card : ℝ) = typeCount Zt s0 := by
    simp only [typeCount, hs0]
  rw [hcard, mul_one_div_cancel (typeCount_pos Zt s0).ne', Nat.cast_one]

omit [DecidableEq C] in
/-- Over [any set of locations](hyp:S), [`∑_{s ∈ S} 1/n_{Z_s}` is at most the number
of types present in `S`](goal). -/
lemma sum_inv_typeCount_le (S : Finset C) :
    ∑ s ∈ S, 1 / typeCount Zt s ≤ ((S.image Zt).card : ℝ) := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := S.image Zt) (g := Zt)
    (fun s hs => Finset.mem_image_of_mem Zt hs), Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_le_sum fun τ hτ => ?_
  obtain ⟨s0, -, hs0⟩ := Finset.mem_image.mp hτ
  have hc : ∀ s ∈ S.filter (fun s => Zt s = τ), 1 / typeCount Zt s = 1 / typeCount Zt s0 := by
    intro s hs
    have : Zt s = Zt s0 := by rw [(Finset.mem_filter.mp hs).2, hs0]
    simp only [typeCount, this]
  rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, mul_one_div,
    div_le_iff₀ (typeCount_pos Zt s0), Nat.cast_one, one_mul]
  unfold typeCount
  exact_mod_cast Finset.card_le_card fun s hs => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    rw [hs.2, hs0]

variable (π : C → ℝ) (hp0 : ∀ s, 0 ≤ π s) (hp1 : ∀ s, π s < 1)
  (hπ : ∀ s t, Zt s = Zt t → π s = π t)
include hπ

/-- Under independent assignment with [probabilities constant within types](hyp:hπ) (Assumption
5), [the type mean is unbiased](goal): `E π̂_s = π_s`. -/
lemma E_typeMean (s : C) : (bern π hp0 hp1).E (fun z => typeMean Zt z s) = π s := by
  simp only [typeMean_eq_lin]
  rw [FiniteDesign.E_sum]
  simp only [FiniteDesign.E_const_mul, show ∀ t, (bern π hp0 hp1).E (treatInd t) = π t from
    fun t => bernoulliDesign_E_treat _ _ _ t]
  rw [show (∑ t, (if Zt t = Zt s then 1 / typeCount Zt s else 0) * π t)
      = ∑ t, (if Zt t = Zt s then π t / typeCount Zt s else 0) from
    Finset.sum_congr rfl fun t _ => by split_ifs <;> ring]
  rw [sum_sameType Zt s (fun t => π t / typeCount Zt s) fun t ht => by rw [hπ t s ht]]
  field_simp [(typeCount_pos Zt s).ne']

/-- [`E(π̂_s − π_s)² = π_s(1 − π_s)/n_{Z_s}`](goal) under the same conditions. -/
lemma E_sq_typeMean (s : C) :
    (bern π hp0 hp1).E (fun z => (typeMean Zt z s - π s) ^ 2)
      = π s * (1 - π s) / typeCount Zt s := by
  have hE := E_typeMean Zt π hp0 hp1 hπ s
  have hV : (bern π hp0 hp1).Var (fun z => typeMean Zt z s)
      = (bern π hp0 hp1).E (fun z => (typeMean Zt z s - π s) ^ 2) := by
    unfold FiniteDesign.Var; rw [hE]
  rw [← hV, (bern π hp0 hp1).Var_congr (fun z => typeMean_eq_lin Zt z s), var_lin_treatInd]
  rw [show (∑ t, (if Zt t = Zt s then 1 / typeCount Zt s else 0) ^ 2 * (π t * (1 - π t)))
      = ∑ t, (if Zt t = Zt s then π t * (1 - π t) / typeCount Zt s ^ 2 else 0) from
    Finset.sum_congr rfl fun t _ => by split_ifs <;> ring]
  rw [sum_sameType Zt s (fun t => π t * (1 - π t) / typeCount Zt s ^ 2) fun t ht => by
    rw [hπ t s ht]]
  have := (typeCount_pos Zt s).ne'
  field_simp

/-- **Theorem 4, finite form.** Under independent assignment with [probabilities constant within
types](hyp:hπ), [`E ∑_s (π̂_s − π_s)² ≤ |ℤ|/4`](goal), with `|ℤ|` the number of types present. -/
theorem E_sum_sq_typeMean_le :
    (bern π hp0 hp1).E (fun z => ∑ s, (typeMean Zt z s - π s) ^ 2)
      ≤ ((univ.image Zt).card : ℝ) / 4 := by
  rw [FiniteDesign.E_sum]
  simp only [E_sq_typeMean Zt π hp0 hp1 hπ]
  rw [← sum_inv_typeCount, Finset.sum_div]
  refine Finset.sum_le_sum fun s _ => ?_
  have hpos := typeCount_pos Zt s
  rw [div_le_div_iff₀ hpos (by norm_num), div_mul_eq_mul_div, one_mul,
    le_div_iff₀ hpos]
  nlinarith [sq_nonneg (π s - 1 / 2)]

/-- **Theorem 4, finite form over a subset.** Under independent assignment with [probabilities
constant within types](hyp:hπ), for [any set of locations](hyp:S), [`E ∑_{s ∈ S} (π̂_s − π_s)²` is
at most a quarter of the number of types present in `S`](goal). -/
theorem E_sum_sq_typeMean_le_on (S : Finset C) :
    (bern π hp0 hp1).E (fun z => ∑ s ∈ S, (typeMean Zt z s - π s) ^ 2)
      ≤ ((S.image Zt).card : ℝ) / 4 := by
  rw [FiniteDesign.E_sum]
  simp only [E_sq_typeMean Zt π hp0 hp1 hπ]
  refine le_trans ?_ (div_le_div_of_nonneg_right (sum_inv_typeCount_le Zt S) (by norm_num))
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun s _ => ?_
  have hpos := typeCount_pos Zt s
  rw [div_le_div_iff₀ hpos (by norm_num), div_mul_eq_mul_div, one_mul, le_div_iff₀ hpos]
  nlinarith [sq_nonneg (π s - 1 / 2)]

/-- **Theorem 4, second conclusion.** Under independent assignment with [probabilities constant
within types](hyp:hπ), a location with [`π_s = 0`](hyp:hs), that is, one outside the candidate set,
has [`π̂_s = 0` with probability one](goal): no location of its type is ever realized. -/
theorem Pr_typeMean_eq_zero {s : C} (hs : π s = 0) :
    (bern π hp0 hp1).Pr (fun z => typeMean Zt z s = 0) = 1 := by
  rw [← (bern π hp0 hp1).p_sum]
  unfold FiniteDesign.Pr FiniteDesign.E FiniteDesign.ind
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases h : ∃ t, Zt t = Zt s ∧ z t = true
  · obtain ⟨t, ht, hzt⟩ := h
    have : (bern π hp0 hp1).p z = 0 := by
      change ∏ s, (coinDesign (π s) (hp0 s) (hp1 s).le).p (z s) = 0
      refine Finset.prod_eq_zero (Finset.mem_univ t) ?_
      rw [hzt]
      exact (hπ t s ht).trans hs
    rw [this, zero_mul]
  · push Not at h
    have : typeMean Zt z s = 0 := by
      unfold typeMean
      rw [Finset.sum_eq_zero fun t _ => ?_, zero_div]
      split_ifs with h1 h2
      · exact absurd h2 (h t h1)
      · rfl
      · rfl
    rw [if_pos this, mul_one]

end TypeMeanRate

/-- **Markov's inequality** for a [nonnegative statistic](hyp:hX) at [a positive level](hyp:hε):
[`Pr(ε ≤ X) ≤ E X/ε`](goal). -/
lemma pr_ge_le_E_div {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω) (X : Ω → ℝ)
    (hX : ∀ z, 0 ≤ X z) {ε : ℝ} (hε : 0 < ε) :
    D.Pr (fun z => ε ≤ X z) ≤ D.E X / ε := by
  rw [le_div_iff₀ hε, mul_comm, ← FiniteDesign.E_ind, ← FiniteDesign.E_const_mul]
  exact D.E_mono fun z => by
    unfold FiniteDesign.ind; split_ifs with h
    · linarith
    · simpa using hX z

section Thm4

variable {C T : ℕ → Type*} [∀ n, Fintype (C n)] [∀ n, DecidableEq (C n)] [∀ n, DecidableEq (T n)]

/-- **Theorem 4.** Along a sequence of populations with independent assignment ([`π_s ∈ [0,
1)`](hyp:hp0,hp1)) and [probabilities constant within types](hyp:hπ) (Assumption 5), if [the
number of types present is `o(√|𝕊|)`](hyp:hZ), then [`√|𝕊| · |𝕊|⁻¹ ∑_s (π̂_s − π_s)² → 0` in
probability](goal), i.e. `√(|𝕊|⁻¹ ∑_s (π̂_s − π_s)²) = o_p(|𝕊|^{-1/4})`. -/
theorem tendstoInProb_typeMean_sq_err (Zt : ∀ n, C n → T n) (π : ∀ n, C n → ℝ)
    (hp0 : ∀ n s, 0 ≤ π n s)
    (hp1 : ∀ n s, π n s < 1) (hπ : ∀ n s t, Zt n s = Zt n t → π n s = π n t)
    (hZ : Tendsto (fun n => ((univ.image (Zt n)).card : ℝ) / Real.sqrt (Fintype.card (C n)))
      atTop (𝓝 0)) :
    FiniteDesign.TendstoInProb (fun n => bern (π n) (hp0 n) (hp1 n))
      (fun n z => Real.sqrt (Fintype.card (C n)) / Fintype.card (C n)
        * ∑ s, (typeMean (Zt n) z s - π n s) ^ 2) (fun _ => 0) := by
  intro ε hε
  have hlim : Tendsto (fun n => ((univ.image (Zt n)).card : ℝ) / Real.sqrt (Fintype.card (C n))
      / (4 * ε)) atTop (𝓝 0) := by simpa using hZ.div_const (4 * ε)
  refine squeeze_zero (fun n => FiniteDesign.Pr_nonneg _ _) (fun n => ?_) hlim
  set D := bern (π n) (hp0 n) (hp1 n)
  set N : ℝ := (Fintype.card (C n) : ℝ)
  have hk : 0 ≤ Real.sqrt N / N := div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
  have hX : ∀ z, 0 ≤ Real.sqrt N / N * ∑ s, (typeMean (Zt n) z s - π n s) ^ 2 :=
    fun z => mul_nonneg hk (Finset.sum_nonneg fun s _ => sq_nonneg _)
  calc D.Pr (fun z => ε ≤ |Real.sqrt N / N * ∑ s, (typeMean (Zt n) z s - π n s) ^ 2 - 0|)
      = D.Pr (fun z => ε ≤ Real.sqrt N / N * ∑ s, (typeMean (Zt n) z s - π n s) ^ 2) :=
        D.Pr_congr _ _ fun z => by rw [sub_zero, abs_of_nonneg (hX z)]
    _ ≤ D.E (fun z => Real.sqrt N / N * ∑ s, (typeMean (Zt n) z s - π n s) ^ 2) / ε :=
        pr_ge_le_E_div D _ hX hε
    _ ≤ Real.sqrt N / N * (((univ.image (Zt n)).card : ℝ) / 4) / ε := by
        rw [FiniteDesign.E_const_mul]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (E_sum_sq_typeMean_le (Zt n) (π n) (hp0 n) (hp1 n) (hπ n)) hk) hε.le
    _ = ((univ.image (Zt n)).card : ℝ) / Real.sqrt N / (4 * ε) := by
        rcases (Nat.cast_nonneg (Fintype.card (C n)) : (0 : ℝ) ≤ N).lt_or_eq with hN | hN
        · have hs := Real.sqrt_pos.mpr hN
          have key : ∀ N' r k : ℝ, 0 < r → N' = r * r →
              r / N' * (k / 4) / ε = k / r / (4 * ε) := by
            intro N' r k hr hN'; subst hN'; field_simp
          exact key N (Real.sqrt N) _ hs (Real.mul_self_sqrt hN.le).symm
        · have h0 : N = 0 := hN.symm
          simp [h0]

/-- **Theorem 4, both conclusions.** The known set `𝕊̃` of locations is `C n`, and the candidate
set is `𝕊 = {s : π_s > 0}`. Along a sequence of populations with independent assignment ([`π_s ∈
[0, 1)`](hyp:hp0,hp1)) and [probabilities constant within types](hyp:hπ) (Assumption 5), if [the
number of types present in `𝕊` is `o(√|𝕊|)`](hyp:hZ), then [`√|𝕊| · |𝕊|⁻¹ ∑_{s ∈ 𝕊} (π̂_s −
π_s)² → 0` in probability, and `π̂_s = 0` with probability one for every `s ∈ 𝕊̃ ∖ 𝕊`](goal).
Nothing is assumed about the number of locations or types outside `𝕊`. -/
theorem typeMean_rate_and_zero (Zt : ∀ n, C n → T n) (π : ∀ n, C n → ℝ)
    (hp0 : ∀ n s, 0 ≤ π n s)
    (hp1 : ∀ n s, π n s < 1) (hπ : ∀ n s t, Zt n s = Zt n t → π n s = π n t)
    (hZ : Tendsto (fun n => (((univ.filter fun s => 0 < π n s).image (Zt n)).card : ℝ)
      / Real.sqrt ((univ.filter fun s => 0 < π n s).card)) atTop (𝓝 0)) :
    FiniteDesign.TendstoInProb (fun n => bern (π n) (hp0 n) (hp1 n))
        (fun n z => Real.sqrt ((univ.filter fun s => 0 < π n s).card)
            / (univ.filter fun s => 0 < π n s).card
          * ∑ s ∈ univ.filter (fun s => 0 < π n s), (typeMean (Zt n) z s - π n s) ^ 2)
        (fun _ => 0)
      ∧ ∀ n s, ¬ 0 < π n s →
          (bern (π n) (hp0 n) (hp1 n)).Pr (fun z => typeMean (Zt n) z s = 0) = 1 := by
  refine ⟨fun ε hε => ?_, fun n s hs => Pr_typeMean_eq_zero (Zt n) (π n) (hp0 n) (hp1 n) (hπ n)
    (le_antisymm (not_lt.mp hs) (hp0 n s))⟩
  have hlim := hZ.div_const (4 * ε)
  rw [zero_div] at hlim
  refine squeeze_zero (fun n => FiniteDesign.Pr_nonneg _ _) (fun n => ?_) hlim
  set D := bern (π n) (hp0 n) (hp1 n)
  set S := univ.filter fun s => 0 < π n s
  set N : ℝ := (S.card : ℝ)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hk : 0 ≤ Real.sqrt N / N := div_nonneg (Real.sqrt_nonneg _) hN
  have hX : ∀ z, 0 ≤ Real.sqrt N / N * ∑ s ∈ S, (typeMean (Zt n) z s - π n s) ^ 2 :=
    fun z => mul_nonneg hk (Finset.sum_nonneg fun s _ => sq_nonneg _)
  calc D.Pr (fun z => ε ≤ |Real.sqrt N / N * ∑ s ∈ S, (typeMean (Zt n) z s - π n s) ^ 2 - 0|)
      = D.Pr (fun z => ε ≤ Real.sqrt N / N * ∑ s ∈ S, (typeMean (Zt n) z s - π n s) ^ 2) :=
        D.Pr_congr _ _ fun z => by rw [sub_zero, abs_of_nonneg (hX z)]
    _ ≤ D.E (fun z => Real.sqrt N / N * ∑ s ∈ S, (typeMean (Zt n) z s - π n s) ^ 2) / ε :=
        pr_ge_le_E_div D _ hX hε
    _ ≤ Real.sqrt N / N * (((S.image (Zt n)).card : ℝ) / 4) / ε := by
        rw [FiniteDesign.E_const_mul]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (E_sum_sq_typeMean_le_on (Zt n) (π n) (hp0 n) (hp1 n) (hπ n) S) hk) hε.le
    _ = ((S.image (Zt n)).card : ℝ) / Real.sqrt N / (4 * ε) := by
        rw [Real.sqrt_div_self']
        ring

end Thm4

end Pollmann
end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.Pollmann

@[deprecated (since := "2026-12-13")] alias pollmann_thm1_i := tendstoInProb_tauHat_sub_tauTilde
@[deprecated (since := "2026-12-13")] alias pollmann_thm1_v := tauTilde_clt
@[deprecated (since := "2026-12-13")] alias pollmann_thm4 := tendstoInProb_typeMean_sq_err

end ExperimentLib.Pollmann
