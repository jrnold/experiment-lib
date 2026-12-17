module

public import Causalean.Experimentation.DesignBased.Risk
public import Causalean.Experimentation.DesignBased.EdgeVarianceBound
public import Causalean.Stat.FiniteDesign.MeasureBridge

/-!
# Variance and expectation bounds for a finite design

Elementary bounds for a `FiniteDesign` that Causalean lacks, stated once.

## Main results

* `Var_le_sq_of_abs_le`: `|X| ≤ b ⇒ Var X ≤ b²`.
* `Var_linear_le_sq`: `Var(aX + bY) ≤ (|a|σ_X + |b|σ_Y)²`, and its corollaries
  `Var_linear_le`, `Var_add_le` and `Var_sub_le` (`≤ 2 Var X + 2 Var Y`).
* `Var_le_E_sq`, `Var_le_E_sq_sub`: `Var X ≤ E (X − c)²`, from Causalean's `var_le_mse`.
* `abs_E_le_E`: `|X| ≤ Y ⇒ |E X| ≤ E Y`.
* `Pr_le_E_sq`: Markov's inequality on the second moment, `P(|X| ≥ ε) ≤ E[X²]/ε²` (moved from
  ParkWager, also used by LiWager).
* `E_congr_supp`: expectations agree when the integrands agree on the support (Causalean has
  it only on `Fin n → Bool`).
* `Var_pos_of_ne`: a statistic that differs at two assignments of positive probability has
  positive variance (moved from ZiglerPapadogeorgou; also used by
  ThiyageswaranMcCormickBrennan).

## Implementation notes

Causalean already supplies `FiniteDesign.E_mono`, `FiniteDesign.abs_E_le`
(DB/EdgeVarianceBound), `FiniteDesign.Var_nonneg` and `FiniteDesign.var_le_mse` (DB/Risk),
`FiniteDesign.Pr_mono` and `FiniteDesign.Pr_congr` (FD/DesignCore), `FiniteDesign.Pr_or_le`
(DB/InProb), `FiniteDesign.abs_Cov_le` (FD/MeasureBridge) and
`TwoStageInterference.FiniteDesign.Var_add_const`; the paper folders' local copies of those now
call them. The bounds here were each proved again in several paper folders before: the first in
Core/Design/SaturationDesign, Harshaw, NeymanJackknife and Ogburn; the second in JiangWang,
NeymanJackknife, ParkWager, UganderYin and Leung2022; the third in ParkWager, JiaKallusYu,
WangSamiiChangAronow and UganderYin; the fourth in Results/Hajek, DifferencesInNeighbors,
FaridaniLeung and LiWager; the fifth in Core/Model, DengYuanTriggering and
PapadogeorgouSongImbensMealli.
-/

@[expose] public section

open scoped BigOperators
open Causalean.Experimentation.DesignBased

namespace ExperimentLib.Statistics.DesignBased

variable {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω)

/-- [Expectations agree](goal) when [the integrands agree wherever the design puts
mass](hyp:h). -/
theorem E_congr_supp {X Y : Ω → ℝ} (h : ∀ ω, D.p ω ≠ 0 → X ω = Y ω) : D.E X = D.E Y := by
  unfold FiniteDesign.E
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hω : D.p ω = 0
  · simp [hω]
  · rw [h ω hω]

/-- **Markov's inequality on the second moment.** For [a threshold `ε > 0`](hyp:hε),
[`P(|X| ≥ ε) ≤ E[X²]/ε²`](goal). -/
theorem Pr_le_E_sq (X : Ω → ℝ) {ε : ℝ} (hε : 0 < ε) :
    D.Pr (fun z => ε ≤ |X z|) ≤ D.E (fun z => X z ^ 2) / ε ^ 2 := by
  rw [le_div_iff₀ (by positivity)]
  unfold FiniteDesign.Pr
  rw [← D.E_mul_const]
  refine FiniteDesign.E_mono D fun z => ?_
  unfold FiniteDesign.ind
  split_ifs with h
  · have : ε ^ 2 ≤ X z ^ 2 := by
      rw [← sq_abs (X z)]
      exact pow_le_pow_left₀ hε.le h 2
    linarith
  · simp only [zero_mul]
    positivity

/-- [`|E X| ≤ E Y`](goal) when [`|X| ≤ Y` pointwise](hyp:h); from Causalean's
`abs_E_le_E_abs` and `E_mono`. -/
theorem abs_E_le_E {X Y : Ω → ℝ} (h : ∀ ω, |X ω| ≤ Y ω) : |D.E X| ≤ D.E Y :=
  (D.abs_E_le_E_abs X).trans (D.E_mono h)

/-- [A random variable bounded by `b` in absolute value](hyp:h) has [variance at most
`b²`](goal). -/
theorem Var_le_sq_of_abs_le (X : Ω → ℝ) (b : ℝ) (h : ∀ ω, |X ω| ≤ b) : D.Var X ≤ b ^ 2 := by
  rw [FiniteDesign.Var_eq]
  have h1 : D.E (fun ω => X ω ^ 2) ≤ D.E (fun _ => b ^ 2) :=
    D.E_mono fun ω => by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h ω) 2
  rw [FiniteDesign.E_const] at h1
  nlinarith [sq_nonneg (D.E X)]

/-- [`Var X ≤ E (X − c)²`](goal) for [any constant `c`](hyp:c): Causalean's `var_le_mse`. -/
theorem Var_le_E_sq_sub (X : Ω → ℝ) (c : ℝ) : D.Var X ≤ D.E (fun ω => (X ω - c) ^ 2) :=
  D.var_le_mse X c

/-- [`Var X ≤ E X²`](goal). -/
theorem Var_le_E_sq (X : Ω → ℝ) : D.Var X ≤ D.E (fun ω => X ω ^ 2) := by
  simpa using Var_le_E_sq_sub D X 0

/-- **Cauchy-Schwarz for two weighted statistics:**
[`Var(aX + bY) ≤ (|a| √Var X + |b| √Var Y)²`](goal). -/
theorem Var_linear_le_sq (a b : ℝ) (X Y : Ω → ℝ) :
    D.Var (fun ω => a * X ω + b * Y ω)
      ≤ (|a| * Real.sqrt (D.Var X) + |b| * Real.sqrt (D.Var Y)) ^ 2 := by
  let _ : MeasurableSpace Ω := ⊤
  have _ : MeasurableSingletonClass Ω := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have hX : 0 ≤ D.Var X := D.E_nonneg fun _ => sq_nonneg _
  have hY : 0 ≤ D.Var Y := D.E_nonneg fun _ => sq_nonneg _
  have hcov := D.abs_Cov_le X Y
  have hvar : D.Var (fun ω => a * X ω + b * Y ω)
      = a ^ 2 * D.Var X + b ^ 2 * D.Var Y + 2 * a * b * D.Cov X Y := by
    rw [D.Var_congr (fun ω => show a * X ω + b * Y ω = a * X ω - (-b) * Y ω by ring),
      FiniteDesign.Var_sub, FiniteDesign.Var_const_mul, FiniteDesign.Var_const_mul,
      FiniteDesign.Cov_const_mul_left, FiniteDesign.Cov_const_mul_right]
    ring
  rw [hvar]
  have h1 : 2 * a * b * D.Cov X Y ≤
      2 * |a| * |b| * (Real.sqrt (D.Var X) * Real.sqrt (D.Var Y)) := by
    calc 2 * a * b * D.Cov X Y ≤ |2 * a * b * D.Cov X Y| := le_abs_self _
      _ = 2 * |a| * |b| * |D.Cov X Y| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ _ := mul_le_mul_of_nonneg_left hcov (by positivity)
  have h2 : (|a| * Real.sqrt (D.Var X) + |b| * Real.sqrt (D.Var Y)) ^ 2
      = a ^ 2 * D.Var X + b ^ 2 * D.Var Y
        + 2 * |a| * |b| * (Real.sqrt (D.Var X) * Real.sqrt (D.Var Y)) := by
    rw [add_sq, mul_pow, mul_pow, sq_abs, sq_abs, Real.sq_sqrt hX, Real.sq_sqrt hY]
    ring
  rw [h2]; linarith

/-- [`Var(aX + bY) ≤ 2a² Var X + 2b² Var Y`](goal). -/
theorem Var_linear_le (a b : ℝ) (X Y : Ω → ℝ) :
    D.Var (fun ω => a * X ω + b * Y ω) ≤ 2 * a ^ 2 * D.Var X + 2 * b ^ 2 * D.Var Y := by
  have hX : 0 ≤ D.Var X := D.E_nonneg fun _ => sq_nonneg _
  have hY : 0 ≤ D.Var Y := D.E_nonneg fun _ => sq_nonneg _
  refine (Var_linear_le_sq D a b X Y).trans ?_
  have e1 : (|a| * Real.sqrt (D.Var X)) ^ 2 = a ^ 2 * D.Var X := by
    rw [mul_pow, sq_abs, Real.sq_sqrt hX]
  have e2 : (|b| * Real.sqrt (D.Var Y)) ^ 2 = b ^ 2 * D.Var Y := by
    rw [mul_pow, sq_abs, Real.sq_sqrt hY]
  nlinarith [sq_nonneg (|a| * Real.sqrt (D.Var X) - |b| * Real.sqrt (D.Var Y))]

/-- [`Var(X + Y) ≤ 2 Var X + 2 Var Y`](goal). -/
theorem Var_add_le (X Y : Ω → ℝ) :
    D.Var (fun ω => X ω + Y ω) ≤ 2 * D.Var X + 2 * D.Var Y := by
  have h := Var_linear_le D 1 1 X Y
  simp only [one_mul, one_pow, mul_one] at h
  exact h

/-- [`Var(X − Y) ≤ 2 Var X + 2 Var Y`](goal). -/
theorem Var_sub_le (X Y : Ω → ℝ) :
    D.Var (fun ω => X ω - Y ω) ≤ 2 * D.Var X + 2 * D.Var Y := by
  rw [D.Var_congr (fun ω => show X ω - Y ω = 1 * X ω + (-1) * Y ω by ring)]
  refine (Var_linear_le D 1 (-1) X Y).trans (le_of_eq ?_)
  ring

/-- [A statistic that takes different values at two assignments of positive
probability](hyp:h₀,h₁,hne) has [positive variance](goal). -/
theorem Var_pos_of_ne (X : Ω → ℝ) {z₀ z₁ : Ω} (h₀ : 0 < D.p z₀) (h₁ : 0 < D.p z₁)
    (hne : X z₀ ≠ X z₁) : 0 < D.Var X := by
  classical
  unfold FiniteDesign.Var FiniteDesign.E
  have hnn : ∀ z, 0 ≤ D.p z * (X z - ∑ z', D.p z' * X z') ^ 2 :=
    fun z => mul_nonneg (D.p_nonneg z) (sq_nonneg _)
  by_cases h : X z₀ = ∑ z', D.p z' * X z'
  · have hne' : X z₁ - ∑ z', D.p z' * X z' ≠ 0 := by
      intro h'; exact hne (by linarith)
    exact lt_of_lt_of_le (mul_pos h₁ (pow_pos (abs_pos.2 hne') 2 |>.trans_eq (sq_abs _)))
      (Finset.single_le_sum (fun z _ => hnn z) (Finset.mem_univ z₁))
  · have hne' : X z₀ - ∑ z', D.p z' * X z' ≠ 0 := sub_ne_zero.2 h
    exact lt_of_lt_of_le (mul_pos h₀ (pow_pos (abs_pos.2 hne') 2 |>.trans_eq (sq_abs _)))
      (Finset.single_le_sum (fun z _ => hnn z) (Finset.mem_univ z₀))

end ExperimentLib.Statistics.DesignBased


/-! ### Deprecated names from the former `Foundations/` folder -/

namespace ExperimentLib.Foundations.DesignBased

@[deprecated (since := "2026-12-13")]
alias E_congr_supp := ExperimentLib.Statistics.DesignBased.E_congr_supp
@[deprecated (since := "2026-12-13")]
alias abs_E_le_E := ExperimentLib.Statistics.DesignBased.abs_E_le_E
@[deprecated (since := "2026-12-13")]
alias Var_le_sq_of_abs_le := ExperimentLib.Statistics.DesignBased.Var_le_sq_of_abs_le
@[deprecated (since := "2026-12-13")]
alias Var_le_E_sq_sub := ExperimentLib.Statistics.DesignBased.Var_le_E_sq_sub
@[deprecated (since := "2026-12-13")]
alias Var_le_E_sq := ExperimentLib.Statistics.DesignBased.Var_le_E_sq
@[deprecated (since := "2026-12-13")]
alias Var_linear_le_sq := ExperimentLib.Statistics.DesignBased.Var_linear_le_sq
@[deprecated (since := "2026-12-13")]
alias Var_linear_le := ExperimentLib.Statistics.DesignBased.Var_linear_le
@[deprecated (since := "2026-12-13")]
alias Var_add_le := ExperimentLib.Statistics.DesignBased.Var_add_le
@[deprecated (since := "2026-12-13")]
alias Var_sub_le := ExperimentLib.Statistics.DesignBased.Var_sub_le

end ExperimentLib.Foundations.DesignBased
