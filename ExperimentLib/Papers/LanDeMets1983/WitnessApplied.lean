module

public import ExperimentLib.Papers.LanDeMets1983.Basic

/-!
# Lan and DeMets (1983): satisfiability witnesses

Each Section 2 result applied to a concrete instance, with every hypothesis discharged: the
canonical statistics `Z_k` under the null (`stdNormalSeq`), information times `t_k = (k + 1)/2`
(so `t₀ = 1/2` and `t₁ = 1`), the linear spending function `α t` with `α = 1/2`, and, for the
first boundary, the O'Brien–Fleming-type function with `z = 1`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open ExperimentLib.Statistics.Sequential.GroupSequential

namespace ExperimentLib.LanDeMets1983.WitnessApplied

/-- Information times `t_k = (k + 1)/2`. -/
noncomputable def tH (k : ℕ) : ℝ := ((k : ℝ) + 1) / 2

lemma isInfoTimes_tH : IsInfoTimes tH :=
  ⟨by norm_num [tH], fun a b hab => by
    unfold tH; have : (a : ℝ) < b := by exact_mod_cast hab
    linarith⟩

lemma tH_zero : tH 0 = 1 / 2 := by norm_num [tH]

lemma tH_one : tH 1 = 1 := by norm_num [tH]

lemma isSpendingFunction_half : IsSpendingFunction (linearSpending (1 / 2)) (1 / 2) :=
  isSpendingFunction_linearSpending (by norm_num)

/-- Section 2, construction: exact spending at the first look. -/
theorem measureReal_crossBy_ldBoundary_model :
    stdNormalSeq.real {ω | CrossesBy (zStat tH) (ldBoundary (linearSpending (1 / 2)) tH) 0 ω} =
      linearSpending (1 / 2) (tH 0) :=
  measureReal_crossBy_ldBoundary isSpendingFunction_half (by norm_num) isInfoTimes_tH
    (by rw [tH_zero]; norm_num)

/-- Section 2, first boundary, for `z = 1`. -/
theorem obf_first_boundary_model :
    ∃ x : ℝ, ldBoundary (obfSpending 1) tH 0 = x ∧
      cdf (gaussianReal 0 1) x = 2 * cdf (gaussianReal 0 1) (1 / √(tH 0)) - 1 :=
  obf_first_boundary one_pos isInfoTimes_tH (by rw [tH_zero]; norm_num)

/-- Section 2, dependence on past times: the first boundary is the same for `t_k = (k + 1)/2`
and for times that agree at the first look but not later. -/
theorem ldBoundary_congr_model :
    ∀ j ≤ 0, ldBoundary (linearSpending (1 / 2)) tH j =
      ldBoundary (linearSpending (1 / 2)) (fun k => if k = 0 then 1 / 2 else (k : ℝ) + 1) j :=
  ldBoundary_congr fun j hj => by
    obtain rfl : j = 0 := by omega
    simp [tH_zero]

/-- Section 2, general processes: spending a constant `1/4` on the canonical statistics. -/
theorem measureReal_crossBy_spendingBoundary_model (k : ℕ) :
    stdNormalSeq.real {ω | CrossesBy (zStat tH)
      (spendingBoundary stdNormalSeq (zStat tH) (fun _ => (1 / 4 : ℝ))) k ω} = 1 / 4 :=
  measureReal_crossBy_spendingBoundary (measurable_zStat tH)
    (stdNormalSeq_zStat_eq isInfoTimes_tH) monotone_const (by norm_num) (fun _ => by norm_num) k

end ExperimentLib.LanDeMets1983.WitnessApplied
