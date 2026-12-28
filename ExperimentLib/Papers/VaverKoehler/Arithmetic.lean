module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

/-!
# Vaver and Koehler (2011): the click example

Section 4 and footnote 2 of [vaver2011]: a return on ad spend of `1/3` click per dollar is a cost
per incremental click (CPIC) of `$3`; the reported cost per click (CPC) of `$2.40`
underestimates it by `20%`; and the fraction of paid clicks that are incremental is
`IAC = CPC / CPIC = 80%`.

## References

* [vaver2011]
-/

@[expose] public section

namespace ExperimentLib.VaverKoehler

/-- Section 4: one third of an incremental click per dollar is a CPIC of `$3`. -/
theorem section4_cpic : (1 : ℝ) / (1 / 3) = 3 := by norm_num

/-- Section 4: a CPC of `$2.40` underestimates a CPIC of `$3` by `20%`. -/
theorem section4_underestimate : ((3 : ℝ) - 2.40) / 3 = 0.2 := by norm_num

/-- Footnote 2: for spend `S`, paid clicks `S / CPC` and incremental clicks `S / CPIC`, the
fraction of paid clicks that are incremental is `CPC / CPIC`. -/
theorem footnote2_iac_eq (S cpc cpic : ℝ) (hS : S ≠ 0) (hcpc : cpc ≠ 0) :
    (S / cpic) / (S / cpc) = cpc / cpic := by
  rcases eq_or_ne cpic 0 with h | h
  · simp [h]
  · field_simp

/-- Footnote 2: `IAC = CPC / CPIC = 2.40 / 3 = 80%`. -/
theorem footnote2_iac : (2.40 : ℝ) / 3 = 0.8 := by norm_num

end ExperimentLib.VaverKoehler
