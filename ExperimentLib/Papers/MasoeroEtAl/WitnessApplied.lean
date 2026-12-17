module

public import ExperimentLib.Papers.MasoeroEtAl.Witness

/-!
# Satisfiability witnesses that apply the theorems

Each theorem applied to the models of `Witness.lean`, with every hypothesis discharged. The
outcome tables `y` (and the contrast `β`) stay arbitrary; the design is concrete.

* The `4 × 4` SMRD with `I_T = J_T = 2` (`Witness.interior_four`), where every type has two
  buyers and two sellers (`Witness.counts_four`): Lemmas 4.1 and A.7, Theorems 4.2, A.9, 4.4
  and 4.5, and Lemma A.18.
* A complete randomization of `2` of `4` units (`Witness.cnt_four`): Lemma A.10.
* The unbalanced `5 × 5` SMRD with `I_T = 2`, `J_T = 3` (`Witness.interior_five_unbalanced`):
  Lemma A.8.
* A `2 × 3` table (`Witness.card_ne`): Lemma A.14.
-/

@[expose] public section

namespace ExperimentLib.MasoeroEtAl.WitnessApplied

open ExperimentLib.MasoeroEtAl Witness Causalean.Experimentation.TwoStageInterference

/-! ### The `4 × 4` SMRD -/

/-- Lemma 4.1 in the `4 × 4` SMRD. -/
theorem E_ybarHat_four (y : Ty → Fin 4 → Fin 4 → ℝ) (γ : Ty) :
    (smrd 2 2 interior_four.hI interior_four.hJ).E (ybarHat 2 2 y γ) = mu (y γ) :=
  E_ybarHat interior_four y γ

/-- Theorem 4.2 in the `4 × 4` SMRD. -/
theorem E_tauHat_four (β : Ty → ℝ) (y : Ty → Fin 4 → Fin 4 → ℝ) :
    (smrd 2 2 interior_four.hI interior_four.hJ).E (tauHat 2 2 β y) = tau β y :=
  E_tauHat interior_four β y

/-- Theorem A.9 in the `4 × 4` SMRD. -/
theorem Cov_ybarHat_four (y : Ty → Fin 4 → Fin 4 → ℝ) (γ γ' : Ty) :
    (smrd 2 2 interior_four.hI interior_four.hJ).Cov (ybarHat 2 2 y γ) (ybarHat 2 2 y γ') =
      nuB (Fin 4) 2 γ γ' * zetaB (y γ) (y γ') + nuS (Fin 4) 2 γ γ' * zetaS (y γ) (y γ') +
        2 * nuB (Fin 4) 2 γ γ' * nuS (Fin 4) 2 γ γ' * zetaBS (y γ) (y γ') :=
  Cov_ybarHat interior_four y γ γ'

/-- Lemma A.7 in the `4 × 4` SMRD. -/
theorem Var_ybarHat_four (y : Ty → Fin 4 → Fin 4 → ℝ) (γ : Ty) :
    (smrd 2 2 interior_four.hI interior_four.hJ).Var (ybarHat 2 2 y γ) =
      alphaB (Fin 4) 2 γ * sigB (y γ) + alphaS (Fin 4) 2 γ * sigS (y γ) +
        alphaB (Fin 4) 2 γ * alphaS (Fin 4) 2 γ * sigBS (y γ) :=
  Var_ybarHat interior_four y γ

/-- Theorem 4.4 in the `4 × 4` SMRD, where `I_γ, J_γ ≥ 2` for every type. -/
theorem E_sigmaHat_four (y : Ty → Fin 4 → Fin 4 → ℝ) (γ : Ty) :
    (smrd 2 2 interior_four.hI interior_four.hJ).E (sigmaHat 2 2 y γ) =
      (smrd 2 2 interior_four.hI interior_four.hJ).Var (ybarHat 2 2 y γ) :=
  E_sigmaHat interior_four y γ (counts_four γ).1 (counts_four γ).2

/-- Theorem 4.5 in the `4 × 4` SMRD. -/
theorem thm_4_5_four (y : Ty → Fin 4 → Fin 4 → ℝ) (γ γ' : Ty) :
    (smrd 2 2 interior_four.hI interior_four.hJ).Var
        (fun w => ybarHat 2 2 y γ w - ybarHat 2 2 y γ' w) ≤
      (smrd 2 2 interior_four.hI interior_four.hJ).E (vHi 2 2 y γ γ') :=
  thm_4_5 interior_four y γ γ' (counts_four γ).1 (counts_four γ).2 (counts_four γ').1
    (counts_four γ').2

/-- Lemma A.18 repaired, in the `4 × 4` SMRD. -/
theorem E_l1Hat_ge_four (β : Ty → ℝ) (y : Ty → Fin 4 → Fin 4 → ℝ) :
    (smrd 2 2 interior_four.hI interior_four.hJ).Var (tauHat 2 2 β y) ≤
      (smrd 2 2 interior_four.hI interior_four.hJ).E
        (fun w => l1Hat β (fun γ => sigmaHat 2 2 y γ w)) :=
  E_l1Hat_ge interior_four (fun γ => (counts_four γ).1) (fun γ => (counts_four γ).2) β y

/-! ### Complete randomization of `2` of `4` units -/

/-- Lemma A.10 for the treated arm of a complete randomization of `2` of `4` units. -/
theorem lemma_A_10_unbiased_four (y : Fin 4 → ℝ) :
    (crdOn 2 (by simp)).E (fun z =>
      ((Fintype.card (Fin 4) : ℝ) - cnt (Fintype.card (Fin 4)) 2 true) /
        ((cnt (Fintype.card (Fin 4)) 2 true - 1) * Fintype.card (Fin 4)) *
          srsVar 2 true y z) =
      (crdOn 2 (by simp)).Var (srsMean 2 true y) :=
  lemma_A_10_unbiased 2 (by simp) true (cnt_four true) (by simp) y

/-! ### The unbalanced `5 × 5` SMRD -/

/-- Lemma A.8 (in its correct form, Theorem A.9) in the unbalanced `5 × 5` SMRD. -/
theorem Cov_ybarHat_five (y : Ty → Fin 5 → Fin 5 → ℝ) (γ γ' : Ty) :
    (smrd 2 3 interior_five_unbalanced.1.hI interior_five_unbalanced.1.hJ).Cov
        (ybarHat 2 3 y γ) (ybarHat 2 3 y γ') =
      nuB (Fin 5) 2 γ γ' * zetaB (y γ) (y γ') + nuS (Fin 5) 3 γ γ' * zetaS (y γ) (y γ') +
        2 * nuB (Fin 5) 2 γ γ' * nuS (Fin 5) 3 γ γ' * zetaBS (y γ) (y γ') :=
  Cov_ybarHat interior_five_unbalanced.1 y γ γ'

/-- Lemma A.8's `(is, cc)` entry as printed fails in the unbalanced `5 × 5` SMRD. -/
theorem lemma_A_8_is_cc_printed_false_five :
    let y : Ty → Fin 5 → Fin 5 → ℝ := fun _ => rowTable 0
    (smrd 2 3 interior_five_unbalanced.1.hI interior_five_unbalanced.1.hJ).Cov
        (ybarHat 2 3 y .is) (ybarHat 2 3 y .cc) ≠
      printedCovA8IsCc 2 (y .is) (y .cc) :=
  lemma_A_8_is_cc_printed_false interior_five_unbalanced.1 interior_five_unbalanced.2 0

/-! ### A `2 × 3` table -/

/-- Lemma A.14 (corrected) for a `2 × 3` table. -/
theorem lemma_A_14_two_three (x : Fin 2 → Fin 3 → ℝ) :
    ∑ i, ∑ j, (x i j - mu x) ^ 2 =
      Fintype.card (Fin 3) * ∑ i, dB x i ^ 2 + Fintype.card (Fin 2) * ∑ j, dS x j ^ 2 +
        ∑ i, ∑ j, dBS x i j ^ 2 :=
  lemma_A_14 (by simp) (by simp) x

end ExperimentLib.MasoeroEtAl.WitnessApplied
