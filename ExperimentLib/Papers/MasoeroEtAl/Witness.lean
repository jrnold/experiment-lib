module

public import ExperimentLib.Papers.MasoeroEtAl.Appendix

/-!
# Non-vacuity witnesses

The hypotheses of the formalized results are satisfiable: a `4 × 4` SMRD with `I_T = J_T = 2`
has two buyers and two sellers of every type, so every theorem in this folder applies to it.
-/

@[expose] public section

namespace ExperimentLib.MasoeroEtAl.Witness

open ExperimentLib.MasoeroEtAl

/-- [A `4 × 4` SMRD with `I_T = J_T = 2` is interior](goal): `0 < I_T < I`, `0 < J_T < J`. -/
theorem interior_four : Interior (Fin 4) (Fin 4) 2 2 :=
  ⟨by norm_num, by simp, by norm_num, by simp⟩

/-- [In the `4 × 4` SMRD with `I_T = J_T = 2`, every type has two buyers and two
sellers](goal). -/
theorem counts_four (γ : Ty) : 2 ≤ nB (Fin 4) 2 γ ∧ 2 ≤ nS (Fin 4) 2 γ := by
  cases γ <;> norm_num [nB, nS, cnt, Ty.b, Ty.s]

/-- [Both arms of a complete randomization of `2` of `4` units have two units](goal). -/
theorem cnt_four (s : Bool) : 2 ≤ cnt 4 2 s := by
  cases s <;> norm_num [cnt]

/-- [Lemma A.14's counterexample has `I ≠ J`](goal): two buyers and three sellers. -/
theorem card_ne : ((Fintype.card (Fin 2) : ℕ) : ℝ) ≠ Fintype.card (Fin 3) := by
  simp

/-- [A `5 × 5` SMRD with `I_T = 2` has `I_T ≠ I − I_T`](goal), so the `(is, cc)` counterexample
to Lemma A.8 applies to it. -/
theorem interior_five_unbalanced : Interior (Fin 5) (Fin 5) 2 3 ∧ 2 * 2 ≠ Fintype.card (Fin 5) :=
  ⟨⟨by norm_num, by simp, by norm_num, by simp⟩, by simp⟩

/-- [The outcome model of Example 2.5 with unit parameters is locally interfering](goal): a
concrete instance of local interference that is not constant in the assignment. -/
theorem example_2_5_instance :
    LocalInterference (example25Revenue (B := Fin 2) (S := Fin 2) (fun _ _ => 1) 1
      (fun _ => 1) (fun _ => 1)) :=
  example_2_5_localInterference _ _ _ _

end ExperimentLib.MasoeroEtAl.Witness
