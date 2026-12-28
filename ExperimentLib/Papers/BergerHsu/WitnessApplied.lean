/-
Satisfiability witness for Berger & Hsu (1996), Theorem 2, that applies
`isSize_iut_of_tendsto` to a concrete model with every hypothesis discharged.

The parameter space is a point, the data are a fair coin, and the single test rejects on heads,
so it has size `1/2`; the constant sequence attains the limit `1/2`.

`theorem_2_two_tests` has two tests, so the hypotheses on the other tests are not empty: the TOST of
`(−1, 1)` with critical value `0`, for a pivot `Z = ±1` with probability `1/2` each and `W = 1`,
along `δ = −1`, `σ = 1/(l + 1)`.
-/
module

public import ExperimentLib.Papers.BergerHsu.TOST

@[expose] public section

open MeasureTheory Filter
open scoped Topology
open ExperimentLib.Statistics.Testing ExperimentLib.Probability

namespace ExperimentLib
namespace BergerHsu
namespace WitnessApplied

/-- **Theorem 2 on a fair coin.** One test, rejecting on heads, of the null `Θ = {()}`: it is
size `1/2`, so the intersection–union test is size `1/2`. -/
theorem theorem_2_model :
    IsSize (fun _ : Unit => fairCoin) (⋃ _ : Unit, Set.univ) (⋂ _ : Unit, {true})
      (1 / 2 : ℝ) := by
  have hsize : IsSize (fun _ : Unit => fairCoin) (Set.univ : Set Unit) {true} (1 / 2 : ℝ) := by
    unfold IsSize
    rw [Set.image_univ, Set.range_const, fairCoin_real_singleton]
    exact isLUB_singleton
  exact isSize_iut_of_tendsto (P := fun _ : Unit => fairCoin) (fun _ : Unit => Set.univ)
    (fun _ : Unit => ({true} : Set Bool)) (fun _ => MeasurableSet.singleton true) ()
    hsize (fun j hj => absurd (Subsingleton.elim j ()) hj) (fun _ => ())
    (fun _ => Set.mem_univ _) (by simp only [fairCoin_real_singleton]; exact tendsto_const_nhds)
    (fun j hj => absurd (Subsingleton.elim j ()) hj)

/-- The two-point pivot `±1`. -/
def signPivot (_ : Unit) (b : Bool) : ℝ := if b then 1 else -1

/-- The constant scale `W = 1`. -/
def unitScale (_ : Unit) (_ : Bool) : ℝ := 1

lemma sign_lower : fairCoin.real {b | 0 < signPivot () b / unitScale () b} = 1 / 2 := by
  have : {b | 0 < signPivot () b / unitScale () b} = {true} := by
    ext b; cases b <;> simp [signPivot, unitScale]
  rw [this, fairCoin_real_singleton]

lemma sign_upper : fairCoin.real {b | signPivot () b / unitScale () b < -0} = 1 / 2 := by
  have : {b | signPivot () b / unitScale () b < -0} = {false} := by
    ext b; cases b <;> simp [signPivot, unitScale]
  rw [this, fairCoin_real_singleton]

/-- **Theorem 2 on a two-test example.** The TOST of `(−1, 1)` in the model `D = δ + σZ`,
`SE = σ`, with `Z = ±1` a fair sign and critical value `0`: each one-sided test has size `1/2`. At
`δ = −1` and `σ = 1/(l + 1)` the lower test rejects with probability `1/2` and the upper test with
probability tending to `1`, so the intersection–union test has size `1/2`. -/
theorem theorem_2_two_tests :
    IsSize (tostLaw fairCoin signPivot unitScale) (⋃ i, tostNulls (fun _ => -1) (fun _ => 1) i)
      (⋂ i, tostTests (fun _ => -1) (fun _ => 1) (fun _ => 0) (fun _ => 0) i) (1 / 2 : ℝ) := by
  have hZ : ∀ j, Measurable (signPivot j) := fun _ => measurable_of_finite _
  have hW : ∀ j, Measurable (unitScale j) := fun _ => measurable_const
  have hWpos : ∀ j b, 0 < unitScale j b := fun _ _ => one_pos
  have hmem : ∀ l : ℕ, ((fun _ => -1, fun _ => sigmaSeq l) : (Unit → ℝ) × (Unit → ℝ)) ∈
      tostNulls (fun _ => -1) (fun _ => 1) ((), false) :=
    fun l => ⟨fun _ => sigmaSeq_pos l, le_rfl⟩
  have hlim : Tendsto (fun l : ℕ => (tostLaw fairCoin signPivot unitScale
      (fun _ => -1, fun _ => sigmaSeq l)).real
      (tostTests (fun _ => -1) (fun _ => 1) (fun _ => 0) (fun _ => 0) ((), false))) atTop
      (𝓝 (1 / 2)) :=
    tendsto_const_nhds.congr fun l => by
      rw [← sign_lower]
      exact (lower_eq hZ hW hWpos (fun _ => -1) (fun _ => 0) ()
        (θ := (fun _ => -1, fun _ => sigmaSeq l)) (sigmaSeq_pos l) rfl).symm
  have hlevL : IsLevel (tostLaw fairCoin signPivot unitScale)
      (tostNulls (fun _ => -1) (fun _ => 1) ((), false))
      (tostTests (fun _ => -1) (fun _ => 1) (fun _ => 0) (fun _ => 0) ((), false)) (1 / 2) := by
    rintro θ ⟨hσ, hδ⟩
    exact (lower_le hZ hW hWpos (fun _ => -1) (fun _ => 0) () (hσ ()) hδ).trans_eq sign_lower
  refine isSize_iut_of_tendsto _ _ (measurableSet_tostTests _ _ _ _) ((), false)
    (hlevL.isSize_of_tendsto _ hmem hlim) ?_ _ hmem hlim ?_
  · rintro ⟨⟨⟩, _ | _⟩ hne θ ⟨hσ, hδ⟩
    · exact absurd rfl hne
    · exact (upper_le hZ hW hWpos (fun _ => 1) (fun _ => 0) () (hσ ()) hδ).trans_eq sign_upper
  · rintro ⟨⟨⟩, _ | _⟩ hne
    · exact absurd rfl hne
    · exact upper_tendsto_one hZ hW hWpos (fun _ => 1) (fun _ => 0) () (fun _ => -1)
        (by norm_num)

end WitnessApplied
end BergerHsu
end ExperimentLib
