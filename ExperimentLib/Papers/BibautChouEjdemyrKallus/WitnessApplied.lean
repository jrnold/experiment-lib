/-
Satisfiability witnesses for Bibaut, Chou, Ejdemyr & Kallus (arXiv:2402.17637v2): each applies a
theorem to a concrete instance, so all its hypotheses hold at once.

* Section 3.1 (`theta1_eq_beta`, `theta2_eq_beta`, `surrogate_index`): two fair-coin experiments
  with first-stage effects 0 and 1 and no direct effects.
* Section 3.2 (`mediated_ate`): three with first-stage effects `(0, 1, 2)` and direct effects
  `(1, −2, 1)`, which satisfy centred INSIDE.
* Proposition 1 (`prop1_centred`): `h(s) = s²/2` with effects `(1, 2)`.
* Proposition 2: the exact jackknife expectation on the constant-outcome model with `c = 1`, and
  the repaired bound on the centred constant model `c = 0`, one experiment of two units.
-/
module

public import ExperimentLib.Papers.BibautChouEjdemyrKallus.NPIVModel
public import ExperimentLib.Papers.BibautChouEjdemyrKallus.Estimators
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

open scoped BigOperators
open MeasureTheory Matrix

namespace ExperimentLib.BibautChouEjdemyrKallus.WitnessApplied

/-! ### Section 3 -/

/-- Fair-coin experiments with one secondary metric, `β = 2`, and given effects. -/
noncomputable def coins {K : ℕ} (πS πY : Fin K → ℝ) (t : Fin K) :
    LinExperiment coin (fun _ : Fin 1 => (2 : ℝ)) (fun _ (_ : Fin 1) => 1) 0 :=
  coinExperiment _ _ _ 0 (fun _ => πS t) 0 (πY t)

lemma tauS_coins {K : ℕ} (πS πY : Fin K → ℝ) :
    (fun t => (coins πS πY t).tauS) = fun t _ => πS t := by
  funext t i; exact (coins πS πY t).tauS_eq i

lemma det_two : IsUnit (lamSS fun t => (coins ![0, 1] 0 t).tauS).det := by
  rw [tauS_coins, det_unique]
  simp [lamSS, covK, Fin.sum_univ_two]
  norm_num

lemma det_three : IsUnit (lamSS fun t => (coins ![0, 1, 2] ![1, -2, 1] t).tauS).det := by
  rw [tauS_coins, det_unique]
  simp [lamSS, covK, Fin.sum_univ_three]
  norm_num

/-- §3.1 on two fair-coin experiments with first-stage effects 0 and 1: `θ₁(Λ_K) = β = 2`. -/
theorem theta1_model : theta1 (fun t => (coins ![0, 1] 0 t).tauS)
    (fun t => (coins ![0, 1] 0 t).tauY) = fun _ => 2 :=
  (theta1_eq_beta (coins ![0, 1] 0) (fun _ => rfl) det_two).2.2

/-- §3.1 on the same experiments: `θ₂,Ψ(Λ_K) = β = 2` for `Ψ = I`. -/
theorem theta2_model : IsTheta2 1 (lamMat (fun t => (coins ![0, 1] 0 t).tauS)
    fun t => (coins ![0, 1] 0 t).tauY) fun _ => 2 :=
  ((theta2_eq_beta (coins ![0, 1] 0) (fun _ => rfl) det_two 1).2 _).2 rfl

/-- §3.1's surrogate index on the same experiments, with a new one whose first-stage effect
is 1. -/
theorem surrogate_model :
    let N := coins ![1] 0 0
    ∑ i, (∫ ω, (N.Sdo true ω i - N.Sdo false ω i) ∂coin) * 2 = ∑ i, N.tauS i * 2 :=
  (surrogate_index (coins ![0, 1] 0) (fun _ => rfl) det_two (coins ![1] 0 0) rfl _
    (Or.inr ⟨1, theta2_model⟩)).2.1

/-- §3.2's `S`-mediated ATE on three fair-coin experiments whose direct effects `(1, −2, 1)` are
uncorrelated with the first-stage effects `(0, 1, 2)`, and a new one with first-stage effect 1 and
direct effect 5: the natural indirect effect is `E[S(1) − S(0)]ᵀβ`. -/
theorem mediated_model (a : Bool) :
    let N := coins ![1] ![5] 0
    ∫ ω, (N.Ydo a (N.Sdo true ω) ω - N.Ydo a (N.Sdo false ω) ω) ∂coin
      = ∑ i, (∫ ω, (N.Sdo true ω i - N.Sdo false ω i) ∂coin) * 2 :=
  (mediated_ate (coins ![0, 1, 2] ![1, -2, 1])
    (by funext i; simp [lamSY, covK, coins, coinExperiment, Fin.sum_univ_three];
        norm_num)
    det_three (coins ![1] ![5] 0) a).1

/-! ### Proposition 1 -/

lemma deriv_hQuad : deriv hQuad = id := by
  funext x
  have h := ((hasDerivAt_pow 2 x).div_const 2).deriv
  change deriv (fun y : ℝ => y ^ 2 / 2) x = x
  rw [h]; simp

/-- Proposition 1, repaired, on two fair-coin experiments with `h(s) = s²/2` (`B = 1`), effects
`(1, 2)`, `ε = 2`, and `c = 1/16`. -/
theorem prop1_model :
    let M : ∀ _ : Fin 2, NPIVExperiment coin hQuad := fun t => coinNPIV hQuad 0 (![1, 2] t)
    |theta1 (fun t (_ : Fin 1) => (M t).tauS) (fun t => (M t).tauY) 0
        - covK (fun t => (M t).πS)
            (fun t => (M t).πS * ∫ ω, deriv hQuad ((M t).Sdo false ω) ∂coin)
          / covK (fun t => (M t).πS) fun t => (M t).πS| ≤ 1 * 2 / (1 / 16) := by
  intro M
  refine prop1_centred M ?_ ?_ ?_ (fun _ => ?_) (fun t => ?_) two_pos (by norm_num) ?_
  · unfold hQuad; fun_prop
  · rw [deriv_hQuad]; exact differentiable_id
  · intro x; rw [deriv_hQuad]; simp
  · simp only [M, coinNPIV, NPIVExperiment.Sdo]; exact integrable_const _
  · fin_cases t <;> simp [M, coinNPIV]
  · simp [M, coinNPIV, covK, Fin.sum_univ_two]; norm_num

/-! ### Proposition 2 -/

/-- Proposition 2, exact, on the constant-outcome model `X = Y = 1` with `K = m = 1`. -/
theorem integral_jkHat_model :
    ∫ ω, (constModel 1 1 1).jkHat ω ∂(Measure.dirac ()) = (constModel 1 1 1).LamK
      - (1 / ((1 : ℕ) : ℝ)) * (1 / ((1 : ℕ) : ℝ)) * ∑ t, (constModel 1 1 1).V t
      - (1 / ((1 : ℕ) : ℝ)) * ∑ t, ((constModel 1 1 1).μX t true + (constModel 1 1 1).μX t false)
          * ((constModel 1 1 1).μY t true + (constModel 1 1 1).μY t false)
          / (2 * ((1 : ℕ) : ℝ) - 1) :=
  (constModel 1 1 1).integral_jkHat (by norm_num) (by norm_num)

/-- Proposition 2, repaired, on the centred constant model `X = Y = 0` with `K = m = 1` and
`B = 0`: every hypothesis, including centring, holds. -/
theorem abs_integral_jkHat_sub_le_model :
    |∫ ω, (constModel 1 1 0).jkHat ω ∂(Measure.dirac ()) - (constModel 1 1 0).LamK|
      ≤ 4 * 0 / (((1 : ℕ) : ℝ) * (2 * ((1 : ℕ) : ℝ))) :=
  (constModel 1 1 0).abs_integral_jkHat_sub_le (by norm_num) (by norm_num) (by norm_num)
    (fun _ => by simp [constModel]) 0 (fun _ _ => by simp [constModel])

end ExperimentLib.BibautChouEjdemyrKallus.WitnessApplied
