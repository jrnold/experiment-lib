module

public import ExperimentLib.Papers.YuZhaoLiu.Unbiased

/-!
# Standard cross-fitting is biased under interference (Section 2.2)

Yu, Zhao, and Liu (2026), Section 2.2: "Under neighborhood interference, however, treatment
assignments determining the weights `{ω_{*,i}}_{i ∈ I_k}` may also affect outcomes in `I_kᶜ`,
so out-of-sample prediction alone no longer guarantees unbiasedness."

Two units, unit `0`'s treatment affects unit `1` (`0 ∈ N_{1,in}`), `Y₀ ≡ 0`, `Y₁ = Z₀`,
Bernoulli(1/2) assignment, the split `I₀ = {0}`, `I₁ = {1}`, standard cross-fitting
`T_k = I_kᶜ`, and the fit `f̂_k ≡ ∑_{i ∈ T_k} Yᵢ`. The direct-effect estimator has mean
`τ_dir − 1/2`.

## Main results

* `standard_crossfit_biased`: the example satisfies Assumption 1 and uses only training data,
  yet `E(τ̂_dir^adj) = τ_dir − 1/2`.
-/

@[expose] public section

open scoped BigOperators
open Finset Causalean.Experimentation.DesignBased ExperimentLib.Statistics.DesignBased

namespace ExperimentLib.YuZhaoLiu.Counterexample

/-- The network: unit `0` is the in-neighbor of unit `1`. -/
def net : InNbhd (Fin 2) := ⟨fun i => if i = 1 then {0} else ∅, by decide⟩

/-- The outcomes: `Y₀ ≡ 0`, `Y₁ = Z₀`. -/
def yEx : Fin 2 → (Fin 2 → Bool) → ℝ := fun i z => if i = 1 ∧ z 0 = true then 1 else 0

/-- The split `I₀ = {0}`, `I₁ = {1}`. -/
def s0 : Fin 2 → Fin 2 := id

/-- Standard cross-fitting: `T_k = I_kᶜ`. -/
def trainStd : (Fin 2 → Fin 2) → Fin 2 → Finset (Fin 2) := fun s k => univ \ fold s k

/-- The fit: the sum of the training outcomes. -/
noncomputable def fhatEx : (Fin 2 → Fin 2) → Fin 2 → (Fin 2 → Bool) → Unit → ℝ :=
  fun s k z _ => ∑ i ∈ trainStd s k, yEx i z

/-- Bernoulli(1/2). -/
noncomputable abbrev Dex : FiniteDesign (Fin 2 → Bool) :=
  bernUniform (Fin 2) (1 / 2) (by norm_num) (by norm_num)

/-- The example's outcomes satisfy Assumption 1. -/
theorem nia_yEx : NIA net yEx := by
  intro i z z' _ hN
  fin_cases i
  · simp [yEx]
  · have : z 0 = z' 0 := hN 0 (by simp [net])
    simp [yEx, this]

/-- The example's fit uses only training outcomes. -/
theorem uses_fhatEx : UsesTrainingData net yEx trainStd fhatEx := by
  intro s k z z' hy _
  funext a
  exact sum_congr rfl fun i hi => hy i hi

/-- A function of one assignment has the Bernoulli(1/2) mean. -/
theorem Dex_E_eval (j : Fin 2) (f : Bool → ℝ) :
    Dex.E (fun z => f (z j)) = 1 / 2 * f true + (1 - 1 / 2) * f false :=
  bernUniform_E_eval _ _ _ j f

/-- `P(Z_j = 1) = 1/2`. -/
theorem Pr_true (j : Fin 2) : Dex.Pr (fun z => z j = true) = 1 / 2 := by
  exact (Dex_E_eval j (fun b : Bool => if b = true then (1 : ℝ) else 0)).trans (by norm_num)

/-- `P(Z_j = 0) = 1/2`. -/
theorem Pr_false (j : Fin 2) : Dex.Pr (fun z => z j = false) = 1 / 2 := by
  exact (Dex_E_eval j (fun b : Bool => if b = false then (1 : ℝ) else 0)).trans (by norm_num)

/-- The unit-0 term `ψ₀ · f̂₀` as a function of `Z₀`. -/
noncomputable def g0 (b : Bool) : ℝ :=
  ((if b then 1 else 0) / (1 / 2) - (if b then 0 else 1) / (1 / 2)) * (if b then (1 : ℝ) else 0)

/-- **Section 2.2.** In the example, which satisfies [Assumption 1](goal) and whose fit uses
only training data, standard cross-fitting under Bernoulli(1/2) randomization and a split
independent of `Z` has [mean `τ_dir − 1/2`](goal), so it is biased. -/
theorem standard_crossfit_biased :
    NIA net yEx ∧ UsesTrainingData net yEx trainStd fhatEx ∧
      jointE (pointDesign s0) Dex (adjEst net Dex yEx (fun _ => ()) fhatEx .dir)
        = tau net Dex yEx .dir - 1 / 2 := by
  refine ⟨nia_yEx, uses_fhatEx, ?_⟩
  have hpos : Positivity net Dex .dir := fun i => by
    rw [Pr_true, Pr_false]; norm_num
  unfold jointE
  rw [E_pointDesign, E_adjEst net Dex fhatEx yEx _ .dir nia_yEx hpos s0]
  congr 1
  have h0 : ∀ z : Fin 2 → Bool, omega net Dex .dir 0 z * fhatEx s0 (s0 0) z ()
      = g0 (z 0) := by
    intro z
    simp only [omega, dirTerm, Pr_true, Pr_false, fhatEx, trainStd, s0, id]
    rw [show univ \ fold (id : Fin 2 → Fin 2) 0 = {1} by decide, sum_singleton]
    cases h : z 0 <;> simp [yEx, g0, h]
  have h1 : ∀ z : Fin 2 → Bool, omega net Dex .dir 1 z * fhatEx s0 (s0 1) z () = 0 := by
    intro z
    simp only [fhatEx, trainStd, s0, id]
    rw [show univ \ fold (id : Fin 2 → Fin 2) 1 = {0} by decide, sum_singleton]
    simp [yEx]
  rw [Fin.sum_univ_two, FiniteDesign.E_congr _ h0, FiniteDesign.E_congr _ h1,
    Dex_E_eval, FiniteDesign.E_const]
  norm_num [g0]

end ExperimentLib.YuZhaoLiu.Counterexample
