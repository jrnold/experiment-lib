/-
Li & Wager (arXiv:2007.13302v6), probabilistic tools for the design-based proofs.

Independence of a coordinate from a statistic that ignores it (`lw_E_coin_mul_indep`) and the
expectation bound `lw_E_abs_le_sqrt`. Monotonicity and `|E X| ≤ E Y` come from Causalean `E_mono`
and `Statistics.DesignBased.abs_E_le_E`. Efron–Stein with flip bounds (`lw_var_le_sum_flip`) and
`abs_treatInd_sub_le` are in `Statistics/DesignBased/FlipBounds.lean` (Park & Wager use them too).
-/
module

public import ExperimentLib.Statistics.DesignBased.Variance
public import ExperimentLib.Papers.LiWager.Setting
public import ExperimentLib.Statistics.DesignBased.FlipBounds
public import Causalean.Experimentation.DesignBased.ProductBlock

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased
open Causalean.Experimentation.UnknownInterference (htEst htSummand)

namespace ExperimentLib

variable {U : Type*} [Fintype U] [DecidableEq U]

/-! ### Expectation bounds -/


/-! ### Tools -/

section Tools

variable {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω)

omit [Fintype U] [DecidableEq U] in
/-- `E|X| ≤ √(E X²)`. -/
lemma lw_E_abs_le_sqrt (X : Ω → ℝ) :
    D.E (fun ω => |X ω|) ≤ Real.sqrt (D.E (fun ω => X ω ^ 2)) := by
  have hv : 0 ≤ D.Var (fun ω => |X ω|) := D.E_nonneg fun _ => sq_nonneg _
  rw [FiniteDesign.Var_eq] at hv
  simp only [sq_abs] at hv
  have h0 : 0 ≤ D.E (fun ω => |X ω|) := D.E_nonneg fun _ => abs_nonneg _
  calc D.E (fun ω => |X ω|) = Real.sqrt (D.E (fun ω => |X ω|) ^ 2) := (Real.sqrt_sq h0).symm
    _ ≤ _ := Real.sqrt_le_sqrt (by linarith)

end Tools

section Bern

variable (π : ℝ) (h0 : 0 ≤ π) (h1 : π ≤ 1)

/-- **Coordinate `i` is independent of a statistic that ignores it.** Under Bernoulli(`π`),
`E[g(Wᵢ) h(W)] = E[g(Wᵢ)] E[h(W)]` when `h` does not depend on `Wᵢ`. -/
lemma lw_E_coin_mul_indep (i : U) (g : Bool → ℝ) (h : (U → Bool) → ℝ)
    (hh : ∀ z z' : U → Bool, (∀ k, k ≠ i → z k = z' k) → h z = h z') :
    (bernC π h0 h1).E (fun z => g (z i) * h z)
      = (π * g true + (1 - π) * g false) * (bernC π h0 h1).E h := by
  have hb := FiniteDesign.E_prod_block_mul (fun _ : U => coinDesign π h0 h1) {i}
    (fun w => g (w i)) h (fun w w' hw => by rw [hw i (Finset.mem_singleton_self i)])
    (fun w w' hw => hh w w' fun k hk => hw k (by simpa using hk))
  refine hb.trans ?_
  rw [← E_coin_fun π h0 h1 i g]
  rfl

end Bern

omit [Fintype U] [DecidableEq U] in
lemma treatInd_congr {z z' : U → Bool} {k : U} (h : z k = z' k) :
    treatInd k z = treatInd k z' := by
  simp [treatInd, h]

omit [Fintype U] in
lemma fracTreated_congr (G : Graph U) {z z' : U → Bool} (i : U) (h : ∀ k ∈ G.N i, z k = z' k) :
    fracTreated G z i = fracTreated G z' i := by
  unfold fracTreated numTreatedNbrs
  rw [Finset.sum_congr rfl fun k hk => treatInd_congr (h k hk)]

omit [Fintype U] in
lemma fracTreated_congr_of_not_mem (G : Graph U) {z z' : U → Bool} {i : U} (j : U)
    (h : ∀ k, k ≠ i → z k = z' k) (hi : i ∉ G.N j) :
    fracTreated G z j = fracTreated G z' j :=
  fracTreated_congr G j fun k hk => h k fun hki => hi (hki ▸ hk)

end ExperimentLib
