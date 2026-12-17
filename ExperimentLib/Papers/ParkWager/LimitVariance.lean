/-
Park & Wager (arXiv:2603.25032v2), §4.2: comparing the limiting variances `V^HT` and `V^HAJ`
(`vHaj_le_vHT_iff`, `vHaj_le_vHT_of_Q_zero`, `vHT_lt_vHaj_witness`).
-/
module

public import ExperimentLib.Statistics.DesignBased.Designs
public import ExperimentLib.Papers.ParkWager.Setting

@[expose] public section

open scoped BigOperators Topology
open Finset Filter
open Causalean.Experimentation.DesignBased
open ExperimentLib.Statistics.DesignBased.AnonymousInterference

namespace ExperimentLib

namespace ParkWager

variable {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

/-! ### §4.2: comparing the limiting variances -/

section VarianceComparison

variable {Ω : Type*} [Fintype Ω]

/-- The [HT limiting variance](goal) `V^HT = π(1 − π) E[(R + Q)²]` for [a distribution of
`Uᵢ`](hyp:D) (any finite one) and [the influence terms](hyp:R,Q). -/
noncomputable def vHT (D : FiniteDesign Ω) (π : ℝ) (R Q : Ω → ℝ) : ℝ :=
  π * (1 - π) * D.E (fun ω => (R ω + Q ω) ^ 2)

/-- The [Hájek limiting variance](goal) `V^HAJ = π(1 − π)(Var(R + Q) + (E Q)²)` for [a
distribution](hyp:D) and [the influence terms](hyp:R,Q). -/
noncomputable def vHaj (D : FiniteDesign Ω) (π : ℝ) (R Q : Ω → ℝ) : ℝ :=
  π * (1 - π) * (D.Var (fun ω => R ω + Q ω) + D.E Q ^ 2)

/-- `V^HT − V^HAJ = π(1 − π)((E[R + Q])² − (E Q)²)`, from `E[X²] = Var X + (E X)²`. -/
theorem vHT_sub_vHaj (D : FiniteDesign Ω) (π : ℝ) (R Q : Ω → ℝ) :
    vHT D π R Q - vHaj D π R Q
      = π * (1 - π) * (D.E (fun ω => R ω + Q ω) ^ 2 - D.E Q ^ 2) := by
  unfold vHT vHaj
  rw [FiniteDesign.Var_eq]
  ring

/-- **§4.2.** For [`π ∈ (0, 1)`](hyp:hπ0,hπ1), [`V^HT ≥ V^HAJ` iff `(E[R + Q])² ≥ (E Q)²`](goal). -/
theorem vHaj_le_vHT_iff (D : FiniteDesign Ω) (π : ℝ) (hπ0 : 0 < π) (hπ1 : π < 1)
    (R Q : Ω → ℝ) :
    vHaj D π R Q ≤ vHT D π R Q ↔ D.E Q ^ 2 ≤ D.E (fun ω => R ω + Q ω) ^ 2 := by
  have hpos : 0 < π * (1 - π) := mul_pos hπ0 (sub_pos.mpr hπ1)
  rw [← sub_nonneg, vHT_sub_vHaj, mul_nonneg_iff_of_pos_left hpos, sub_nonneg]

/-- Without interference (`Q = 0`) the Hájek variance is never larger. -/
theorem vHaj_le_vHT_of_Q_zero (D : FiniteDesign Ω) (π : ℝ) (hπ0 : 0 < π) (hπ1 : π < 1)
    (R Q : Ω → ℝ) (hQ : ∀ ω, Q ω = 0) : vHaj D π R Q ≤ vHT D π R Q := by
  rw [vHaj_le_vHT_iff D π hπ0 hπ1]
  rw [D.E_congr hQ, FiniteDesign.E_const]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  exact sq_nonneg _

/-- The [one-point distribution](goal). -/
noncomputable abbrev pointDesign : FiniteDesign Unit :=
  Statistics.DesignBased.pointDesign ()

/-- **Under interference HT can win.** On the complete graphon `L ≡ 1` with
`ℓ(t, w, x) = w (x − 1)` and `π = 1/2`, the paper's `Rᵢ = ℓ(Uᵢ, 1, π)/π + ℓ(Uᵢ, 0, π)/(1 − π)`
is `−1` and `Qᵢ = 1`, so `V^HT = 0 < 1/4 = V^HAJ`. -/
theorem vHT_lt_vHaj_witness :
    vHT pointDesign (1 / 2) (fun _ => -1) (fun _ => 1) = 0
      ∧ vHaj pointDesign (1 / 2) (fun _ => -1) (fun _ => 1) = 1 / 4 := by
  constructor
  · simp [vHT, pointDesign, FiniteDesign.E]
  · simp [vHaj, pointDesign, FiniteDesign.Var, FiniteDesign.E]
    norm_num

end VarianceComparison

end ParkWager

end ExperimentLib
