module

public import ExperimentLib.Papers.PougetAbadieEtAl.Setting
public import Mathlib.Analysis.Real.Sqrt

/-!
# The Chebyshev test (Corollary 1)

Pouget-Abadie et al. (2019), Corollary 1: if `σ̂² ≥ var(Δ)` for every assignment, the test that
rejects when `|Δ| ≥ α^{-1/2} √σ̂²` has size at most `α` under SUTVA. The probability is the
average of the rejection indicator under the hierarchical design (`hierE`), and the proof is
Chebyshev's inequality for that finite uniform design, using `E(Δ) = 0` (`hierE_delta`).

## Main results

* `hierE_mono`, `hierE_const`, `hierE_const_mul`: the design expectation is a monotone average.
* `chebyshev_test_size`: the size bound (Corollary 1).

## References

* [pougetabadie2019]
-/

@[expose] public section

open scoped BigOperators
open Finset ExperimentLib.Statistics.DesignBased

namespace ExperimentLib.PougetAbadieEtAl

variable {C : Type*} [Fintype C] [DecidableEq C] {k m1 n1t m2t : ℕ}

/-- [The design expectation is monotone](goal) in the outcome on the support. -/
theorem hierE_mono {F G : Finset C → Finset (C × Fin k) → Finset C → ℝ}
    (hFG : ∀ ω ∈ powersetCard m1 (univ : Finset C), ∀ A ∈ powersetCard n1t (crUnits k ω),
      ∀ B ∈ powersetCard m2t (cbrClusters ω), F ω A B ≤ G ω A B) :
    hierE k m1 n1t m2t F ≤ hierE k m1 n1t m2t G :=
  subsetAvg_mono fun ω hω => subsetAvg_mono fun A hA => subsetAvg_mono fun B hB =>
    hFG ω hω A hA B hB

/-- [The design expectation of a constant is that constant](goal). -/
theorem hierE_const (h : Sizes C k m1 n1t m2t) (c : ℝ) :
    hierE (C := C) k m1 n1t m2t (fun _ _ _ => c) = c := by
  unfold hierE
  have hin : ∀ ω ∈ powersetCard m1 (univ : Finset C), subsetAvg (crUnits k ω) n1t
      (fun _ => subsetAvg (cbrClusters ω) m2t (fun _ => c)) = c := fun ω hω => by
    rw [subsetAvg_const (by rw [card_crUnits hω]; exact h.n1t_lt.le),
      subsetAvg_const (by rw [card_cbrClusters hω]; exact h.m2t_lt.le)]
  rw [subsetAvg_congr univ m1 hin]
  exact subsetAvg_const h.card_univ_ge c

/-- [The design expectation is homogeneous](goal). -/
theorem hierE_const_mul (c : ℝ) (F : Finset C → Finset (C × Fin k) → Finset C → ℝ) :
    hierE k m1 n1t m2t (fun ω A B => c * F ω A B) = c * hierE k m1 n1t m2t F := by
  unfold hierE
  simp only [subsetAvg_const_mul]

theorem subsetAvg_eq_zero_of_nonneg {α : Type*} {s : Finset α} {r : ℕ} {F : Finset α → ℝ}
    (hr : r ≤ s.card) (h0 : ∀ A ∈ s.powersetCard r, 0 ≤ F A) (h : subsetAvg s r F = 0) :
    ∀ A ∈ s.powersetCard r, F A = 0 := by
  unfold subsetAvg at h
  rcases div_eq_zero_iff.mp h with h | h
  · exact (sum_eq_zero_iff_of_nonneg h0).mp h
  · exact absurd h (choose_card_pos hr).ne'

/-- If a [nonnegative outcome](hyp:h0) has [design expectation zero](hyp:hE), [it is zero on
the support](goal). -/
theorem eq_zero_of_hierE_eq_zero (h : Sizes C k m1 n1t m2t)
    {F : Finset C → Finset (C × Fin k) → Finset C → ℝ} (h0 : ∀ ω A B, 0 ≤ F ω A B)
    (hE : hierE k m1 n1t m2t F = 0) :
    ∀ ω ∈ powersetCard m1 (univ : Finset C), ∀ A ∈ powersetCard n1t (crUnits k ω),
      ∀ B ∈ powersetCard m2t (cbrClusters ω), F ω A B = 0 := by
  intro ω hω A hA B hB
  have hr : n1t ≤ (crUnits k ω).card := by rw [card_crUnits hω]; exact h.n1t_lt.le
  have hq : m2t ≤ (cbrClusters ω).card := by rw [card_cbrClusters hω]; exact h.m2t_lt.le
  have h1 := subsetAvg_eq_zero_of_nonneg h.card_univ_ge
    (fun ω _ => subsetAvg_nonneg fun A _ => subsetAvg_nonneg fun B _ => h0 ω A B) hE ω hω
  have h2 := subsetAvg_eq_zero_of_nonneg hr
    (fun A _ => subsetAvg_nonneg fun B _ => h0 ω A B) h1 A hA
  exact subsetAvg_eq_zero_of_nonneg hq (fun B _ => h0 ω A B) h2 B hB

/-- **Corollary 1.** Under SUTVA (outcomes are the potential outcomes `y1`, `y0`), with
[nondegenerate arms](hyp:h), let `σ̂²` be [positive](hyp:hpos) and [at least `var(Δ)` for every
assignment](hyp:hσ). For [`α > 0`](hyp:hα), [the test rejecting when
`|Δ| ≥ √(σ̂²/α)` rejects with probability at most `α`](goal). -/
theorem chebyshev_test_size (h : Sizes C k m1 n1t m2t) (y1 y0 : C × Fin k → ℝ)
    (σ2 : Finset C → Finset (C × Fin k) → Finset C → ℝ)
    (hσ : ∀ ω A B, hierVar k m1 n1t m2t (delta n1t m2t y1 y0) ≤ σ2 ω A B)
    (hpos : ∀ ω A B, 0 < σ2 ω A B) {α : ℝ} (hα : 0 < α) :
    hierE k m1 n1t m2t (fun ω A B =>
      if Real.sqrt (σ2 ω A B / α) ≤ |delta n1t m2t y1 y0 ω A B| then 1 else 0) ≤ α := by
  set V := hierVar k m1 n1t m2t (delta n1t m2t y1 y0)
  have hV : V = hierE k m1 n1t m2t (fun ω A B => delta n1t m2t y1 y0 ω A B ^ 2) := by
    simp only [V, hierVar, hierE_delta h, sub_zero]
  have hsq : ∀ ω A B, Real.sqrt (σ2 ω A B / α) ≤ |delta n1t m2t y1 y0 ω A B| →
      σ2 ω A B / α ≤ delta n1t m2t y1 y0 ω A B ^ 2 := by
    intro ω A B hle
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
    rwa [Real.sq_sqrt (div_nonneg (hpos ω A B).le hα.le), sq_abs] at this
  have hV0 : 0 ≤ V := by
    rw [hV]; exact subsetAvg_nonneg fun _ _ => subsetAvg_nonneg fun _ _ =>
      subsetAvg_nonneg fun _ _ => sq_nonneg _
  rcases hV0.eq_or_lt with hV0 | hV0
  · -- `var(Δ) = 0`: `Δ` vanishes on the support, and `σ̂² > 0` means no rejection.
    have hz := eq_zero_of_hierE_eq_zero h (fun ω A B => sq_nonneg _) (hV ▸ hV0.symm)
    calc hierE k m1 n1t m2t _ ≤ hierE (C := C) k m1 n1t m2t (fun _ _ _ => 0) := hierE_mono
            fun ω hω A hA B hB => by
              have hd : delta n1t m2t y1 y0 ω A B = 0 := pow_eq_zero_iff (n := 2)
                (by norm_num) |>.mp (hz ω hω A hA B hB)
              have hs : 0 < Real.sqrt (σ2 ω A B / α) :=
                Real.sqrt_pos.mpr (div_pos (hpos ω A B) hα)
              rw [hd, abs_zero, ite_eq_right (not_le.mpr hs)]
      _ = 0 := hierE_const h 0
      _ ≤ α := hα.le
  · calc hierE k m1 n1t m2t _ ≤
          hierE k m1 n1t m2t (fun ω A B => (α / V) * delta n1t m2t y1 y0 ω A B ^ 2) :=
          hierE_mono fun ω _ A _ B _ => by
            split_ifs with hle
            · have h1 := hsq ω A B hle
              have h2 : V / α ≤ σ2 ω A B / α := div_le_div_of_nonneg_right (hσ ω A B) hα.le
              rw [div_mul_eq_mul_div, le_div_iff₀ hV0]
              have := mul_le_mul_of_nonneg_left (h2.trans h1) hα.le
              rw [one_mul]; rwa [mul_div_cancel₀ _ hα.ne'] at this
            · positivity
      _ = α := by
          rw [hierE_const_mul, ← hV]
          field_simp

end ExperimentLib.PougetAbadieEtAl
