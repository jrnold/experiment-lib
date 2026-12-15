/-
Jia, Kallus & Yu (arXiv:2312.15574v6), Appendix 6: the bias of the truncated HT estimator.

* `perUnit_bias` (Lemma 6.2): under `Mixing ρ`, `|E[Ŷ^r_{ita}] − E[Y_{it} | W = a·1]| ≤ ρ^r`.
  On `X^r_{ita} = 1` the treatment matrix agrees with `a·1` on `nb i × [t − r, t]`, and
  `E[X/p] = 1`.
* `bias_le` (Proposition 3.2): `|E[Δ̂^r] − Δ| ≤ 2ρ^r`, for any design probability `q`.
* `bias_le_exp`: the paper's form `2e^{−r/t_mix}` when `ρ = e^{−1/t_mix}`.

The paper's proof is correct. Two details it glosses over do not matter: the per-unit statement
needs no `r < t` (when the window reaches round 0, `Mixing` still applies), and it needs only
the conditional means, not the total variation distance of `Y_{it}` itself.
-/
module

public import ExperimentLib.Papers.JiaKallusYu.Model
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

set_option linter.unusedSectionVars false

namespace JiaKallusYu

variable {U K : Type*} [Fintype U] [DecidableEq U] [Fintype K] [DecidableEq K]

namespace Model

variable {S : Setup U K} {Ω : Type*} [Fintype Ω] (M : Model S Ω)

/-- **Lemma 6.2 (per-unit bias).** Under [decaying temporal interference with rate
`ρ`](hyp:hmix), [`|E[Ŷ^r_{ita}] − E[Y_{it} | W = a·1]| ≤ ρ^r`](goal). -/
theorem perUnit_bias {ρ : ℝ} (hmix : M.Mixing ρ) (r : ℕ) (a : Bool) (i : U) (t : Fin S.T) :
    |M.joint.E (M.hY r a i t) - M.m i t (fun _ _ => a)| ≤ ρ ^ r := by
  rw [E_hY]
  set c := M.m i t (fun _ _ => a)
  have h1 : S.design.E (fun A => S.X r a i t (S.treat A) / S.expProb r a i t * M.m i t (S.treat A))
      - c = S.design.E (fun A => S.X r a i t (S.treat A) / S.expProb r a i t
          * (M.m i t (S.treat A) - c)) := by
    have hs : S.design.E (fun A => S.X r a i t (S.treat A) / S.expProb r a i t
          * (M.m i t (S.treat A) - c))
        = S.design.E (fun A => S.X r a i t (S.treat A) / S.expProb r a i t * M.m i t (S.treat A))
          - S.design.E (fun A => S.X r a i t (S.treat A) / S.expProb r a i t * c) := by
      rw [← FiniteDesign.E_sub]
      exact FiniteDesign.E_congr _ fun A => by ring
    rw [hs, S.E_X_div_mul_const r a i t c]
  rw [h1]
  calc _ ≤ S.design.E (fun A => |S.X r a i t (S.treat A) / S.expProb r a i t
          * (M.m i t (S.treat A) - c)|) := FiniteDesign.abs_E_le_E_abs _ _
    _ ≤ S.design.E (fun A => S.X r a i t (S.treat A) / S.expProb r a i t * ρ ^ r) := by
        refine FiniteDesign.E_mono _ fun A => ?_
        have hp := S.expProb_pos r a i t
        rw [abs_mul, abs_of_nonneg (div_nonneg (S.X_nonneg _ _ _ _ _) hp.le)]
        unfold Setup.X
        split_ifs with hx
        · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine hmix i t r _ _ fun j hj s hs1 hs2 => ?_
          exact hx j hj s (S.mem_window.mpr ⟨hs1, hs2⟩)
        · simp
    _ = ρ ^ r := S.E_X_div_mul_const r a i t _

/-- **Proposition 3.2 (bias).** Under [decaying temporal interference with rate
`ρ ≥ 0`](hyp:hρ,hmix), [`|E[Δ̂^r] − Δ| ≤ 2ρ^r`](goal). -/
theorem bias_le {ρ : ℝ} (hρ : 0 ≤ ρ) (hmix : M.Mixing ρ) (r : ℕ) :
    |M.joint.E (M.est r) - M.gate| ≤ 2 * ρ ^ r := by
  set c : ℝ := 1 / ((Fintype.card U : ℝ) * S.T)
  have hc : 0 ≤ c := by positivity
  have hE : M.joint.E (M.est r) - M.gate
      = c * ∑ i, ∑ t, ((M.joint.E (M.hY r true i t) - M.m i t (fun _ _ => true))
          - (M.joint.E (M.hY r false i t) - M.m i t (fun _ _ => false))) := by
    unfold est gate
    rw [FiniteDesign.E_const_mul, FiniteDesign.E_sum]
    simp_rw [FiniteDesign.E_sum]
    have : ∀ i t, M.joint.E (M.hD r i t)
        = M.joint.E (M.hY r true i t) - M.joint.E (M.hY r false i t) := by
      intro i t
      rw [← FiniteDesign.E_sub]
      exact FiniteDesign.E_congr _ (M.hD_eq r i t)
    simp_rw [this]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    ring
  rw [hE, abs_mul, abs_of_nonneg hc]
  have hsum : |∑ i, ∑ t, ((M.joint.E (M.hY r true i t) - M.m i t (fun _ _ => true))
          - (M.joint.E (M.hY r false i t) - M.m i t (fun _ _ => false)))|
      ≤ ∑ _i : U, ∑ _t : Fin S.T, 2 * ρ ^ r := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
    refine (abs_sub _ _).trans ?_
    linarith [M.perUnit_bias hmix r true i t, M.perUnit_bias hmix r false i t]
  have hcount : c * ∑ _i : U, ∑ _t : Fin S.T, 2 * ρ ^ r ≤ 2 * ρ ^ r := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h2 : 0 ≤ 2 * ρ ^ r := by positivity
    by_cases hN : (Fintype.card U : ℝ) * S.T = 0
    · simp [c, hN, h2]
    · have h1 : c * ((Fintype.card U : ℝ) * S.T) = 1 := by
        simp only [c]; exact one_div_mul_cancel hN
      have : c * ((Fintype.card U : ℝ) * (S.T * (2 * ρ ^ r))) = 2 * ρ ^ r := by
        calc _ = (c * ((Fintype.card U : ℝ) * S.T)) * (2 * ρ ^ r) := by ring
          _ = _ := by rw [h1, one_mul]
      linarith
  calc c * |_| ≤ c * ∑ _i : U, ∑ _t : Fin S.T, 2 * ρ ^ r := mul_le_mul_of_nonneg_left hsum hc
    _ ≤ 2 * ρ ^ r := hcount

/-- **Proposition 3.2, paper form.** With [`ρ = e^{−1/t_mix}`](hyp:hmix), [`|E[Δ̂^r] − Δ| ≤
2e^{−r/t_mix}`](goal). -/
theorem bias_le_exp {tmix : ℝ} (hmix : M.Mixing (Real.exp (-1 / tmix))) (r : ℕ) :
    |M.joint.E (M.est r) - M.gate| ≤ 2 * Real.exp (-(r : ℝ) / tmix) := by
  have h := M.bias_le (Real.exp_pos _).le hmix r
  rwa [← Real.exp_nat_mul, show (r : ℝ) * (-1 / tmix) = -(r : ℝ) / tmix by ring] at h

end Model

end JiaKallusYu
