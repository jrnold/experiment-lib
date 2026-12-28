/-
JRN-670: the convergence in probability of Theorems 5 and 6 of arXiv:2505.20780v2, reduced by
Chebyshev to the variance of the variance estimator. See `docs/notes/dyadic-proof-check.md`
("paper B").

* **Theorem 5** (`Pr_varHat_dev_ge_le`, `tendsto_Pr_varHat_dev_ge`): for any scale `sₙ ≥ 0`,
  `Pr(|sₙ (σ̂² − σ² − bias)| ≥ ε) ≤ sₙ² Var(σ̂²)/ε²`, because the bias is exact
  (`bias_varHat`). So `sₙ (σ̂² − σ² − bias) → 0` in probability whenever
  `sₙ² Var(σ̂²) → 0`. The paper takes `sₙ = max_b n/d₂(b)`, and at that scale the claim fails
  (`varHat_printed_scale_counterexample`). `LiMiaoVarianceBound.lean` proves that the hypothesis
  holds at `sₙ = n/max_b d₂(b)` under Assumption 5.
* **Theorem 6** (`Pr_varHatAdj_le_var_sub_le`, `tendsto_Pr_varHatAdj_le_var_sub`): if `Δ ≥ d_∞(b)`
  for both `b`, `Pr(σ̂²(Δ) ≤ σ² − ε) ≤ Var(σ̂²(Δ))/ε²`, from `E σ̂²(Δ) ≥ σ²`
  (`var_pairHTb_le_E_varHatAdj`). So `Pr(sₙ (σ̂²(Δ) − σ²) ≤ −ε) → 0` whenever `sₙ² Var(σ̂²(Δ)) → 0`:
  conservative up to `o_p(1/sₙ)`. The printed `Pr(σ̂²(Δ) ≥ σ²) → 1` is false
  (`varHatAdj_conservative_counterexample`).

The bounds on `Var(σ̂²)` and `Var(σ̂²(Δ))` in terms of degrees are in `LiMiaoVarianceBound.lean`.
-/
module

public import ExperimentLib.Papers.LiMiao.LiMiaoDyadic
public import Causalean.Stat.FiniteDesign.Chebyshev
public import Causalean.Experimentation.DesignBased.Risk

@[expose] public section

open scoped BigOperators
open Finset Filter Topology
open Causalean.Experimentation.DesignBased

namespace ExperimentLib
namespace Dyadic

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The [bias of `σ̂²`](goal) (Theorem 5): `n⁻² ∑ᵢ {½ ∑ⱼ T_ij² + ∑_{j≠k} T_ij T_ik}` with
`T_ij = τ_ij + τ_ji`. -/
noncomputable def biasVarHat (Y : PairOut U) : ℝ :=
  (1 / (Fintype.card U : ℝ) ^ 2) * ∑ i, (1 / 2 * ∑ j ∈ univ.erase i, pairT Y i j ^ 2
    + ∑ j ∈ univ.erase i, ∑ k ∈ (univ.erase i).erase j, pairT Y i j * pairT Y i k)

/-- [The impossible event has probability `0`](goal). -/
lemma Pr_false {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω) : D.Pr (fun _ => False) = 0 := by
  have h : D.Pr (fun _ => False) = D.E (fun _ => 0) :=
    D.E_congr fun ω => by simp [FiniteDesign.ind]
  rw [h, D.E_const]

section Fixed

variable (p : U → ℝ) (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i < 1) (Y : PairOut U)

open scoped Classical in
include hp0 hp1 in
/-- **Theorem 5, Chebyshev form.** With [probabilities in `(0, 1)`](hyp:hp0,hp1), [a scale
`s ≥ 0`](hyp:hs) and [a tolerance `ε > 0`](hyp:hε),
[`Pr(|s (σ̂² − σ² − bias)| ≥ ε) ≤ s² Var(σ̂²)/ε²`](goal) at every `n`. -/
theorem Pr_varHat_dev_ge_le {s ε : ℝ} (hs : 0 ≤ s) (hε : 0 < ε) :
    (bd p hp0 hp1).Pr (fun z => ε ≤ |s * (varHat p Y z - (bd p hp0 hp1).Var (pairHTb p Y)
        - biasVarHat Y)|)
      ≤ s ^ 2 * (bd p hp0 hp1).Var (varHat p Y) / ε ^ 2 := by
  set D := bd p hp0 hp1
  rcases hs.eq_or_lt with rfl | hs
  · refine le_trans (FiniteDesign.Pr_mono _ _ (fun _ => False) fun z hz => ?_) ?_
    · rw [zero_mul, abs_zero] at hz; linarith
    · rw [Pr_false]
      exact div_nonneg (mul_nonneg (sq_nonneg _) (FiniteDesign.Var_nonneg _ _)) (sq_nonneg _)
  have hE : D.E (varHat p Y) = D.Var (pairHTb p Y) + biasVarHat Y := by
    have := bias_varHat p hp0 hp1 Y
    unfold biasVarHat
    linarith
  have hmono : D.Pr (fun z => ε ≤ |s * (varHat p Y z - D.Var (pairHTb p Y) - biasVarHat Y)|)
      ≤ D.Pr (fun z => ε / s ≤ |varHat p Y z - D.E (varHat p Y)|) := by
    refine FiniteDesign.Pr_mono _ _ _ fun z hz => ?_
    rw [hE, div_le_iff₀ hs]
    rw [abs_mul, abs_of_pos hs] at hz
    have : varHat p Y z - D.Var (pairHTb p Y) - biasVarHat Y
        = varHat p Y z - (D.Var (pairHTb p Y) + biasVarHat Y) := by ring
    rw [this] at hz
    linarith
  refine hmono.trans ((FiniteDesign.chebyshev D (varHat p Y) (div_pos hε hs)).trans ?_)
  rw [div_pow, div_div_eq_mul_div]
  have : 0 < ε ^ 2 := by positivity
  apply le_of_eq
  field_simp

open scoped Classical in
include hp0 hp1 in
/-- **Theorem 6, Chebyshev form.** With [probabilities in `(0, 1)`](hyp:hp0,hp1), [`Δ` at least
every counterfactual degree](hyp:hΔ) and [a tolerance `ε > 0`](hyp:hε),
[`Pr(σ̂²(Δ) ≤ σ² − ε) ≤ Var(σ̂²(Δ))/ε²`](goal) at every `n`. -/
theorem Pr_varHatAdj_le_var_sub_le [Nonempty U] (Δ : ℝ) (hΔ : ∀ i b, (nbrD Y i b : ℝ) ≤ Δ) {ε : ℝ}
    (hε : 0 < ε) :
    (bd p hp0 hp1).Pr (fun z => varHatAdj p Δ Y z ≤ (bd p hp0 hp1).Var (pairHTb p Y) - ε)
      ≤ (bd p hp0 hp1).Var (varHatAdj p Δ Y) / ε ^ 2 := by
  set D := bd p hp0 hp1
  have hE := var_pairHTb_le_E_varHatAdj p hp0 hp1 Y Δ hΔ
  refine le_trans (FiniteDesign.Pr_mono _ _ _ fun z hz => ?_)
    (FiniteDesign.chebyshev D (varHatAdj p Δ Y) hε)
  rw [abs_sub_comm]
  exact le_trans (by linarith) (le_abs_self _)

end Fixed

/-! ### Along sequences -/

/-- **Theorem 5 along a sequence.** For populations `U n` with [probabilities in
`(0, 1)`](hyp:hp0,hp1), outcomes `Y n`, and [scales `sₙ ≥ 0`](hyp:hs) with
[`sₙ² Var(σ̂²) → 0`](hyp:hV), [`sₙ (σ̂² − σ² − bias) → 0` in probability](goal). The scale the paper
prints, `max_b n/d₂(b)`, does not satisfy `hV` in general; `n/max_b d₂(b)` does under Assumption 5
(`tendsto_Pr_varHat_dev_ge_of_balance`). -/
theorem tendsto_Pr_varHat_dev_ge {U : ℕ → Type*} [∀ n, Fintype (U n)] [∀ n, DecidableEq (U n)]
    (p : ∀ n, U n → ℝ) (hp0 : ∀ n i, 0 < p n i) (hp1 : ∀ n i, p n i < 1)
    (Y : ∀ n, PairOut (U n)) (s : ℕ → ℝ) (hs : ∀ n, 0 ≤ s n)
    (hV : Tendsto (fun n => s n ^ 2 * (bd (p n) (hp0 n) (hp1 n)).Var (varHat (p n) (Y n)))
      atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (bd (p n) (hp0 n) (hp1 n)).Pr (fun z => ε ≤ |s n * (varHat (p n) (Y n) z
        - (bd (p n) (hp0 n) (hp1 n)).Var (pairHTb (p n) (Y n)) - biasVarHat (Y n))|))
      atTop (𝓝 0) := by
  classical
  have hlim : Tendsto (fun n => s n ^ 2 * (bd (p n) (hp0 n) (hp1 n)).Var (varHat (p n) (Y n))
      / ε ^ 2) atTop (𝓝 0) := by
    simpa using hV.div_const (ε ^ 2)
  refine squeeze_zero (fun n => ?_) (fun n => ?_) hlim
  · exact FiniteDesign.Pr_nonneg _ _
  · convert Pr_varHat_dev_ge_le (p n) (hp0 n) (hp1 n) (Y n) (hs n) hε

/-- **Theorem 6 along a sequence, at any scale.** For populations `U n` with
[probabilities in `(0, 1)`](hyp:hp0,hp1), outcomes `Y n`, [`Δₙ` at least every counterfactual
degree](hyp:hΔ), and [scales `sₙ ≥ 0`](hyp:hs) with [`sₙ² Var(σ̂²(Δₙ)) → 0`](hyp:hV),
[`Pr(sₙ (σ̂²(Δₙ) − σ²) ≤ −ε) → 0` for every `ε > 0`](goal). The printed conclusion
`Pr(σ̂²(Δ) ≥ σ²) → 1` is the case `ε = 0`, which does not follow and is false.
`tendsto_Pr_varHatAdj_le_var_sub_of_balance` proves `hV` at the scale `n/max_b d₂(b)`. -/
theorem tendsto_Pr_varHatAdj_le_var_sub {U : ℕ → Type*} [∀ n, Fintype (U n)] [∀ n, DecidableEq
    (U n)]
    [∀ n, Nonempty (U n)]
    (p : ∀ n, U n → ℝ) (hp0 : ∀ n i, 0 < p n i) (hp1 : ∀ n i, p n i < 1)
    (Y : ∀ n, PairOut (U n)) (Δ : ℕ → ℝ) (hΔ : ∀ n i b, (nbrD (Y n) i b : ℝ) ≤ Δ n)
    (s : ℕ → ℝ) (hs : ∀ n, 0 ≤ s n)
    (hV : Tendsto (fun n => s n ^ 2 * (bd (p n) (hp0 n) (hp1 n)).Var (varHatAdj (p n) (Δ n) (Y n)))
      atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (bd (p n) (hp0 n) (hp1 n)).Pr (fun z => s n * (varHatAdj (p n) (Δ n) (Y n) z
        - (bd (p n) (hp0 n) (hp1 n)).Var (pairHTb (p n) (Y n))) ≤ -ε))
      atTop (𝓝 0) := by
  classical
  have hlim : Tendsto (fun n => s n ^ 2
      * (bd (p n) (hp0 n) (hp1 n)).Var (varHatAdj (p n) (Δ n) (Y n)) / ε ^ 2) atTop (𝓝 0) := by
    simpa using hV.div_const (ε ^ 2)
  refine squeeze_zero (fun n => ?_) (fun n => ?_) hlim
  · exact FiniteDesign.Pr_nonneg _ _
  · rcases (hs n).eq_or_lt with h0 | hsn
    · rw [← h0]
      refine le_trans (FiniteDesign.Pr_mono _ _ (fun _ => False) fun z hz => ?_) ?_
      · rw [zero_mul] at hz; linarith
      · rw [Pr_false]
        exact div_nonneg (mul_nonneg (sq_nonneg _) (FiniteDesign.Var_nonneg _ _)) (sq_nonneg _)
    have hεs : 0 < ε / s n := div_pos hε hsn
    have h := Pr_varHatAdj_le_var_sub_le (p n) (hp0 n) (hp1 n) (Y n) (Δ n) (hΔ n) hεs
    refine le_trans (FiniteDesign.Pr_mono _ _ _ fun z hz => ?_) (h.trans (le_of_eq ?_))
    · set A := varHatAdj (p n) (Δ n) (Y n) z - (bd (p n) (hp0 n) (hp1 n)).Var (pairHTb (p n) (Y n))
      have h1 : ε / s n ≤ -(s n * A) / s n := div_le_div_of_nonneg_right (by linarith) hsn.le
      have h2 : -(s n * A) / s n = -A := by field_simp
      linarith
    · field_simp

end Dyadic
end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.Dyadic

@[deprecated (since := "2026-12-13")] alias lm_theorem5_chebyshev := Pr_varHat_dev_ge_le
@[deprecated (since := "2026-12-13")] alias lm_theorem6_chebyshev := Pr_varHatAdj_le_var_sub_le
@[deprecated (since := "2026-12-13")] alias lm_theorem5_tendsto := tendsto_Pr_varHat_dev_ge
@[deprecated (since := "2026-12-13")] alias lm_theorem6_tendsto := tendsto_Pr_varHatAdj_le_var_sub

end ExperimentLib.Dyadic
