/-
M27: the mixed-design strategies of `clustersel.select` (`mix:exp`, `mix:train`). They score
Jiang & Wang's mixed estimator (arXiv:2309.00141 v2; Lean M17) as a linear estimator
`τ̂_m = w'Y`, with weights `w` drawn with the split and the assignment. See
`../docs/notes/extensions-results.md` §2 and `../docs/notes/mixed-design-selection.md`.

* **The weights.** `τ̂_m = ∑ᵢ wᵢ Yᵢ` with `wᵢ = (ρ w̃ᵢ/(nq) + (1 − ρ)(1 − w̃ᵢ)/(n(1 − q))) tᵢ`
  (`jwW`, `tauM_eq_jwW`; `clustersel.extrapolation.jw_weights`). Their moments:
  `E[wᵢ] = 0` and `E[wᵢ zⱼ] = (ρ 1{c(i) = c(j)} + (1 − ρ) 1{i = j})/n` (`E_jwW`, `E_jwW_z`).
* **The selector's bias identity.** For any linear estimator under the planning model
  `Y = α + τ D + φ S D` with heterogeneous direct effects,
  `E[τ̂] − GATE = E[w'α] + (E[∑ wᵢτᵢDᵢ] − τ̄) − φ (s̄ − E[w'SD])` (`bias_linEst_wlin`). For Jiang &
  Wang's weights the first two terms are zero (`jw_selector_terms`), so the bias is exactly
  `−φ · uncovered` with `uncovered = s̄ − E[w'SD] = (W − ρ W_in − (1 − ρ) tr S)/n`
  (`bias_jw_selector`, `bias_jw_selector_closed`). It is zero iff `ρ` is the off-diagonal
  ratio `W°/W_in°` (`jw_selector_unbiased_iff`), `clustersel.extrapolation.jw_rho`.
* **`mix:train`.** The weight `ρ'` taken from another graph: the bias is
  `φ̄ W_in (ρ' − ρ*)/n` (`bias_mixTrain`), zero iff `ρ' = ρ*` when `φ̄ ≠ 0`
  (`bias_mixTrain_eq_zero_iff`). With row-normalized weights and no isolated units,
  `ρ' = 1/(1 − b')` gives `φ̄ (b' − b_n)/(1 − b')` (`bias_mixTrain_graph`,
  `bias_mixTrain_linearOutcome`).
* **Variance in the arm probability `q`, no interference.** For any fixed potential outcomes,
  `Var τ̂_m = ρ² V_C/q + (1 − ρ)² V_B/(1 − q) + (ρ − q)² T/(q(1 − q))`
  `        = ρ² (V_C + T)/q + (1 − ρ)² (V_B + T)/(1 − q) − T` (`var_tauM_noInt_q`,
  `var_tauM_noInt_split`), with `V_C` the cluster-design and `V_B` the Bernoulli-design
  Horvitz–Thompson variance on all `n` units and `T = (1/n²) ∑_c τ_c²` the cluster total effects.
  The unique minimizer is `q* = √A/(√A + √B)`, `A = ρ²(V_C + T)`, `B = (1 − ρ)²(V_B + T)`, with
  minimum `(√A + √B)² − T` (`var_tauM_noInt_eq_min_add`, `var_tauM_noInt_ge`,
  `var_tauM_noInt_eq_min_iff`, `optShare_mem`).
* **Against the realized-arm working formula** `s₀²[(1 + k)² DE/q + k²/(1 − q)]` of
  `optimal_cluster_share`: with `k = ρ − 1`, `s₀² = V_B`, `DE = V_C/V_B` the exact variance is
  the working formula plus the split term `(ρ − q)² T/(q(1 − q))` (`var_tauM_noInt_eq_working`).
  The two are equal when every cluster's total effect is zero (`var_tauM_null`), and in
  expectation under mean-zero cluster random effects (`E_var_tauM_re_null`), so there
  `optimal_cluster_share`'s `f*` is the exact minimizer (`workingShare_eq_optimal`). The two
  minimizers agree iff `T (V_C − V_B) = 0` (`jwShare_eq_workingShare_iff`), and otherwise the
  working minimizer is strictly worse (`var_at_workingShare_gt`). A constant effect has
  `T = η > 0` (`var_wD`, `clustersel.extrapolation.jw_effect_variance`).
* **Degenerate arm probabilities.** `Var τ̂_m ≥ (1 − ρ)² V_B/(1 − q)` and `≥ ρ² V_C/q`
  (`var_tauM_noInt_ge_bern`, `var_tauM_noInt_ge_clus`): the variance blows up as `q → 1` unless
  `ρ = 1` or `V_B = 0`, and as `q → 0` unless `ρ = 0` or `V_C = 0`. At `q = 1` the Bernoulli arm
  divides by `n(1 − q) = 0`, and Lean's junk value makes `τ̂_m = ρ τ̂_c` (`tauM_at_one`); only
  `ρ = 1` (Horvitz–Thompson) is meaningful there, which `clustersel` enforces.
* **The minimax-MSE weight (`mix:mse`).** For a free weight `ρ` the bias is affine,
  `φ̄ β (ρ − ρ*)` with `β = W_in/n` (`bias_tauM_affine`; `β = 1 − b_n` for row-normalized weights
  without isolated units, `bias_tauM_graph`). The variance is `ρ²V_c + (1 − ρ)²V_b + 2ρ(1 − ρ)C`
  (M17's `var_tauM`), so the exact MSE is the quadratic `mixMSE` (`mse_tauM_wlin`), with leading
  coefficient `φ̄²β² + Var(τ̂_c − τ̂_b) ≥ 0` (`var_tauC_sub_tauB`, `mixD_pos`). For `|φ̄| ≤ φ_max`
  and a variance that does not move with the spillover, the worst case is `mixMSE φ_max`
  (`mixMSE_isGreatest`). Its unique minimizer is
  `ρ_opt = (φ_max²β²ρ* + V_b − C)/(φ_max²β² + V_c + V_b − 2C)` (`mixMSE_eq_vertex`,
  `mixMSE_rhoOpt_le`, `mixMSE_eq_min_iff`), no worse than `ρ*` or `ρ = 1`
  (`mixMSE_rhoOpt_le_rhoStar`, `mixMSE_rhoOpt_le_one`). It is the variance minimizer at
  `φ_max = 0` (`rhoOpt_zero`), a shrinkage between that and `ρ*` (`rhoOpt_eq_convex`), and
  tends to `ρ*` as `φ_max → ∞` (`tendsto_rhoOpt`). With a spillover variance `φ² W(ρ)` the limit
  is the minimizer of `β²(ρ − ρ*)² + W(ρ)` instead (`tendsto_rhoOpt_spill`,
  `rhoOpt_spill_limit_eq_iff`). For a known model `ρ_opt` is the exact oracle weight
  (`mse_tauM_rhoOpt_le_of_ne`). With an asymmetric set of spillovers the worst case is a maximum
  of convex quadratics (`mixMSE_eq_quad`). It has a minimizer (`exists_min_maxQuad`), every
  minimizer is a vertex or a crossing (`maxQuad_min_mem_candidates`), and so the best candidate
  of `clustersel.extrapolation.minimax_quadratic` is a global minimizer
  (`minimax_candidate_optimal`).
-/
module

public import ExperimentLib.Core.Design.MixedGraphWeights
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.Lattice

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib
namespace MixedSelection

open Mixed

variable {U C : Type*} [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C]

/-! ### The mixed estimator as a linear estimator -/

/-- For [arm and treatment probabilities](hyp:q,p), [a weight `ρ`](hyp:ρ) and [a
clustering](hyp:clus), the [weight of unit `i`](goal) in Jiang & Wang's mixed estimator on [a
draw of the design](hyp:ω): `(ρ w̃ᵢ/(nq) + (1 − ρ)(1 − w̃ᵢ)/(n(1 − q))) (zᵢ/p − (1 − zᵢ)/(1 − p))`.
This is `clustersel.extrapolation.jw_weights`. -/
noncomputable def jwW (q p ρ : ℝ) (clus : U → C) (i : U) (ω : Site C U → Bool) : ℝ :=
  (ρ / ((Fintype.card U : ℝ) * q) * armInd clus i ω
      + (1 - ρ) / ((Fintype.card U : ℝ) * (1 - q)) * (1 - armInd clus i ω))
    * htw p (zInd clus i ω)

omit [DecidableEq U] [Fintype C] [DecidableEq C] in
/-- On every draw, `τ̂_m = ∑ᵢ wᵢ Yᵢ`. -/
lemma tauM_eq_jwW (q p ρ : ℝ) (clus : U → C) (μ : U → (U → Bool) → ℝ)
    (ω : Site C U → Bool) :
    tauM q p ρ clus μ ω = ∑ i, jwW q p ρ clus i ω * μ i (assign clus ω) := by
  unfold tauM tauC tauB jwW
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- The [mean row sum](goal) `s̄ = (1/n) ∑ᵢ ∑ⱼ Sᵢⱼ` of [a kernel](hyp:S) (`s_bar` in
`regression_components` and `mixed_components`). -/
noncomputable def sBar (S : U → U → ℝ) : ℝ := (1 / (Fintype.card U : ℝ)) * totW S

/-- The [trace](goal) `∑ᵢ Sᵢᵢ` of [a kernel](hyp:S). -/
def trW (S : U → U → ℝ) : ℝ := ∑ i, S i i

omit [DecidableEq U] in
/-- **The selector's bias decomposition, for any linear estimator.** Let [weights](hyp:w) and
[unit treatments](hyp:z) be drawn from [any finite design](hyp:N), and let the outcomes follow
the planning model `Yᵢ = αᵢ + τᵢ Dᵢ + φ (S D)ᵢ` with [a kernel](hyp:S), [baselines](hyp:α),
[direct effects](hyp:τ) and [an equal spillover](hyp:φ) (`wlinOutcome S α τ φ φ`). Then
`E[w'Y] − GATE = E[w'α] + (E[∑ᵢ wᵢτᵢDᵢ] − τ̄) − φ (s̄ − E[w'SD])`. These are the quantities
`regression_components` and `mixed_components` estimate by Monte Carlo. -/
theorem bias_linEst_wlin {Ω : Type*} [Fintype Ω] (N : FiniteDesign Ω) (w : Ω → U → ℝ)
    (z : Ω → U → Bool) (S : U → U → ℝ) (α τ : U → ℝ) (φ : ℝ) :
    N.E (fun ω => ∑ i, w ω i * wlinOutcome S α τ φ φ i (z ω)) - gate (wlinOutcome S α τ φ φ)
      = N.E (fun ω => ∑ i, w ω i * α i)
        + (N.E (fun ω => ∑ i, w ω i * τ i * (if z ω i then 1 else 0))
            - (1 / (Fintype.card U : ℝ)) * ∑ i, τ i)
        - φ * (sBar S - N.E (fun ω => ∑ i, w ω i * ∑ j, S i j * (if z ω j then 1 else 0))) := by
  have hpt : ∀ ω, ∑ i, w ω i * wlinOutcome S α τ φ φ i (z ω)
      = ∑ i, w ω i * α i + ∑ i, w ω i * τ i * (if z ω i then 1 else 0)
        + φ * ∑ i, w ω i * ∑ j, S i j * (if z ω j then 1 else 0) := by
    intro ω
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [wlinOutcome]
    ring
  rw [N.E_congr hpt, FiniteDesign.E_add, FiniteDesign.E_add, FiniteDesign.E_const_mul, gate_wlin]
  unfold sBar totW
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

section Moments

variable (q p : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 < p) (hp1 : p < 1)

/-- Shorthand for the mixed design at strict probabilities. -/
local notation "𝔇" => mixedDesign (C := C) (U := U) q p hq0.le hq1.le hp0.le hp1.le

/-- `E[wᵢ] = 0`: the weights are centered, so a fixed baseline adds no bias. -/
lemma E_jwW (ρ : ℝ) (clus : U → C) (i : U) : (𝔇).E (jwW q p ρ clus i) = 0 := by
  have h : ∀ ω, jwW q p ρ clus i ω
      = ρ / ((Fintype.card U : ℝ) * q) * (armInd clus i ω * htw p (zInd clus i ω))
        + (1 - ρ) / ((Fintype.card U : ℝ) * (1 - q))
          * ((1 - armInd clus i ω) * htw p (zInd clus i ω)) := fun ω => by unfold jwW; ring
  rw [(𝔇).E_congr h, FiniteDesign.E_add, FiniteDesign.E_const_mul, FiniteDesign.E_const_mul,
    E_arm_htw q p hq0 hq1 hp0 hp1, E_bern q p hq0 hq1 hp0 hp1 clus i (htw p),
    coin_mean_htw p hp0 hp1]
  ring

/-- `E[wᵢ zⱼ] = (ρ 1{c(j) = c(i)} + (1 − ρ) 1{j = i})/n`. -/
lemma E_jwW_z (ρ : ℝ) (clus : U → C) (i j : U) :
    (𝔇).E (fun ω => jwW q p ρ clus i ω * zInd clus j ω)
      = (ρ * (if clus j = clus i then 1 else 0) + (1 - ρ) * (if j = i then 1 else 0))
          / (Fintype.card U : ℝ) := by
  have h : ∀ ω, jwW q p ρ clus i ω * zInd clus j ω
      = ρ / ((Fintype.card U : ℝ) * q)
          * (armInd clus i ω * htw p (zInd clus i ω) * zInd clus j ω)
        + (1 - ρ) / ((Fintype.card U : ℝ) * (1 - q))
          * ((1 - armInd clus i ω) * htw p (zInd clus i ω) * zInd clus j ω) := fun ω => by
    unfold jwW; ring
  have hb : (𝔇).E (fun ω => (1 - armInd clus i ω) * htw p (zInd clus i ω) * zInd clus j ω)
      = (1 - q) * (if j = i then 1 else 0) := by
    split_ifs with hji
    · subst hji
      have h1 := E_bern q p hq0 hq1 hp0 hp1 clus j (fun x => htw p x * x)
      rw [(𝔇).E_congr (fun ω => show (1 - armInd clus j ω) * htw p (zInd clus j ω)
          * zInd clus j ω = (1 - armInd clus j ω) * (htw p (zInd clus j ω) * zInd clus j ω) by
          ring), h1, coin_mean_htw_mul p hp0]
    · rw [E_bern_z q p hq0 hq1 hp0 hp1 clus hji (htw p), coin_mean_htw p hp0 hp1]
      ring
  rw [(𝔇).E_congr h, FiniteDesign.E_add, FiniteDesign.E_const_mul, FiniteDesign.E_const_mul,
    E_arm_htw_z q p hq0 hq1 hp0 hp1, hb]
  have hq : q ≠ 0 := hq0.ne'
  have hq' : 1 - q ≠ 0 := by linarith
  rcases eq_or_ne (Fintype.card U : ℝ) 0 with hn | hn
  · simp [hn]
  · split_ifs <;> field_simp <;> ring

/-- `E[w'SD] = (ρ W_in + (1 − ρ) tr S)/n` for [any kernel](hyp:S), self-weights included. -/
lemma E_jwW_spill (ρ : ℝ) (clus : U → C) (S : U → U → ℝ) :
    (𝔇).E (fun ω => ∑ i, jwW q p ρ clus i ω * ∑ j, S i j * zInd clus j ω)
      = (ρ * inW S clus + (1 - ρ) * trW S) / (Fintype.card U : ℝ) := by
  rw [FiniteDesign.E_sum]
  have hi : ∀ i, (𝔇).E (fun ω => jwW q p ρ clus i ω * ∑ j, S i j * zInd clus j ω)
      = ∑ j, (ρ * (if clus j = clus i then S i j else 0) + (1 - ρ) * (if j = i then S i j else 0))
          / (Fintype.card U : ℝ) := by
    intro i
    rw [(𝔇).E_congr (fun ω => Finset.mul_sum _ _ _), FiniteDesign.E_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(𝔇).E_congr (fun ω => show jwW q p ρ clus i ω * (S i j * zInd clus j ω)
        = S i j * (jwW q p ρ clus i ω * zInd clus j ω) by ring),
      FiniteDesign.E_const_mul, E_jwW_z q p hq0 hq1 hp0 hp1]
    split_ifs <;> ring
  simp only [hi]
  unfold inW trW
  simp only [← Finset.sum_div]
  congr 1
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]

/-- **The selector's three Monte Carlo quantities, exactly, for Jiang & Wang's weights.** For
[any weight `ρ`](hyp:ρ), [kernel](hyp:S), [baselines](hyp:α) and [direct effects](hyp:τ):
`E[w'α] = 0`, `E[∑ᵢ wᵢτᵢDᵢ] = τ̄` (heterogeneous effects included), and the uncovered share
`s̄ − E[w'SD] = (W − ρ W_in − (1 − ρ) tr S)/n` (`clustersel.extrapolation.jw_uncovered`). -/
theorem jw_selector_terms (ρ : ℝ) (clus : U → C) (S : U → U → ℝ) (α τ : U → ℝ) :
    (𝔇).E (fun ω => ∑ i, jwW q p ρ clus i ω * α i) = 0
    ∧ (𝔇).E (fun ω => ∑ i, jwW q p ρ clus i ω * τ i * zInd clus i ω)
        = (1 / (Fintype.card U : ℝ)) * ∑ i, τ i
    ∧ sBar S - (𝔇).E (fun ω => ∑ i, jwW q p ρ clus i ω * ∑ j, S i j * zInd clus j ω)
        = (totW S - ρ * inW S clus - (1 - ρ) * trW S) / (Fintype.card U : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [FiniteDesign.E_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [FiniteDesign.E_mul_const, E_jwW q p hq0 hq1 hp0 hp1, zero_mul]
  · rw [FiniteDesign.E_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(𝔇).E_congr (fun ω => show jwW q p ρ clus i ω * τ i * zInd clus i ω
        = τ i * (jwW q p ρ clus i ω * zInd clus i ω) by ring),
      FiniteDesign.E_const_mul, E_jwW_z q p hq0 hq1 hp0 hp1]
    simp only [if_true]
    ring
  · rw [E_jwW_spill q p hq0 hq1 hp0 hp1]
    unfold sBar
    ring

/-- **Bias of `mix:*` is `−φ · uncovered`.** Under the planning model
`Yᵢ = αᵢ + τᵢ Dᵢ + φ (S D)ᵢ` with [any kernel](hyp:S), [baselines](hyp:α), [heterogeneous direct
effects](hyp:τ) and [an equal spillover](hyp:φ), and for [any weight `ρ`](hyp:ρ) (from the
window's graph for `mix:exp`, the training graph for `mix:train`), the mixed estimator's bias
over the split and the assignment is exactly `−φ (s̄ − E[w'SD])`: the code's `uncovered` field
is the bias coefficient. -/
theorem bias_jw_selector (ρ : ℝ) (clus : U → C) (S : U → U → ℝ) (α τ : U → ℝ) (φ : ℝ) :
    (𝔇).E (tauM q p ρ clus (wlinOutcome S α τ φ φ)) - gate (wlinOutcome S α τ φ φ)
      = -φ * (sBar S - (𝔇).E (fun ω => ∑ i, jwW q p ρ clus i ω * ∑ j, S i j * zInd clus j ω)) := by
  have h := bias_linEst_wlin (𝔇) (fun ω i => jwW q p ρ clus i ω) (assign clus) S α τ φ
  have hz : ∀ (ω : Site C U → Bool) k, (if assign clus ω k then (1 : ℝ) else 0) = zInd clus k ω :=
    fun _ _ => rfl
  simp only [hz] at h
  obtain ⟨h1, h2, -⟩ := jw_selector_terms q p hq0 hq1 hp0 hp1 ρ clus S α τ
  rw [(𝔇).E_congr (fun ω => tauM_eq_jwW q p ρ clus (wlinOutcome S α τ φ φ) ω), h, h1, h2]
  ring

/-- The closed form: `E[τ̂_m] − GATE = −φ (W − ρ W_in − (1 − ρ) tr S)/n`. With no self-weights
this is `bias_tauM_wlin` at `φ₁ = φ₀ = φ`. -/
theorem bias_jw_selector_closed (ρ : ℝ) (clus : U → C) (S : U → U → ℝ) (α τ : U → ℝ) (φ : ℝ) :
    (𝔇).E (tauM q p ρ clus (wlinOutcome S α τ φ φ)) - gate (wlinOutcome S α τ φ φ)
      = -φ * ((totW S - ρ * inW S clus - (1 - ρ) * trW S) / (Fintype.card U : ℝ)) := by
  rw [bias_jw_selector q p hq0 hq1 hp0 hp1,
    (jw_selector_terms q p hq0 hq1 hp0 hp1 ρ clus S 0 0).2.2]

/-- **The unbiasing weight with self-weights.** With [interference](hyp:hφ) in [a nonempty
population](hyp:hn), `mix:*` is unbiased exactly when `ρ (W_in − tr S) = W − tr S`: `ρ` is the
off-diagonal ratio `W°/W_in°`, as `clustersel.extrapolation.jw_rho` computes it. -/
theorem jw_selector_unbiased_iff (ρ : ℝ) (clus : U → C) (S : U → U → ℝ) (α τ : U → ℝ) (φ : ℝ)
    (hφ : φ ≠ 0) (hn : 0 < Fintype.card U) :
    (𝔇).E (tauM q p ρ clus (wlinOutcome S α τ φ φ)) = gate (wlinOutcome S α τ φ φ)
      ↔ ρ * (inW S clus - trW S) = totW S - trW S := by
  have h := bias_jw_selector_closed q p hq0 hq1 hp0 hp1 ρ clus S α τ φ
  have hn' : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  constructor
  · intro he
    rw [he, sub_self, eq_comm, mul_eq_zero, div_eq_zero_iff] at h
    rcases h with h | h | h
    · exact absurd (neg_eq_zero.mp h) hφ
    · linarith
    · exact absurd h hn'
  · intro he
    have : totW S - ρ * inW S clus - (1 - ρ) * trW S = 0 := by linarith
    rw [this, zero_div, mul_zero, sub_eq_zero] at h
    exact h

/-! ### `mix:train`: the weight from another graph -/

/-- **Bias of `mix:train`.** With [no self-weights](hyp:hv) in the truth's weights `v` and [a
nonzero within-cluster weight](hyp:hin), the mixed estimator with [any weight `ρ'`](hyp:ρ')
(e.g. Jiang & Wang's weight computed on the training graph) has bias `φ̄ W_in (ρ' − ρ*)/n`,
`ρ* = W/W_in` the truth's unbiasing weight: linear in `ρ' − ρ*`, for [baselines](hyp:α),
[heterogeneous direct effects](hyp:β) and [separate spillovers](hyp:φ₁,φ₀). -/
theorem bias_mixTrain (v : U → U → ℝ) (hv : ∀ i, v i i = 0) (α β : U → ℝ) (φ₁ φ₀ ρ' : ℝ)
    (clus : U → C) (hin : inW v clus ≠ 0) :
    (𝔇).E (tauM q p ρ' clus (wlinOutcome v α β φ₁ φ₀)) - gate (wlinOutcome v α β φ₁ φ₀)
      = phiBar p φ₁ φ₀ * inW v clus * (ρ' - jwRho v clus) / (Fintype.card U : ℝ) := by
  rw [bias_tauM_wlin q p hq0 hq1 hp0 hp1 v hv α β φ₁ φ₀ ρ' clus]
  unfold jwRho
  field_simp

/-- **`mix:train` is unbiased only at the truth's weight**: with [`φ̄ ≠ 0`](hyp:hφ), [a nonempty
population](hyp:hn) and [`W_in ≠ 0`](hyp:hin), the bias is zero iff `ρ' = ρ*`. -/
theorem bias_mixTrain_eq_zero_iff (v : U → U → ℝ) (hv : ∀ i, v i i = 0) (α β : U → ℝ)
    (φ₁ φ₀ ρ' : ℝ) (clus : U → C) (hin : inW v clus ≠ 0) (hφ : phiBar p φ₁ φ₀ ≠ 0)
    (hn : 0 < Fintype.card U) :
    (𝔇).E (tauM q p ρ' clus (wlinOutcome v α β φ₁ φ₀)) - gate (wlinOutcome v α β φ₁ φ₀) = 0
      ↔ ρ' = jwRho v clus := by
  rw [bias_mixTrain q p hq0 hq1 hp0 hp1 v hv α β φ₁ φ₀ ρ' clus hin]
  have hn' : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [div_eq_zero_iff, mul_eq_zero, mul_eq_zero, sub_eq_zero]
  constructor
  · rintro (((h | h) | h) | h)
    · exact absurd h hφ
    · exact absurd h hin
    · exact h
    · exact absurd h hn'
  · intro h; exact Or.inl (Or.inr h)

/-- **`mix:train` with row-normalized weights.** For [a truth graph without isolated
units](hyp:hN) on [a nonempty population](hyp:hn), the weight `ρ' = 1/(1 − b')` from a
training cut share [`b' ≠ 1`](hyp:hb') has bias `φ̄ (b' − b_n)/(1 − b')`, `b_n` the
clustering's cut share on the truth graph. It is zero iff the cut share did not move. -/
theorem bias_mixTrain_graph (G : Graph U) (clus : U → C) (α β : U → ℝ)
    (φ₁ φ₀ b' : ℝ) (hb' : b' ≠ 1) (hn : 0 < Fintype.card U) (hN : ∀ i, (G.N i).Nonempty) :
    (𝔇).E (tauM q p (1 / (1 - b')) clus (wlinOutcome (graphWeights G) α β φ₁ φ₀))
        - gate (wlinOutcome (graphWeights G) α β φ₁ φ₀)
      = phiBar p φ₁ φ₀ * (b' - G.bn clus) / (1 - b') := by
  rw [bias_tauM_wlin q p hq0 hq1 hp0 hp1 _ (graphWeights_diag G) α β φ₁ φ₀ _ clus,
    totW_graphWeights G hN, inW_graphWeights G clus hN]
  have hn' : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hb : 1 - b' ≠ 0 := sub_ne_zero.mpr (Ne.symm hb')
  field_simp
  ring

/-- `bias_mixTrain_graph` for the project's linear exposure model (`linearOutcome`). -/
theorem bias_mixTrain_linearOutcome (G : Graph U) (clus : U → C) (α : U → ℝ)
    (τd φ₁ φ₀ b' : ℝ) (hb' : b' ≠ 1) (hn : 0 < Fintype.card U) (hN : ∀ i, (G.N i).Nonempty) :
    (𝔇).E (tauM q p (1 / (1 - b')) clus (linearOutcome G α τd φ₁ φ₀))
        - gate (linearOutcome G α τd φ₁ φ₀)
      = phiBar p φ₁ φ₀ * (b' - G.bn clus) / (1 - b') := by
  rw [linearOutcome_eq_wlin]
  exact bias_mixTrain_graph q p hq0 hq1 hp0 hp1 G clus α _ φ₁ φ₀ b' hb' hn hN

end Moments

/-! ### Variance in the arm probability, without interference -/

/-- For [a treatment probability](hyp:p), [a clustering](hyp:clus) and [potential
outcomes](hyp:y1,y0), the [cluster-design variance `V_C`](goal)
`(1/n)² ∑_c p(1−p)(T_c(1)/p + T_c(0)/(1−p))²`: the Horvitz–Thompson variance when all `n` units
are cluster randomized (`var_tauHat_noInterference`). -/
noncomputable def vClus (p : ℝ) (clus : U → C) (y1 y0 : U → ℝ) : ℝ :=
  (1 / (Fintype.card U : ℝ)) ^ 2 * ∑ c, p * (1 - p) *
    (clusterTotal clus y1 c / p + clusterTotal clus y0 c / (1 - p)) ^ 2

/-- For [a treatment probability](hyp:p) and [potential outcomes](hyp:y1,y0), the
[Bernoulli-design variance `V_B`](goal) `(1/n)² ∑ᵢ p(1−p)(yᵢ(1)/p + yᵢ(0)/(1−p))²`: the
Horvitz–Thompson variance when all `n` units are randomized one by one. -/
noncomputable def vBern (p : ℝ) (y1 y0 : U → ℝ) : ℝ :=
  (1 / (Fintype.card U : ℝ)) ^ 2 * ∑ i, p * (1 - p) * (y1 i / p + y0 i / (1 - p)) ^ 2

/-- For [a clustering](hyp:clus) and [potential outcomes](hyp:y1,y0), the [split term
`T`](goal) `(1/n)² ∑_c (T_c(1) − T_c(0))²` of the cluster total effects. -/
noncomputable def tSplit (clus : U → C) (y1 y0 : U → ℝ) : ℝ :=
  (1 / (Fintype.card U : ℝ)) ^ 2 * ∑ c, (clusterTotal clus y1 c - clusterTotal clus y0 c) ^ 2

omit [DecidableEq U] in
lemma vClus_nonneg (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (clus : U → C) (y1 y0 : U → ℝ) :
    0 ≤ vClus p clus y1 y0 :=
  mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg hp0 (by linarith)) (sq_nonneg _))

omit [DecidableEq U] [Fintype C] [DecidableEq C] in
lemma vBern_nonneg (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (y1 y0 : U → ℝ) :
    0 ≤ vBern p y1 y0 :=
  mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg hp0 (by linarith)) (sq_nonneg _))

omit [DecidableEq U] in
lemma tSplit_nonneg (clus : U → C) (y1 y0 : U → ℝ) : 0 ≤ tSplit clus y1 y0 :=
  mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

omit [DecidableEq U] in
/-- `T = 0` when [every cluster's total effect is zero](hyp:h0) (e.g. `y1 = y0`, the null). -/
lemma tSplit_eq_zero (clus : U → C) (y1 y0 : U → ℝ)
    (h0 : ∀ c, clusterTotal clus y1 c = clusterTotal clus y0 c) : tSplit clus y1 y0 = 0 := by
  simp [tSplit, h0]

omit [DecidableEq U] in
/-- `V_C` of the pure effect `y₁ = 1`, `y₀ = 0` (outcome `Dᵢ`): `(1 − p)/p · η`, for [a nonzero
treatment probability](hyp:hp) and [a clustering](hyp:clus). -/
lemma vClus_effect (p : ℝ) (hp : p ≠ 0) (clus : U → C) :
    vClus p clus (fun _ => 1) (fun _ => 0) = (1 - p) / p * eta clus := by
  have h0 : ∀ c, clusterTotal clus (fun _ => (0 : ℝ)) c = 0 := fun c => by simp [clusterTotal]
  unfold vClus eta
  simp only [clusterTotal_one, h0, zero_div, add_zero]
  have hc : ∀ c, p * (1 - p) * ((clusterSize clus c : ℝ) / p) ^ 2
      = (1 - p) / p * (clusterSize clus c : ℝ) ^ 2 := by
    intro c; field_simp
  simp only [hc, ← Finset.mul_sum]
  ring

omit [DecidableEq U] [Fintype C] [DecidableEq C] in
/-- `V_B` of the pure effect: `(1 − p)/(np)`, for [a nonzero treatment probability](hyp:hp) and
[a nonempty population](hyp:hn). -/
lemma vBern_effect (p : ℝ) (hp : p ≠ 0) (hn : 0 < Fintype.card U) :
    vBern p (fun _ : U => (1 : ℝ)) (fun _ => 0) = (1 - p) / ((Fintype.card U : ℝ) * p) := by
  have hn' : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold vBern
  simp only [zero_div, add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

omit [DecidableEq U] in
/-- `T` of the pure effect: `η`, for [a clustering](hyp:clus). -/
lemma tSplit_effect (clus : U → C) : tSplit clus (fun _ => 1) (fun _ => 0) = eta clus := by
  have h0 : ∀ c, clusterTotal clus (fun _ => (0 : ℝ)) c = 0 := fun c => by simp [clusterTotal]
  unfold tSplit eta
  simp [clusterTotal_one, h0]

/-! #### Minimizing `A/f + B/(1 − f)` -/

/-- The [minimizer](goal) `√A/(√A + √B)` of `A/f + B/(1 − f)` on `(0, 1)`, for [the
coefficients](hyp:A,B). -/
noncomputable def optShare (A B : ℝ) : ℝ := Real.sqrt A / (Real.sqrt A + Real.sqrt B)

/-- `a²/f + b²/(1 − f) = (a + b)² + (a(1 − f) − b f)²/(f(1 − f))` for
[`f ∈ (0, 1)`](hyp:hf0,hf1). -/
lemma split_identity (a b f : ℝ) (hf0 : 0 < f) (hf1 : f < 1) :
    a ^ 2 / f + b ^ 2 / (1 - f) = (a + b) ^ 2 + (a * (1 - f) - b * f) ^ 2 / (f * (1 - f)) := by
  have hf : f ≠ 0 := hf0.ne'
  have hf' : 1 - f ≠ 0 := by linarith
  field_simp
  ring

/-- `A/f + B/(1 − f) = (√A + √B)² + (√A(1 − f) − √B f)²/(f(1 − f))` for [nonnegative
coefficients](hyp:hA,hB) and [`f ∈ (0, 1)`](hyp:hf0,hf1). -/
lemma objective_eq_min_add (A B f : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hf0 : 0 < f) (hf1 : f < 1) :
    A / f + B / (1 - f)
      = (Real.sqrt A + Real.sqrt B) ^ 2
        + (Real.sqrt A * (1 - f) - Real.sqrt B * f) ^ 2 / (f * (1 - f)) := by
  have h := split_identity (Real.sqrt A) (Real.sqrt B) f hf0 hf1
  rwa [Real.sq_sqrt hA, Real.sq_sqrt hB] at h

/-- **The minimum is attained only at `optShare`.** For [nonnegative coefficients](hyp:hA,hB),
[not both zero](hyp:hAB), and [`f ∈ (0, 1)`](hyp:hf0,hf1), `A/f + B/(1 − f) = (√A + √B)²`
iff `f = √A/(√A + √B)`. -/
lemma objective_eq_min_iff (A B f : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : 0 < A + B)
    (hf0 : 0 < f) (hf1 : f < 1) :
    A / f + B / (1 - f) = (Real.sqrt A + Real.sqrt B) ^ 2 ↔ f = optShare A B := by
  have hf1' : 0 < 1 - f := by linarith
  have hs : 0 < Real.sqrt A + Real.sqrt B := by
    rcases lt_or_eq_of_le hA with hA' | hA'
    · have := Real.sqrt_pos.mpr hA'
      have := Real.sqrt_nonneg B
      linarith
    · have hB' : 0 < B := by linarith
      have := Real.sqrt_pos.mpr hB'
      have := Real.sqrt_nonneg A
      linarith
  rw [objective_eq_min_add A B f hA hB hf0 hf1, add_eq_left, div_eq_zero_iff,
    pow_eq_zero_iff two_ne_zero, optShare, eq_div_iff hs.ne']
  have : f * (1 - f) ≠ 0 := (mul_pos hf0 hf1').ne'
  constructor
  · rintro (h | h)
    · linear_combination -h
    · exact absurd h this
  · intro h; left; linear_combination -h

/-- `optShare A B ∈ (0, 1)` for [positive coefficients](hyp:hA,hB), so the minimizer is an
interior arm probability. -/
lemma optShare_mem (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    0 < optShare A B ∧ optShare A B < 1 := by
  have hsa := Real.sqrt_pos.mpr hA
  have hsb := Real.sqrt_pos.mpr hB
  unfold optShare
  exact ⟨div_pos hsa (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- **When two minimizers agree.** For [positive coefficients](hyp:hA,hB,hA',hB'),
`optShare A B = optShare A' B'` iff `A B' = A' B`. -/
lemma optShare_eq_iff (A B A' B' : ℝ) (hA : 0 < A) (hB : 0 < B) (hA' : 0 < A') (hB' : 0 < B') :
    optShare A B = optShare A' B' ↔ A * B' = A' * B := by
  have hsa := Real.sqrt_pos.mpr hA
  have hsb := Real.sqrt_pos.mpr hB
  have hsa' := Real.sqrt_pos.mpr hA'
  have hsb' := Real.sqrt_pos.mpr hB'
  unfold optShare
  rw [div_eq_div_iff (by linarith) (by linarith)]
  have key : Real.sqrt A * (Real.sqrt A' + Real.sqrt B')
        = Real.sqrt A' * (Real.sqrt A + Real.sqrt B)
      ↔ Real.sqrt (A * B') = Real.sqrt (A' * B) := by
    rw [Real.sqrt_mul hA.le, Real.sqrt_mul hA'.le]
    constructor <;> intro h <;> linear_combination h
  rw [key, Real.sqrt_inj (mul_pos hA hB').le (mul_pos hA' hB).le]

/-! #### The coefficients and the two minimizers -/

/-- The [coefficient `A = ρ²(V_C + T)`](goal) of `1/q` in the variance, for [a
weight](hyp:ρ), [a treatment probability](hyp:p), [a clustering](hyp:clus) and [potential
outcomes](hyp:y1,y0). -/
noncomputable def jwA (p ρ : ℝ) (clus : U → C) (y1 y0 : U → ℝ) : ℝ :=
  ρ ^ 2 * (vClus p clus y1 y0 + tSplit clus y1 y0)

/-- The [coefficient `B = (1 − ρ)²(V_B + T)`](goal) of `1/(1 − q)` in the variance, for [a
weight](hyp:ρ), [a treatment probability](hyp:p), [a clustering](hyp:clus) and [potential
outcomes](hyp:y1,y0). -/
noncomputable def jwB (p ρ : ℝ) (clus : U → C) (y1 y0 : U → ℝ) : ℝ :=
  (1 - ρ) ^ 2 * (vBern p y1 y0 + tSplit clus y1 y0)

omit [DecidableEq U] in
lemma jwA_nonneg (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ρ : ℝ) (clus : U → C) (y1 y0 : U → ℝ) :
    0 ≤ jwA p ρ clus y1 y0 :=
  mul_nonneg (sq_nonneg _) (add_nonneg (vClus_nonneg p hp0 hp1 clus y1 y0)
    (tSplit_nonneg clus y1 y0))

omit [DecidableEq U] in
lemma jwB_nonneg (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ρ : ℝ) (clus : U → C) (y1 y0 : U → ℝ) :
    0 ≤ jwB p ρ clus y1 y0 :=
  mul_nonneg (sq_nonneg _) (add_nonneg (vBern_nonneg p hp0 hp1 y1 y0)
    (tSplit_nonneg clus y1 y0))

/-- The [optimal arm probability](goal) of Jiang & Wang's design without interference,
`q* = √A/(√A + √B)`, `A = ρ²(V_C + T)`, `B = (1 − ρ)²(V_B + T)`, for [a weight](hyp:ρ), [a
treatment probability](hyp:p), [a clustering](hyp:clus) and [potential outcomes](hyp:y1,y0). -/
noncomputable def jwShare (p ρ : ℝ) (clus : U → C) (y1 y0 : U → ℝ) : ℝ :=
  optShare (jwA p ρ clus y1 y0) (jwB p ρ clus y1 y0)

/-- The [realized-arm working variance](goal) `s₀² [(1 + k)² DE/f + k²/(1 − f)]` that
`clustersel.extrapolation.optimal_cluster_share` minimizes, for [the user-level
variance](hyp:s0sq), [the design effect](hyp:DE), [the correction factor](hyp:k) and [the
cluster-arm share](hyp:f). -/
noncomputable def workingVar (s0sq DE k f : ℝ) : ℝ :=
  s0sq * ((1 + k) ^ 2 * DE / f + k ^ 2 / (1 - f))

/-- The [working formula's minimizer](goal) `√(ρ² V_C)/(√(ρ² V_C) + √((1 − ρ)² V_B))`, for [a
weight](hyp:ρ), [a treatment probability](hyp:p), [a clustering](hyp:clus) and [potential
outcomes](hyp:y1,y0). -/
noncomputable def workingShare (p ρ : ℝ) (clus : U → C) (y1 y0 : U → ℝ) : ℝ :=
  optShare (ρ ^ 2 * vClus p clus y1 y0) ((1 - ρ) ^ 2 * vBern p y1 y0)

omit [DecidableEq U] in
/-- **The working minimizer is `optimal_cluster_share`'s `f*`.** For [`ρ ≥ 1`](hyp:hρ) (so
`k = ρ − 1 ≥ 0`) and [positive variances](hyp:hVC,hVB), `workingShare = √a/(√a + k)` with
`√a = (1 + k) √DE`, `DE = V_C/V_B`, as `optimal_cluster_share` computes it. -/
theorem workingShare_eq_optimal (p ρ : ℝ) (clus : U → C) (y1 y0 : U → ℝ) (hρ : 1 ≤ ρ)
    (hVC : 0 < vClus p clus y1 y0) (hVB : 0 < vBern p y1 y0) :
    workingShare p ρ clus y1 y0
      = (1 + (ρ - 1)) * Real.sqrt (vClus p clus y1 y0 / vBern p y1 y0)
        / ((1 + (ρ - 1)) * Real.sqrt (vClus p clus y1 y0 / vBern p y1 y0) + (ρ - 1)) := by
  unfold workingShare optShare
  have hsb := Real.sqrt_pos.mpr hVB
  have hsc := Real.sqrt_pos.mpr hVC
  have e1 : Real.sqrt (ρ ^ 2 * vClus p clus y1 y0) = ρ * Real.sqrt (vClus p clus y1 y0) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
  have e2 : Real.sqrt ((1 - ρ) ^ 2 * vBern p y1 y0) = (ρ - 1) * Real.sqrt (vBern p y1 y0) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_of_nonpos (by linarith)]
    ring
  rw [e1, e2, Real.sqrt_div hVC.le, show 1 + (ρ - 1) = ρ by ring]
  have h1 : 0 < ρ * Real.sqrt (vClus p clus y1 y0) + (ρ - 1) * Real.sqrt (vBern p y1 y0) := by
    have : 0 ≤ (ρ - 1) * Real.sqrt (vBern p y1 y0) := mul_nonneg (by linarith) hsb.le
    have : 0 < ρ * Real.sqrt (vClus p clus y1 y0) := mul_pos (by linarith) hsc
    linarith
  have h2 : 0 < ρ * (Real.sqrt (vClus p clus y1 y0) / Real.sqrt (vBern p y1 y0)) + (ρ - 1) := by
    have : 0 < ρ * (Real.sqrt (vClus p clus y1 y0) / Real.sqrt (vBern p y1 y0)) :=
      mul_pos (by linarith) (div_pos hsc hsb)
    linarith
  rw [div_eq_div_iff h1.ne' h2.ne']
  field_simp

omit [DecidableEq U] in
/-- **When the exact and working minimizers agree.** For [`ρ ∉ {0, 1}`](hyp:hρ0,hρ1) and
[positive variances](hyp:hVC,hVB), `q* = workingShare` iff `T (V_C − V_B) = 0`: only at the
null (`T = 0`) or without a design effect (`V_C = V_B`). -/
theorem jwShare_eq_workingShare_iff (p ρ : ℝ) (clus : U → C) (y1 y0 : U → ℝ) (hρ0 : ρ ≠ 0)
    (hρ1 : ρ ≠ 1) (hVC : 0 < vClus p clus y1 y0) (hVB : 0 < vBern p y1 y0) :
    jwShare p ρ clus y1 y0 = workingShare p ρ clus y1 y0
      ↔ tSplit clus y1 y0 * (vClus p clus y1 y0 - vBern p y1 y0) = 0 := by
  have hT := tSplit_nonneg clus y1 y0
  have hr : 0 < ρ ^ 2 := by positivity
  have hr' : 0 < (1 - ρ) ^ 2 := by
    have : 1 - ρ ≠ 0 := sub_ne_zero.mpr (Ne.symm hρ1)
    positivity
  unfold jwShare workingShare jwA jwB
  rw [optShare_eq_iff _ _ _ _ (mul_pos hr (by linarith)) (mul_pos hr' (by linarith))
    (mul_pos hr hVC) (mul_pos hr' hVB)]
  have hk : ρ ^ 2 * (1 - ρ) ^ 2 ≠ 0 := (mul_pos hr hr').ne'
  constructor
  · intro h
    have : ρ ^ 2 * (1 - ρ) ^ 2 * (tSplit clus y1 y0 * (vClus p clus y1 y0 - vBern p y1 y0))
        = 0 := by
      linear_combination -h
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' hk
    · exact h'
  · intro h
    linear_combination -(ρ ^ 2 * (1 - ρ) ^ 2) * h

/-! #### The exact design variance -/

section Variance

variable (q p : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 < p) (hp1 : p < 1)

local notation "𝔇" => mixedDesign (C := C) (U := U) q p hq0.le hq1.le hp0.le hp1.le

lemma var_tauC_noInt' (clus : U → C) (y1 y0 : U → ℝ) :
    (𝔇).Var (tauC q p clus (noInterference y1 y0))
      = (1 / q) * vClus p clus y1 y0 + ((1 - q) / q) * tSplit clus y1 y0 :=
  var_tauC_noInt q p hq0 hq1 hp0 hp1 clus y1 y0

lemma var_tauB_noInt' (clus : U → C) (y1 y0 : U → ℝ) :
    (𝔇).Var (tauB q p clus (noInterference y1 y0))
      = (1 / (1 - q)) * vBern p y1 y0 + (q / (1 - q)) * tSplit clus y1 y0 :=
  var_tauB_noInt q p hq0 hq1 hp0 hp1 clus y1 y0

lemma cov_tauC_tauB_noInt' (clus : U → C) (y1 y0 : U → ℝ) :
    (𝔇).Cov (tauC q p clus (noInterference y1 y0)) (tauB q p clus (noInterference y1 y0))
      = -tSplit clus y1 y0 :=
  cov_tauC_tauB_noInt q p hq0 hq1 hp0 hp1 clus y1 y0

/-- **Exact variance as a function of the arm probability.** Without interference, for [any
weight `ρ`](hyp:ρ), [clustering](hyp:clus) and [potential outcomes](hyp:y1,y0),
`Var τ̂_m = ρ² V_C/q + (1 − ρ)² V_B/(1 − q) + (ρ − q)² T/(q(1 − q))`. The first two terms are
the realized-arm working formula; the third is the price of drawing the split cluster by
cluster. -/
theorem var_tauM_noInt_q (ρ : ℝ) (clus : U → C) (y1 y0 : U → ℝ) :
    (𝔇).Var (tauM q p ρ clus (noInterference y1 y0))
      = ρ ^ 2 * vClus p clus y1 y0 / q + (1 - ρ) ^ 2 * vBern p y1 y0 / (1 - q)
        + (ρ - q) ^ 2 * tSplit clus y1 y0 / (q * (1 - q)) := by
  rw [var_tauM q p hq0 hq1 hp0 hp1, var_tauC_noInt' q p hq0 hq1 hp0 hp1,
    var_tauB_noInt' q p hq0 hq1 hp0 hp1, cov_tauC_tauB_noInt' q p hq0 hq1 hp0 hp1]
  have hq : q ≠ 0 := hq0.ne'
  have hq' : 1 - q ≠ 0 := by linarith
  field_simp
  ring

/-- The same variance as `ρ² (V_C + T)/q + (1 − ρ)² (V_B + T)/(1 − q) − T`: still of the form
`A/q + B/(1 − q) + const`. -/
theorem var_tauM_noInt_split (ρ : ℝ) (clus : U → C) (y1 y0 : U → ℝ) :
    (𝔇).Var (tauM q p ρ clus (noInterference y1 y0))
      = ρ ^ 2 * (vClus p clus y1 y0 + tSplit clus y1 y0) / q
        + (1 - ρ) ^ 2 * (vBern p y1 y0 + tSplit clus y1 y0) / (1 - q) - tSplit clus y1 y0 := by
  rw [var_tauM_noInt_q q p hq0 hq1 hp0 hp1]
  have hq : q ≠ 0 := hq0.ne'
  have hq' : 1 - q ≠ 0 := by linarith
  field_simp
  ring

/-- **The variance is its minimum plus a square.**
`Var τ̂_m = (√A + √B)² − T + (√A(1 − q) − √B q)²/(q(1 − q))`. -/
theorem var_tauM_noInt_eq_min_add (ρ : ℝ) (clus : U → C) (y1 y0 : U → ℝ) :
    (𝔇).Var (tauM q p ρ clus (noInterference y1 y0))
      = (Real.sqrt (jwA p ρ clus y1 y0) + Real.sqrt (jwB p ρ clus y1 y0)) ^ 2
          - tSplit clus y1 y0
        + (Real.sqrt (jwA p ρ clus y1 y0) * (1 - q) - Real.sqrt (jwB p ρ clus y1 y0) * q) ^ 2
          / (q * (1 - q)) := by
  rw [var_tauM_noInt_split q p hq0 hq1 hp0 hp1]
  have h := objective_eq_min_add (jwA p ρ clus y1 y0) (jwB p ρ clus y1 y0) q
    (jwA_nonneg p hp0.le hp1.le ρ clus y1 y0) (jwB_nonneg p hp0.le hp1.le ρ clus y1 y0) hq0 hq1
  unfold jwA jwB at h ⊢
  linarith

/-- **Lower bound in `q`.** `Var τ̂_m ≥ (√A + √B)² − T` for every arm probability. -/
theorem var_tauM_noInt_ge (ρ : ℝ) (clus : U → C) (y1 y0 : U → ℝ) :
    (Real.sqrt (jwA p ρ clus y1 y0) + Real.sqrt (jwB p ρ clus y1 y0)) ^ 2 - tSplit clus y1 y0
      ≤ (𝔇).Var (tauM q p ρ clus (noInterference y1 y0)) := by
  rw [var_tauM_noInt_eq_min_add q p hq0 hq1 hp0 hp1]
  have hq' : 0 < 1 - q := by linarith
  have : 0 ≤ (Real.sqrt (jwA p ρ clus y1 y0) * (1 - q) - Real.sqrt (jwB p ρ clus y1 y0) * q) ^ 2
      / (q * (1 - q)) := by positivity
  linarith

/-- **The exact minimizer.** If [`A + B > 0`](hyp:hAB), the variance equals its lower bound
`(√A + √B)² − T` iff `q = q*`: the minimizer is unique. With `A, B > 0` it lies in `(0, 1)`
(`optShare_mem`). -/
theorem var_tauM_noInt_eq_min_iff (ρ : ℝ) (clus : U → C) (y1 y0 : U → ℝ)
    (hAB : 0 < jwA p ρ clus y1 y0 + jwB p ρ clus y1 y0) :
    (𝔇).Var (tauM q p ρ clus (noInterference y1 y0))
        = (Real.sqrt (jwA p ρ clus y1 y0) + Real.sqrt (jwB p ρ clus y1 y0)) ^ 2
          - tSplit clus y1 y0
      ↔ q = jwShare p ρ clus y1 y0 := by
  rw [jwShare, ← objective_eq_min_iff _ _ q (jwA_nonneg p hp0.le hp1.le ρ clus y1 y0)
      (jwB_nonneg p hp0.le hp1.le ρ clus y1 y0) hAB hq0 hq1,
    var_tauM_noInt_split q p hq0 hq1 hp0 hp1]
  unfold jwA jwB
  constructor <;> intro h <;> linarith

/-- **The exact variance is the working formula plus the split term.** With `k = ρ − 1`,
`s₀² = V_B` ([nonzero](hyp:hVB)) and `DE = V_C/V_B`,
`Var τ̂_m = s₀²[(1 + k)² DE/q + k²/(1 − q)] + (ρ − q)² T/(q(1 − q))`. -/
theorem var_tauM_noInt_eq_working (ρ : ℝ) (clus : U → C) (y1 y0 : U → ℝ)
    (hVB : vBern p y1 y0 ≠ 0) :
    (𝔇).Var (tauM q p ρ clus (noInterference y1 y0))
      = workingVar (vBern p y1 y0) (vClus p clus y1 y0 / vBern p y1 y0) (ρ - 1) q
        + (ρ - q) ^ 2 * tSplit clus y1 y0 / (q * (1 - q)) := by
  rw [var_tauM_noInt_q q p hq0 hq1 hp0 hp1]
  unfold workingVar
  have hq : q ≠ 0 := hq0.ne'
  have hq' : 1 - q ≠ 0 := by linarith
  field_simp
  ring

/-- **At the null the working formula is exact.** If [every cluster's total effect is
zero](hyp:h0) (e.g. `y1 = y0`: the code's plug-in variance of the residuals), the variance is
exactly `s₀²[(1 + k)² DE/q + k²/(1 − q)]` with `k = ρ − 1`, `s₀² = V_B`, `DE = V_C/V_B`. -/
theorem var_tauM_null (ρ : ℝ) (clus : U → C) (y1 y0 : U → ℝ)
    (h0 : ∀ c, clusterTotal clus y1 c = clusterTotal clus y0 c) (hVB : vBern p y1 y0 ≠ 0) :
    (𝔇).Var (tauM q p ρ clus (noInterference y1 y0))
      = workingVar (vBern p y1 y0) (vClus p clus y1 y0 / vBern p y1 y0) (ρ - 1) q := by
  rw [var_tauM_noInt_eq_working q p hq0 hq1 hp0 hp1 ρ clus y1 y0 hVB,
    tSplit_eq_zero clus y1 y0 h0]
  simp

/-- **The working minimizer is strictly suboptimal away from the null.** If [`q` is the working
formula's minimizer](hyp:hq) while [`q* ≠ q`](hyp:hne) (by `jwShare_eq_workingShare_iff`, when
`T (V_C − V_B) ≠ 0`), and [`A + B > 0`](hyp:hAB), the exact variance at `q` is strictly above
its minimum. -/
theorem var_at_workingShare_gt (ρ : ℝ) (clus : U → C) (y1 y0 : U → ℝ)
    (hAB : 0 < jwA p ρ clus y1 y0 + jwB p ρ clus y1 y0) (hq : q = workingShare p ρ clus y1 y0)
    (hne : jwShare p ρ clus y1 y0 ≠ workingShare p ρ clus y1 y0) :
    (Real.sqrt (jwA p ρ clus y1 y0) + Real.sqrt (jwB p ρ clus y1 y0)) ^ 2 - tSplit clus y1 y0
      < (𝔇).Var (tauM q p ρ clus (noInterference y1 y0)) := by
  refine lt_of_le_of_ne (var_tauM_noInt_ge q p hq0 hq1 hp0 hp1 ρ clus y1 y0) fun h => hne ?_
  rw [← hq]
  exact ((var_tauM_noInt_eq_min_iff q p hq0 hq1 hp0 hp1 ρ clus y1 y0 hAB).mp h.symm).symm

/-- **The variance of `w'D`** (a constant direct effect `τ` adds `τ²` times it):
`Var(w'D) = ρ² η/(pq) + (1 − ρ)²((1 − p)/(np) + η)/(1 − q) − η`, `η = (1/n²) ∑_c n_c²`, for [a
nonempty population](hyp:hn). This is `clustersel.extrapolation.jw_effect_variance`. Here
`T = η > 0`: the effect variance always carries the split term. -/
theorem var_wD (ρ : ℝ) (clus : U → C) (hn : 0 < Fintype.card U) :
    (𝔇).Var (tauM q p ρ clus (noInterference (fun _ => 1) (fun _ => 0)))
      = ρ ^ 2 * eta clus / (p * q)
        + (1 - ρ) ^ 2 * ((1 - p) / ((Fintype.card U : ℝ) * p) + eta clus) / (1 - q)
        - eta clus := by
  rw [var_tauM_noInt_split q p hq0 hq1 hp0 hp1, vClus_effect p hp0.ne' clus,
    vBern_effect p hp0.ne' hn, tSplit_effect clus]
  have hp : p ≠ 0 := hp0.ne'
  have hq : q ≠ 0 := hq0.ne'
  have hq' : 1 - q ≠ 0 := by linarith
  field_simp
  ring

/-- **The variance blows up as `q → 1`:** `Var τ̂_m ≥ (1 − ρ)² V_B/(1 − q)`. -/
theorem var_tauM_noInt_ge_bern (ρ : ℝ) (clus : U → C) (y1 y0 : U → ℝ) :
    (1 - ρ) ^ 2 * vBern p y1 y0 / (1 - q) ≤ (𝔇).Var (tauM q p ρ clus (noInterference y1 y0)) := by
  rw [var_tauM_noInt_q q p hq0 hq1 hp0 hp1]
  have hq' : 0 < 1 - q := by linarith
  have := vClus_nonneg p hp0.le hp1.le clus y1 y0
  have := tSplit_nonneg clus y1 y0
  have : 0 ≤ ρ ^ 2 * vClus p clus y1 y0 / q := by positivity
  have : 0 ≤ (ρ - q) ^ 2 * tSplit clus y1 y0 / (q * (1 - q)) := by positivity
  linarith

/-- **The variance blows up as `q → 0`:** `Var τ̂_m ≥ ρ² V_C/q`. -/
theorem var_tauM_noInt_ge_clus (ρ : ℝ) (clus : U → C) (y1 y0 : U → ℝ) :
    ρ ^ 2 * vClus p clus y1 y0 / q ≤ (𝔇).Var (tauM q p ρ clus (noInterference y1 y0)) := by
  rw [var_tauM_noInt_q q p hq0 hq1 hp0 hp1]
  have hq' : 0 < 1 - q := by linarith
  have := vBern_nonneg p hp0.le hp1.le y1 y0
  have := tSplit_nonneg clus y1 y0
  have : 0 ≤ (1 - ρ) ^ 2 * vBern p y1 y0 / (1 - q) := by positivity
  have : 0 ≤ (ρ - q) ^ 2 * tSplit clus y1 y0 / (q * (1 - q)) := by positivity
  linarith

end Variance

/-! ### Expected variance under cluster random effects -/

section RandomEffects

variable {Ω : Type*} [Fintype Ω]

omit [Fintype U] [Fintype C] [DecidableEq C] in
/-- Second moment of one unit's Horvitz–Thompson value under the random-effects model, for
[a clustering](hyp:clus), [a noise design](hyp:N), [cluster effects](hyp:u), [unit
effects](hyp:e), [levels](hyp:m1,m0) and [a treatment probability in `(0, 1)`](hyp:hp0,hp1). -/
lemma E_unit_term_sq (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (clus : U → C) (N : FiniteDesign Ω)
    (u : C → Ω → ℝ) (e : U → Ω → ℝ) (σu2 σe2 m1 m0 : ℝ) (hre : RandomEffects N u e σu2 σe2)
    (i : U) :
    N.E (fun ω => (reOutcome clus m1 u e ω i / p + reOutcome clus m0 u e ω i / (1 - p)) ^ 2)
      = (m1 / p + m0 / (1 - p)) ^ 2 + (σu2 + σe2) / (p * (1 - p)) ^ 2 := by
  have hp : p ≠ 0 := hp0.ne'
  have h1p : 1 - p ≠ 0 := by linarith
  have hpt : ∀ ω, (reOutcome clus m1 u e ω i / p + reOutcome clus m0 u e ω i / (1 - p)) ^ 2
      = (m1 / p + m0 / (1 - p)) ^ 2
        + (2 * (m1 / p + m0 / (1 - p)) / (p * (1 - p))) * u (clus i) ω
        + (2 * (m1 / p + m0 / (1 - p)) / (p * (1 - p))) * e i ω
        + (1 / (p * (1 - p)) ^ 2) * (u (clus i) ω * u (clus i) ω)
        + (2 / (p * (1 - p)) ^ 2) * (u (clus i) ω * e i ω)
        + (1 / (p * (1 - p)) ^ 2) * (e i ω * e i ω) := by
    intro ω
    simp only [reOutcome]
    field_simp
    ring
  rw [N.E_congr hpt]
  simp only [FiniteDesign.E_add, FiniteDesign.E_const_mul, FiniteDesign.E_const, hre.u_mean,
    hre.e_mean, hre.u_cov, hre.ue_cov, hre.e_cov, if_true]
  field_simp
  ring

variable (q p : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 < p) (hp1 : p < 1)

local notation "𝔇" => mixedDesign (C := C) (U := U) q p hq0.le hq1.le hp0.le hp1.le

/-- **Expected variance under cluster random effects.** Let outcomes be
`Yᵢ(d) = m_d + u_{c(i)} + eᵢ` with [the random-effects moment conditions](hyp:hre). Averaged over
the outcome noise, the variance of the mixed estimator is
`ρ²(E V_C + T)/q + (1 − ρ)²(E V_B + T)/(1 − q) − T`, with
`E V_C = (1/n)² ∑_c [p(1−p) n_c² L² + (n_c² σu² + n_c σe²)/(p(1−p))]`,
`E V_B = (1/n)² n [p(1−p) L² + (σu² + σe²)/(p(1−p))]`, `L = m₁/p + m₀/(1−p)` and
`T = (m₁ − m₀)² η`. -/
theorem E_var_tauM_randomEffects (ρ : ℝ) (clus : U → C) (N : FiniteDesign Ω) (u : C → Ω → ℝ)
    (e : U → Ω → ℝ) (σu2 σe2 m1 m0 : ℝ) (hre : RandomEffects N u e σu2 σe2) :
    N.E (fun ω => (𝔇).Var (tauM q p ρ clus
        (noInterference (reOutcome clus m1 u e ω) (reOutcome clus m0 u e ω))))
      = ρ ^ 2 * ((1 / (Fintype.card U : ℝ)) ^ 2 * ∑ c,
            (p * (1 - p) * (clusterSize clus c : ℝ) ^ 2 * (m1 / p + m0 / (1 - p)) ^ 2
              + ((clusterSize clus c : ℝ) ^ 2 * σu2 + (clusterSize clus c : ℝ) * σe2)
                / (p * (1 - p)))
            + (m1 - m0) ^ 2 * eta clus) / q
        + (1 - ρ) ^ 2 * ((1 / (Fintype.card U : ℝ)) ^ 2 * ((Fintype.card U : ℝ) *
            (p * (1 - p) * (m1 / p + m0 / (1 - p)) ^ 2 + (σu2 + σe2) / (p * (1 - p))))
            + (m1 - m0) ^ 2 * eta clus) / (1 - q)
        - (m1 - m0) ^ 2 * eta clus := by
  have hp : p ≠ 0 := hp0.ne'
  have h1p : 1 - p ≠ 0 := by linarith
  have hq : q ≠ 0 := hq0.ne'
  have hq' : 1 - q ≠ 0 := by linarith
  -- the split term does not depend on the noise
  have hT : ∀ ω, tSplit clus (reOutcome clus m1 u e ω) (reOutcome clus m0 u e ω)
      = (m1 - m0) ^ 2 * eta clus := by
    intro ω
    unfold tSplit eta
    simp only [clusterTotal_reOutcome]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  -- `V_C` is the cluster-design Horvitz–Thompson variance
  have hC : N.E (fun ω => vClus p clus (reOutcome clus m1 u e ω) (reOutcome clus m0 u e ω))
      = (1 / (Fintype.card U : ℝ)) ^ 2 * ∑ c,
          (p * (1 - p) * (clusterSize clus c : ℝ) ^ 2 * (m1 / p + m0 / (1 - p)) ^ 2
            + ((clusterSize clus c : ℝ) ^ 2 * σu2 + (clusterSize clus c : ℝ) * σe2)
              / (p * (1 - p))) := by
    rw [← E_var_tauHat_randomEffects clus N u e σu2 σe2 m1 m0 p hp0 hp1 hre]
    refine N.E_congr fun ω => ?_
    rw [var_tauHat_noInterference clus p hp0 hp1]
    rfl
  have hB : N.E (fun ω => vBern p (reOutcome clus m1 u e ω) (reOutcome clus m0 u e ω))
      = (1 / (Fintype.card U : ℝ)) ^ 2 * ((Fintype.card U : ℝ) *
          (p * (1 - p) * (m1 / p + m0 / (1 - p)) ^ 2 + (σu2 + σe2) / (p * (1 - p)))) := by
    unfold vBern
    rw [FiniteDesign.E_const_mul, FiniteDesign.E_sum]
    have hi : ∀ i ∈ (univ : Finset U), N.E (fun ω => p * (1 - p) *
        (reOutcome clus m1 u e ω i / p + reOutcome clus m0 u e ω i / (1 - p)) ^ 2)
        = p * (1 - p) * (m1 / p + m0 / (1 - p)) ^ 2 + (σu2 + σe2) / (p * (1 - p)) := by
      intro i _
      rw [FiniteDesign.E_const_mul, E_unit_term_sq p hp0 hp1 clus N u e σu2 σe2 m1 m0 hre i]
      field_simp
    rw [Finset.sum_congr rfl hi, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hpt : ∀ ω, (𝔇).Var (tauM q p ρ clus
      (noInterference (reOutcome clus m1 u e ω) (reOutcome clus m0 u e ω)))
      = (ρ ^ 2 / q) * vClus p clus (reOutcome clus m1 u e ω) (reOutcome clus m0 u e ω)
        + ((1 - ρ) ^ 2 / (1 - q)) * vBern p (reOutcome clus m1 u e ω) (reOutcome clus m0 u e ω)
        + (ρ ^ 2 / q + (1 - ρ) ^ 2 / (1 - q) - 1) * ((m1 - m0) ^ 2 * eta clus) := by
    intro ω
    rw [var_tauM_noInt_split q p hq0 hq1 hp0 hp1, hT ω]
    ring
  rw [N.E_congr hpt]
  simp only [FiniteDesign.E_add, FiniteDesign.E_const_mul, FiniteDesign.E_const]
  rw [hC, hB]
  ring

/-- **Under mean-zero cluster random effects the working formula is exact.** With levels
`m₁ = m₀ = 0` (no effect), [positive total variance](hyp:hσ) and [a nonempty
population](hyp:hU), the expected variance of the mixed estimator is exactly
`s₀²[(1 + k)² DE/q + k²/(1 − q)]` with `k = ρ − 1`, `s₀² = σ²/(n p(1 − p))`,
`σ² = σu² + σe²`, and the design effect `DE = 1 + ICC (m_w − 1)`, `m_w = ∑ n_c²/n`. So
`optimal_cluster_share`'s `f*` minimizes the expected variance exactly. -/
theorem E_var_tauM_re_null (ρ : ℝ) (clus : U → C) (N : FiniteDesign Ω) (u : C → Ω → ℝ)
    (e : U → Ω → ℝ) (σu2 σe2 : ℝ) (hre : RandomEffects N u e σu2 σe2) (hσ : 0 < σu2 + σe2)
    (hU : 0 < Fintype.card U) :
    N.E (fun ω => (𝔇).Var (tauM q p ρ clus
        (noInterference (reOutcome clus 0 u e ω) (reOutcome clus 0 u e ω))))
      = workingVar ((σu2 + σe2) / ((Fintype.card U : ℝ) * (p * (1 - p))))
          (1 + σu2 / (σu2 + σe2) *
            ((∑ c, (clusterSize clus c : ℝ) ^ 2) / (Fintype.card U : ℝ) - 1)) (ρ - 1) q := by
  rw [E_var_tauM_randomEffects q p hq0 hq1 hp0 hp1 ρ clus N u e σu2 σe2 0 0 hre]
  have hp : p ≠ 0 := hp0.ne'
  have h1p : 1 - p ≠ 0 := by linarith
  have hq : q ≠ 0 := hq0.ne'
  have hq' : 1 - q ≠ 0 := by linarith
  have hn : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast hU.ne'
  have hσ' : σu2 + σe2 ≠ 0 := hσ.ne'
  have hsizes : ∑ c, (clusterSize clus c : ℝ) = Fintype.card U := by
    have := Finset.card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := clus)
      (fun _ _ => Finset.mem_univ _)
    simp only [clusterSize]
    exact_mod_cast this.symm
  simp only [zero_div, add_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, zero_mul, zero_add]
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hsizes]
  unfold workingVar
  field_simp
  ring

end RandomEffects

omit [DecidableEq U] [Fintype C] [DecidableEq C] in
/-- **At `q = 1`** the Bernoulli arm divides by `n(1 − q) = 0`; Lean's junk value `1/0 = 0`
makes `τ̂_m = ρ τ̂_c` on every draw. Only `ρ = 1` (Horvitz–Thompson) is meaningful there. -/
lemma tauM_at_one (p ρ : ℝ) (clus : U → C) (μ : U → (U → Bool) → ℝ) (ω : Site C U → Bool) :
    tauM 1 p ρ clus μ ω = ρ * tauC 1 p clus μ ω := by
  simp [tauM, tauB]

/-! ### The minimax-MSE weight (`mix:mse`)

The family `τ̂(ρ) = ρ τ̂_c + (1 − ρ) τ̂_b` for a free weight `ρ` (`ρ*` is Jiang & Wang's unbiased
weight, `ρ = 1` the cluster arm alone). Its bias is affine in `ρ` and its variance quadratic
(`var_tauM`), so its MSE is a quadratic in `ρ`. -/

/-- The [arm quadratic](goal) `ρ² a + (1 − ρ)² b + 2ρ(1 − ρ) c`: the variance of
`ρ X + (1 − ρ) Y` when `X`, `Y` have [variances `a`, `b`](hyp:a,b) and [covariance `c`](hyp:c),
at [a weight](hyp:ρ). -/
def armQuad (a b c ρ : ℝ) : ℝ := ρ ^ 2 * a + (1 - ρ) ^ 2 * b + 2 * ρ * (1 - ρ) * c

/-- The [MSE quadratic](goal) `φ² β² (ρ − ρ*)² + ρ² a + (1 − ρ)² b + 2ρ(1 − ρ) c` for [a
spillover](hyp:φ), [a bias slope](hyp:β), [the unbiased weight](hyp:ρs), [arm variances and
covariance](hyp:a,b,c) and [a weight](hyp:ρ). With `φ = φ_max` it is the worst case over
`|φ̄| ≤ φ_max` (`mixMSE_isGreatest`). -/
def mixMSE (φ β ρs a b c ρ : ℝ) : ℝ := φ ^ 2 * β ^ 2 * (ρ - ρs) ^ 2 + armQuad a b c ρ

/-- The [minimax weight](goal)
`ρ_opt = (φ² β² ρ* + b − c)/(φ² β² + a + b − 2c)`, the minimizer of `mixMSE` in `ρ`, for [a
spillover bound](hyp:φ), [a bias slope](hyp:β), [the unbiased weight](hyp:ρs) and [arm variances
and covariance](hyp:a,b,c). This is `clustersel.extrapolation.jw_minimax_rho_symmetric`. -/
noncomputable def rhoOpt (φ β ρs a b c : ℝ) : ℝ :=
  (φ ^ 2 * β ^ 2 * ρs + b - c) / (φ ^ 2 * β ^ 2 + a + b - 2 * c)

/-- **The worst case over `|φ̄| ≤ φ_max` is at the bound.** For [`φ_max ≥ 0`](hyp:hφ), the
largest MSE over spillovers in `[−φ_max, φ_max]` with a variance that does not depend on the
spillover is `mixMSE φ_max`. -/
theorem mixMSE_isGreatest (φm β ρs a b c ρ : ℝ) (hφ : 0 ≤ φm) :
    IsGreatest ((fun φ => mixMSE φ β ρs a b c ρ) '' Set.Icc (-φm) φm) (mixMSE φm β ρs a b c ρ) := by
  refine ⟨⟨φm, ⟨by linarith, le_refl _⟩, rfl⟩, ?_⟩
  rintro _ ⟨φ, ⟨h1, h2⟩, rfl⟩
  have hsq : φ ^ 2 ≤ φm ^ 2 := sq_le_sq' h1 h2
  have hX : 0 ≤ β ^ 2 * (ρ - ρs) ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_right hsq hX
  simp only [mixMSE]
  nlinarith

/-- **Vertex form.** With `D = φ² β² + a + b − 2c` [nonzero](hyp:hD),
`mixMSE(ρ) = D (ρ − ρ_opt)² + mixMSE(ρ_opt)`. -/
theorem mixMSE_eq_vertex (φ β ρs a b c ρ : ℝ) (hD : φ ^ 2 * β ^ 2 + a + b - 2 * c ≠ 0) :
    mixMSE φ β ρs a b c ρ
      = (φ ^ 2 * β ^ 2 + a + b - 2 * c) * (ρ - rhoOpt φ β ρs a b c) ^ 2
        + mixMSE φ β ρs a b c (rhoOpt φ β ρs a b c) := by
  unfold mixMSE armQuad rhoOpt
  field_simp
  ring

/-- **`ρ_opt` is the minimax weight.** If [`D > 0`](hyp:hD), `ρ_opt` minimizes `mixMSE`. -/
theorem mixMSE_rhoOpt_le (φ β ρs a b c ρ : ℝ) (hD : 0 < φ ^ 2 * β ^ 2 + a + b - 2 * c) :
    mixMSE φ β ρs a b c (rhoOpt φ β ρs a b c) ≤ mixMSE φ β ρs a b c ρ := by
  rw [mixMSE_eq_vertex φ β ρs a b c ρ hD.ne']
  have : 0 ≤ (φ ^ 2 * β ^ 2 + a + b - 2 * c) * (ρ - rhoOpt φ β ρs a b c) ^ 2 := by positivity
  linarith

/-- **The minimizer is unique.** If [`D > 0`](hyp:hD), `mixMSE(ρ) = mixMSE(ρ_opt)` iff
`ρ = ρ_opt`. -/
theorem mixMSE_eq_min_iff (φ β ρs a b c ρ : ℝ) (hD : 0 < φ ^ 2 * β ^ 2 + a + b - 2 * c) :
    mixMSE φ β ρs a b c ρ = mixMSE φ β ρs a b c (rhoOpt φ β ρs a b c)
      ↔ ρ = rhoOpt φ β ρs a b c := by
  rw [mixMSE_eq_vertex φ β ρs a b c ρ hD.ne']
  constructor
  · intro h
    have : (φ ^ 2 * β ^ 2 + a + b - 2 * c) * (ρ - rhoOpt φ β ρs a b c) ^ 2 = 0 := by linarith
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' hD.ne'
    · exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h')
  · intro h; rw [h, sub_self]; ring

/-- `ρ_opt` does at least as well as Jiang & Wang's unbiased weight `ρ*` ([`D > 0`](hyp:hD)). -/
theorem mixMSE_rhoOpt_le_rhoStar (φ β ρs a b c : ℝ) (hD : 0 < φ ^ 2 * β ^ 2 + a + b - 2 * c) :
    mixMSE φ β ρs a b c (rhoOpt φ β ρs a b c) ≤ mixMSE φ β ρs a b c ρs :=
  mixMSE_rhoOpt_le φ β ρs a b c ρs hD

/-- `ρ_opt` does at least as well as the cluster arm alone, `ρ = 1` ([`D > 0`](hyp:hD)). -/
theorem mixMSE_rhoOpt_le_one (φ β ρs a b c : ℝ) (hD : 0 < φ ^ 2 * β ^ 2 + a + b - 2 * c) :
    mixMSE φ β ρs a b c (rhoOpt φ β ρs a b c) ≤ mixMSE φ β ρs a b c 1 :=
  mixMSE_rhoOpt_le φ β ρs a b c 1 hD

/-- At `φ_max = 0`, `ρ_opt = (b − c)/(a + b − 2c)`: the variance minimizer. -/
theorem rhoOpt_zero (β ρs a b c : ℝ) : rhoOpt 0 β ρs a b c = (b - c) / (a + b - 2 * c) := by
  simp [rhoOpt]

/-- **Shrinkage form.** With [`a + b − 2c > 0`](hyp:hV) and [`φβ ≠ 0`](hyp:hφβ), `ρ_opt` is the
convex combination `λ ρ* + (1 − λ) ρ_V` of the unbiased weight and the variance minimizer
`ρ_V = (b − c)/(a + b − 2c)`, with `λ = φ²β²/(φ²β² + a + b − 2c) ∈ (0, 1)`. -/
theorem rhoOpt_eq_convex (φ β ρs a b c : ℝ) (hV : 0 < a + b - 2 * c) :
    rhoOpt φ β ρs a b c
      = (φ ^ 2 * β ^ 2 / (φ ^ 2 * β ^ 2 + a + b - 2 * c)) * ρs
        + (1 - φ ^ 2 * β ^ 2 / (φ ^ 2 * β ^ 2 + a + b - 2 * c)) * ((b - c) / (a + b - 2 * c)) := by
  have hk : 0 ≤ φ ^ 2 * β ^ 2 := by positivity
  have hD : φ ^ 2 * β ^ 2 + a + b - 2 * c ≠ 0 := by linarith
  have hV' : a + b - 2 * c ≠ 0 := hV.ne'
  have e : 1 - φ ^ 2 * β ^ 2 / (φ ^ 2 * β ^ 2 + a + b - 2 * c)
      = (a + b - 2 * c) / (φ ^ 2 * β ^ 2 + a + b - 2 * c) := by
    rw [eq_div_iff hD, sub_mul, div_mul_cancel₀ _ hD]; ring
  unfold rhoOpt
  rw [e, div_mul_div_comm, mul_comm (a + b - 2 * c) (b - c), mul_div_mul_right _ _ hV',
    div_mul_eq_mul_div, ← add_div]
  congr 1
  ring

/-- **With a variance that grows with the spillover, `ρ_opt` need not tend to `ρ*`.** If the arm
variances are `a + φ² w_a`, `b + φ² w_b`, `c + φ² w_c` (the spillover variance `φ² Var(w'SD)`),
then as `φ_max → ∞`, `ρ_opt → (β² ρ* + w_b − w_c)/(β² + w_a + w_b − 2w_c)` when [the limit
denominator is nonzero](hyp:hZ). -/
theorem tendsto_rhoOpt_spill (β ρs a b c wa wb wc : ℝ)
    (hZ : β ^ 2 + wa + wb - 2 * wc ≠ 0) :
    Filter.Tendsto (fun φ => rhoOpt φ β ρs (a + φ ^ 2 * wa) (b + φ ^ 2 * wb) (c + φ ^ 2 * wc))
      Filter.atTop
      (nhds ((β ^ 2 * ρs + wb - wc) / (β ^ 2 + wa + wb - 2 * wc))) := by
  set X := β ^ 2 * ρs + wb - wc with hX
  set Z := β ^ 2 + wa + wb - 2 * wc with hZdef
  have hev : ∀ᶠ φ in Filter.atTop,
      (X + (b - c) * (φ ^ 2)⁻¹) / (Z + (a + b - 2 * c) * (φ ^ 2)⁻¹)
        = rhoOpt φ β ρs (a + φ ^ 2 * wa) (b + φ ^ 2 * wb) (c + φ ^ 2 * wc) := by
    filter_upwards [Filter.eventually_gt_atTop 0] with φ hφ
    have h2 : φ ^ 2 ≠ 0 := by positivity
    have hN : X + (b - c) * (φ ^ 2)⁻¹ = (φ ^ 2 * X + (b - c)) * (φ ^ 2)⁻¹ := by
      field_simp
    have hDn : Z + (a + b - 2 * c) * (φ ^ 2)⁻¹
        = (φ ^ 2 * Z + (a + b - 2 * c)) * (φ ^ 2)⁻¹ := by
      field_simp
    rw [hN, hDn, mul_div_mul_right _ _ (inv_ne_zero h2)]
    unfold rhoOpt
    congr 1 <;> ring
  have hinv : Filter.Tendsto (fun φ : ℝ => (φ ^ 2)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (Filter.tendsto_pow_atTop two_ne_zero)
  have h1 := (tendsto_const_nhds (x := X)).add (hinv.const_mul (b - c))
  have h2 := (tendsto_const_nhds (x := Z)).add (hinv.const_mul (a + b - 2 * c))
  simp only [mul_zero, add_zero] at h1 h2
  exact (h1.div h2 hZ).congr' hev

/-- **With a variance that does not depend on the spillover, `ρ_opt → ρ*`** as `φ_max → ∞`,
for [`β ≠ 0`](hyp:hβ). -/
theorem tendsto_rhoOpt (β ρs a b c : ℝ) (hβ : β ≠ 0) :
    Filter.Tendsto (fun φ => rhoOpt φ β ρs a b c) Filter.atTop (nhds ρs) := by
  have h := tendsto_rhoOpt_spill β ρs a b c 0 0 0 (by simp; positivity)
  simp only [mul_zero, add_zero, sub_zero] at h
  rwa [mul_div_cancel_left₀ _ (pow_ne_zero 2 hβ)] at h

/-- The spillover-variance limit equals `ρ*` only if `w_b − w_c = ρ* (w_a + w_b − 2w_c)`, i.e.
`ρ*` also minimizes the spillover variance ([`Z ≠ 0`](hyp:hZ)). -/
theorem rhoOpt_spill_limit_eq_iff (β ρs wa wb wc : ℝ) (hZ : β ^ 2 + wa + wb - 2 * wc ≠ 0) :
    (β ^ 2 * ρs + wb - wc) / (β ^ 2 + wa + wb - 2 * wc) = ρs
      ↔ wb - wc = ρs * (wa + wb - 2 * wc) := by
  rw [div_eq_iff hZ]
  constructor <;> intro h <;> linarith

/-! #### The design: bias affine in `ρ`, MSE quadratic in `ρ` -/

/-- The [bias slope `β = W_in/n`](goal) of [weights](hyp:v) under [a clustering](hyp:clus):
`E τ̂(ρ) − GATE = φ̄ β (ρ − ρ*)` (`bias_tauM_affine`). -/
noncomputable def jwBeta (v : U → U → ℝ) (clus : U → C) : ℝ := inW v clus / (Fintype.card U : ℝ)

omit [Fintype C] in
/-- With row-normalized weights and [no isolated units](hyp:hN), `β = 1 − b_n`. -/
lemma jwBeta_graphWeights (G : Graph U) (clus : U → C) (hn : 0 < Fintype.card U)
    (hN : ∀ i, (G.N i).Nonempty) : jwBeta (graphWeights G) clus = 1 - G.bn clus := by
  have hn' : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold jwBeta
  rw [inW_graphWeights G clus hN]
  field_simp

omit [DecidableEq U] in
/-- `E[(X − c)²] = Var X + (E X − c)²` for [any design](hyp:D), [statistic](hyp:X) and
[target](hyp:c). -/
lemma E_sq_sub {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω) (X : Ω → ℝ) (c : ℝ) :
    D.E (fun ω => (X ω - c) ^ 2) = D.Var X + (D.E X - c) ^ 2 := by
  rw [FiniteDesign.Var_eq]
  rw [D.E_congr (fun ω => show (X ω - c) ^ 2 = X ω ^ 2 + (-2 * c) * X ω + c ^ 2 by ring),
    FiniteDesign.E_add, FiniteDesign.E_add, FiniteDesign.E_const_mul, FiniteDesign.E_const]
  ring

section MinimaxDesign

variable (q p : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 < p) (hp1 : p < 1)

local notation "𝔇" => mixedDesign (C := C) (U := U) q p hq0.le hq1.le hp0.le hp1.le

/-- **The bias is affine in `ρ` and zero at `ρ*`.** With [no self-weights](hyp:hv) and [a
nonzero within-cluster weight](hyp:hin), for [any weight `ρ`](hyp:ρ), [baselines](hyp:α),
[direct effects](hyp:β) and [spillovers](hyp:φ₁,φ₀):
`E τ̂(ρ) − GATE = φ̄ β (ρ − ρ*)` with `β = W_in/n` and `φ̄ = (1 − p)φ₁ + pφ₀`. -/
theorem bias_tauM_affine (v : U → U → ℝ) (hv : ∀ i, v i i = 0) (α β : U → ℝ) (φ₁ φ₀ ρ : ℝ)
    (clus : U → C) (hin : inW v clus ≠ 0) :
    (𝔇).E (tauM q p ρ clus (wlinOutcome v α β φ₁ φ₀)) - gate (wlinOutcome v α β φ₁ φ₀)
      = phiBar p φ₁ φ₀ * jwBeta v clus * (ρ - jwRho v clus) := by
  rw [bias_mixTrain q p hq0 hq1 hp0 hp1 v hv α β φ₁ φ₀ ρ clus hin]
  unfold jwBeta
  ring

/-- **The bias under row-normalized weights:** with [no isolated units](hyp:hN) in [a nonempty
population](hyp:hn), `E τ̂(ρ) − GATE = φ̄ ((1 − b_n) ρ − 1)`; `ρ = 1` gives Horvitz–Thompson's
`−φ̄ b_n`. -/
theorem bias_tauM_graph (G : Graph U) (clus : U → C) (α β : U → ℝ) (φ₁ φ₀ ρ : ℝ)
    (hn : 0 < Fintype.card U) (hN : ∀ i, (G.N i).Nonempty) :
    (𝔇).E (tauM q p ρ clus (wlinOutcome (graphWeights G) α β φ₁ φ₀))
        - gate (wlinOutcome (graphWeights G) α β φ₁ φ₀)
      = phiBar p φ₁ φ₀ * ((1 - G.bn clus) * ρ - 1) := by
  rw [bias_tauM_wlin q p hq0 hq1 hp0 hp1 _ (graphWeights_diag G) α β φ₁ φ₀ ρ clus,
    totW_graphWeights G hN, inW_graphWeights G clus hN]
  have hn' : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

/-- `V_c + V_b − 2C = Var(τ̂_c − τ̂_b) ≥ 0` for [any outcomes](hyp:μ): the leading coefficient
`φ²β² + V_c + V_b − 2C` of the MSE quadratic is nonnegative. -/
theorem var_tauC_sub_tauB (clus : U → C) (μ : U → (U → Bool) → ℝ) :
    (𝔇).Var (tauC q p clus μ) + (𝔇).Var (tauB q p clus μ)
        - 2 * (𝔇).Cov (tauC q p clus μ) (tauB q p clus μ)
      = (𝔇).Var (fun ω => tauC q p clus μ ω - tauB q p clus μ ω)
    ∧ 0 ≤ (𝔇).Var (fun ω => tauC q p clus μ ω - tauB q p clus μ ω) := by
  refine ⟨(FiniteDesign.Var_sub _ _ _).symm, ?_⟩
  exact (𝔇).E_nonneg fun _ => sq_nonneg _

/-- **The exact MSE is the quadratic `mixMSE`.** For the weighted linear model with [no
self-weights](hyp:hv) and [`W_in ≠ 0`](hyp:hin), and [any weight `ρ`](hyp:ρ),
`E[(τ̂(ρ) − GATE)²] = φ̄² β² (ρ − ρ*)² + ρ² V_c + (1 − ρ)² V_b + 2ρ(1 − ρ) C`, with `V_c`, `V_b`,
`C` the arm variances and covariance under that model (interference included). -/
theorem mse_tauM_wlin (v : U → U → ℝ) (hv : ∀ i, v i i = 0) (α β : U → ℝ) (φ₁ φ₀ ρ : ℝ)
    (clus : U → C) (hin : inW v clus ≠ 0) :
    (𝔇).E (fun ω => (tauM q p ρ clus (wlinOutcome v α β φ₁ φ₀) ω
        - gate (wlinOutcome v α β φ₁ φ₀)) ^ 2)
      = mixMSE (phiBar p φ₁ φ₀) (jwBeta v clus) (jwRho v clus)
          ((𝔇).Var (tauC q p clus (wlinOutcome v α β φ₁ φ₀)))
          ((𝔇).Var (tauB q p clus (wlinOutcome v α β φ₁ φ₀)))
          ((𝔇).Cov (tauC q p clus (wlinOutcome v α β φ₁ φ₀))
            (tauB q p clus (wlinOutcome v α β φ₁ φ₀))) ρ := by
  rw [E_sq_sub, var_tauM q p hq0 hq1 hp0 hp1,
    bias_tauM_affine q p hq0 hq1 hp0 hp1 v hv α β φ₁ φ₀ ρ clus hin]
  unfold mixMSE armQuad
  ring

/-- **The oracle weight.** For a known model (as in `mse_tauM_wlin`) with
[`D = φ̄²β² + V_c + V_b − 2C > 0`](hyp:hD), `ρ_opt` computed from that model's `φ̄`, `β`, `ρ*`,
`V_c`, `V_b`, `C` has the smallest exact MSE among all weights. -/
theorem mse_tauM_rhoOpt_le (v : U → U → ℝ) (hv : ∀ i, v i i = 0) (α β : U → ℝ) (φ₁ φ₀ ρ : ℝ)
    (clus : U → C) (hin : inW v clus ≠ 0)
    (hD : 0 < phiBar p φ₁ φ₀ ^ 2 * jwBeta v clus ^ 2
      + (𝔇).Var (tauC q p clus (wlinOutcome v α β φ₁ φ₀))
      + (𝔇).Var (tauB q p clus (wlinOutcome v α β φ₁ φ₀))
      - 2 * (𝔇).Cov (tauC q p clus (wlinOutcome v α β φ₁ φ₀))
        (tauB q p clus (wlinOutcome v α β φ₁ φ₀))) :
    (𝔇).E (fun ω => (tauM q p (rhoOpt (phiBar p φ₁ φ₀) (jwBeta v clus) (jwRho v clus)
          ((𝔇).Var (tauC q p clus (wlinOutcome v α β φ₁ φ₀)))
          ((𝔇).Var (tauB q p clus (wlinOutcome v α β φ₁ φ₀)))
          ((𝔇).Cov (tauC q p clus (wlinOutcome v α β φ₁ φ₀))
            (tauB q p clus (wlinOutcome v α β φ₁ φ₀)))) clus (wlinOutcome v α β φ₁ φ₀) ω
        - gate (wlinOutcome v α β φ₁ φ₀)) ^ 2)
      ≤ (𝔇).E (fun ω => (tauM q p ρ clus (wlinOutcome v α β φ₁ φ₀) ω
        - gate (wlinOutcome v α β φ₁ φ₀)) ^ 2) := by
  rw [mse_tauM_wlin q p hq0 hq1 hp0 hp1 v hv α β φ₁ φ₀ _ clus hin,
    mse_tauM_wlin q p hq0 hq1 hp0 hp1 v hv α β φ₁ φ₀ ρ clus hin]
  exact mixMSE_rhoOpt_le _ _ _ _ _ _ ρ hD

/-- **`D > 0` under interference.** With [`φ̄ ≠ 0`](hyp:hφ), [`W_in ≠ 0`](hyp:hin) and [a
nonempty population](hyp:hn), the leading coefficient `φ̄²β² + Var(τ̂_c − τ̂_b)` of the MSE
quadratic is positive, so `ρ_opt` is its unique minimizer. -/
theorem mixD_pos (v : U → U → ℝ) (α β : U → ℝ) (φ₁ φ₀ : ℝ) (clus : U → C)
    (hin : inW v clus ≠ 0) (hφ : phiBar p φ₁ φ₀ ≠ 0) (hn : 0 < Fintype.card U) :
    0 < phiBar p φ₁ φ₀ ^ 2 * jwBeta v clus ^ 2
      + (𝔇).Var (tauC q p clus (wlinOutcome v α β φ₁ φ₀))
      + (𝔇).Var (tauB q p clus (wlinOutcome v α β φ₁ φ₀))
      - 2 * (𝔇).Cov (tauC q p clus (wlinOutcome v α β φ₁ φ₀))
        (tauB q p clus (wlinOutcome v α β φ₁ φ₀)) := by
  obtain ⟨h1, h2⟩ := var_tauC_sub_tauB q p hq0 hq1 hp0 hp1 clus (wlinOutcome v α β φ₁ φ₀)
  have hb : jwBeta v clus ≠ 0 := div_ne_zero hin (by exact_mod_cast hn.ne')
  have : 0 < phiBar p φ₁ φ₀ ^ 2 * jwBeta v clus ^ 2 :=
    mul_pos (sq_pos_of_ne_zero hφ) (sq_pos_of_ne_zero hb)
  linarith

/-- **The oracle weight under interference.** With [no self-weights](hyp:hv), [`W_in ≠ 0`](hyp:hin),
[`φ̄ ≠ 0`](hyp:hφ) and [a nonempty population](hyp:hn), `ρ_opt` built from the model's own `φ̄`,
`β`, `ρ*` and arm moments has the smallest exact MSE of all weights (`mse_tauM_rhoOpt_le`
without its positivity hypothesis). -/
theorem mse_tauM_rhoOpt_le_of_ne (v : U → U → ℝ) (hv : ∀ i, v i i = 0) (α β : U → ℝ)
    (φ₁ φ₀ ρ : ℝ) (clus : U → C) (hin : inW v clus ≠ 0) (hφ : phiBar p φ₁ φ₀ ≠ 0)
    (hn : 0 < Fintype.card U) :
    (𝔇).E (fun ω => (tauM q p (rhoOpt (phiBar p φ₁ φ₀) (jwBeta v clus) (jwRho v clus)
          ((𝔇).Var (tauC q p clus (wlinOutcome v α β φ₁ φ₀)))
          ((𝔇).Var (tauB q p clus (wlinOutcome v α β φ₁ φ₀)))
          ((𝔇).Cov (tauC q p clus (wlinOutcome v α β φ₁ φ₀))
            (tauB q p clus (wlinOutcome v α β φ₁ φ₀)))) clus (wlinOutcome v α β φ₁ φ₀) ω
        - gate (wlinOutcome v α β φ₁ φ₀)) ^ 2)
      ≤ (𝔇).E (fun ω => (tauM q p ρ clus (wlinOutcome v α β φ₁ φ₀) ω
        - gate (wlinOutcome v α β φ₁ φ₀)) ^ 2) :=
  mse_tauM_rhoOpt_le q p hq0 hq1 hp0 hp1 v hv α β φ₁ φ₀ ρ clus hin
    (mixD_pos q p hq0 hq1 hp0 hp1 v α β φ₁ φ₀ clus hin hφ hn)

end MinimaxDesign

/-! #### The max of convex quadratics (`clustersel.extrapolation.minimax_quadratic`)

With a spillover-dependent variance or an asymmetric set of spillovers, the worst-case MSE is the
maximum of finitely many convex quadratics in `ρ`, one per spillover. The code minimizes it by
evaluating every piece's vertex and every real root of every pairwise difference. -/

/-- The [quadratic](goal) `a x² + b x + c` with [coefficients](hyp:a,b,c) at [a point](hyp:x). -/
def quad (a b c x : ℝ) : ℝ := a * x ^ 2 + b * x + c

/-- The [maximum of finitely many quadratics](goal) with [coefficients](hyp:a,b,c) at [a
point](hyp:x). -/
noncomputable def maxQuad {ι : Type*} [Fintype ι] [Nonempty ι] (a b c : ι → ℝ) (x : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun k => quad (a k) (b k) (c k) x)

/-- `mixMSE` is a quadratic in `ρ`: `D ρ² − 2Bρ + E` with `D = φ²β² + a + b − 2c`,
`B = φ²β²ρ* + b − c` and `E = φ²β²ρ*² + b`. -/
lemma mixMSE_eq_quad (φ β ρs a b c ρ : ℝ) :
    mixMSE φ β ρs a b c ρ
      = quad (φ ^ 2 * β ^ 2 + a + b - 2 * c) (-2 * (φ ^ 2 * β ^ 2 * ρs + b - c))
          (φ ^ 2 * β ^ 2 * ρs ^ 2 + b) ρ := by
  unfold mixMSE armQuad quad
  ring

lemma continuous_quad (a b c : ℝ) : Continuous (quad a b c) := by
  unfold quad
  fun_prop

lemma continuous_maxQuad {ι : Type*} [Fintype ι] [Nonempty ι] (a b c : ι → ℝ) :
    Continuous (maxQuad a b c) :=
  Continuous.finset_sup'_apply _ fun k _ => continuous_quad (a k) (b k) (c k)

lemma quad_le_maxQuad {ι : Type*} [Fintype ι] [Nonempty ι] (a b c : ι → ℝ) (k : ι) (x : ℝ) :
    quad (a k) (b k) (c k) x ≤ maxQuad a b c x :=
  Finset.le_sup' (fun k => quad (a k) (b k) (c k) x) (Finset.mem_univ k)

/-- A quadratic with [positive leading coefficient](hyp:ha) tends to `+∞` away from compacts. -/
lemma tendsto_quad_cocompact (a b c : ℝ) (ha : 0 < a) :
    Filter.Tendsto (quad a b c) (Filter.cocompact ℝ) Filter.atTop := by
  have hg : Filter.Tendsto (fun t : ℝ => t * (a * t + -|b|) + c) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right _ c
      (Filter.tendsto_id.atTop_mul_atTop₀
        (Filter.tendsto_atTop_add_const_right _ (-|b|) (Filter.tendsto_id.const_mul_atTop ha)))
  refine Filter.tendsto_atTop_mono (fun x => ?_) (hg.comp tendsto_norm_cocompact_atTop)
  simp only [Function.comp, Real.norm_eq_abs, quad]
  have h1 : -(|b| * |x|) ≤ b * x := by rw [← abs_mul]; exact neg_abs_le _
  have h2 : |x| * |x| = x ^ 2 := by rw [← sq, sq_abs]
  nlinarith

/-- **A minimizer exists** when [some piece has a positive leading coefficient](hyp:ha). -/
theorem exists_min_maxQuad {ι : Type*} [Fintype ι] [Nonempty ι] (a b c : ι → ℝ)
    (ha : ∃ k, 0 < a k) : ∃ x, ∀ y, maxQuad a b c x ≤ maxQuad a b c y := by
  obtain ⟨k, hk⟩ := ha
  refine (continuous_maxQuad a b c).exists_forall_le ?_
  exact Filter.tendsto_atTop_mono (quad_le_maxQuad a b c k)
    (tendsto_quad_cocompact (a k) (b k) (c k) hk)

lemma hasDerivAt_quad (a b c x : ℝ) : HasDerivAt (quad a b c) (2 * a * x + b) x := by
  have h1 := HasDerivAt.const_mul a (hasDerivAt_pow 2 x)
  have h2 := HasDerivAt.const_mul b (hasDerivAt_id x)
  have h := HasDerivAt.add_const c (HasDerivAt.add h1 h2)
  have hd : a * (((2 : ℕ) : ℝ) * x ^ (2 - 1)) + b * 1 = 2 * a * x + b := by
    rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    push_cast
    ring
  rw [← hd]
  exact h

/-- **Every minimizer is a candidate.** If [every piece is strictly convex](hyp:ha) and [`x`
minimizes the maximum](hyp:hx), some piece attains the maximum at `x` and either `x` is its
vertex `−b/(2a)` or a second piece with different `(a, b)` also attains it, so `x` is a root of
their (nonzero) difference. -/
theorem maxQuad_min_mem_candidates {ι : Type*} [Fintype ι] [Nonempty ι] (a b c : ι → ℝ)
    (ha : ∀ k, 0 < a k) (x : ℝ) (hx : ∀ y, maxQuad a b c x ≤ maxQuad a b c y) :
    ∃ k, quad (a k) (b k) (c k) x = maxQuad a b c x ∧
      (x = -b k / (2 * a k) ∨
        ∃ j, quad (a j) (b j) (c j) x = maxQuad a b c x ∧ (a j ≠ a k ∨ b j ≠ b k)) := by
  obtain ⟨k, -, hk0⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun k => quad (a k) (b k) (c k) x)
  have hk : maxQuad a b c x = quad (a k) (b k) (c k) x := hk0
  refine ⟨k, hk.symm, ?_⟩
  by_cases hother : ∃ j, quad (a j) (b j) (c j) x = maxQuad a b c x ∧ (a j ≠ a k ∨ b j ≠ b k)
  · exact Or.inr hother
  left
  push Not at hother
  -- every active piece is the same function as `k`
  have hsame : ∀ j, quad (a j) (b j) (c j) x = maxQuad a b c x →
      ∀ y, quad (a j) (b j) (c j) y = quad (a k) (b k) (c k) y := by
    intro j hj y
    obtain ⟨hab, hbb⟩ := hother j hj
    have hcc : c j = c k := by
      have : quad (a j) (b j) (c j) x = quad (a k) (b k) (c k) x := by
        rw [hj]; exact hk
      simp only [quad, hab, hbb] at this
      linarith
    simp [quad, hab, hbb, hcc]
  -- near `x`, every inactive piece stays below the maximum
  have hev : ∀ᶠ y in nhds x, ∀ j, quad (a j) (b j) (c j) x < maxQuad a b c x →
      quad (a j) (b j) (c j) y < maxQuad a b c x := by
    rw [Filter.eventually_all]
    intro j
    by_cases hj : quad (a j) (b j) (c j) x < maxQuad a b c x
    · filter_upwards [(continuous_quad (a j) (b j) (c j)).continuousAt.eventually_lt
        continuousAt_const hj] with y hy _ using hy
    · exact Filter.Eventually.of_forall fun y h => absurd h hj
  have hloc : IsLocalMin (quad (a k) (b k) (c k)) x := by
    filter_upwards [hev] with y hy
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun k => quad (a k) (b k) (c k) y)
    have hjy : maxQuad a b c y = quad (a j) (b j) (c j) y := hj
    have hact : quad (a j) (b j) (c j) x = maxQuad a b c x := by
      by_contra hne
      have hlt : quad (a j) (b j) (c j) x < maxQuad a b c x :=
        lt_of_le_of_ne (quad_le_maxQuad a b c j x) hne
      have := hy j hlt
      have := hx y
      linarith
    rw [← hk, ← hsame j hact y, ← hjy]
    exact hx y
  have hd := hloc.hasDerivAt_eq_zero (hasDerivAt_quad (a k) (b k) (c k) x)
  have hak := (ha k).ne'
  field_simp
  linarith

/-- **The best candidate is a global minimizer** (`minimax_quadratic` is exact). If [every
piece is strictly convex](hyp:ha), [a set `T` of candidates](hyp:T) contains [every vertex and
every root of a nonzero pairwise difference](hyp:hvert,hcross), and [`x₀` is no worse than any
candidate](hyp:hbest), then `x₀` minimizes the maximum over all of `ℝ` (`x₀ ∈ T` is not even
needed). -/
theorem minimax_candidate_optimal {ι : Type*} [Fintype ι] [Nonempty ι] (a b c : ι → ℝ)
    (ha : ∀ k, 0 < a k) (T : Set ℝ) (hvert : ∀ k, -b k / (2 * a k) ∈ T)
    (hcross : ∀ j k x, (a j ≠ a k ∨ b j ≠ b k) →
      quad (a j - a k) (b j - b k) (c j - c k) x = 0 → x ∈ T)
    (x₀ : ℝ) (hbest : ∀ t ∈ T, maxQuad a b c x₀ ≤ maxQuad a b c t) :
    ∀ y, maxQuad a b c x₀ ≤ maxQuad a b c y := by
  have hne : ∃ k, 0 < a k := ⟨Classical.arbitrary ι, ha _⟩
  obtain ⟨x, hx⟩ := exists_min_maxQuad a b c hne
  obtain ⟨k, hk, hc⟩ := maxQuad_min_mem_candidates a b c ha x hx
  have hxT : x ∈ T := by
    rcases hc with h | ⟨j, hj, hjk⟩
    · rw [h]; exact hvert k
    · refine hcross j k x hjk ?_
      have : quad (a j) (b j) (c j) x = quad (a k) (b k) (c k) x := by rw [hj, hk]
      simp only [quad] at this ⊢
      linarith
  intro y
  exact (hbest x hxT).trans (hx y)

end MixedSelection
end ExperimentLib
