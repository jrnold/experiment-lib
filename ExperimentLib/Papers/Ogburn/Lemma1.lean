/-
Ogburn et al., Lemma 1: a CLT for sums with dependency neighbourhoods.

Lemma 1 says that bounded, mean-zero summands with dependency neighbourhoods `|D_i| ≤ K²` satisfy
a CLT when `K²/n → 0`. It is false without a lower bound on the variance of the sum.

* `telescope_clt_counterexample`, `not_tendsto_cdf_telescope`: on the cycle with `n + 3` units, the
  telescoping summands `U_k = ξ_k − ξ_{k+1} + 1{k = 0} ξ_0` of i.i.d. signs are bounded by `3`, mean
  zero and depend on signs within one hop, so `D_k = B₂(k)` has at most nine units; but `∑ U_k =
  ξ_0`, a single sign, for every `n`. The CDF of the standardized sum at `−1/2` is `1/2`, not
  `Φ(−1/2)`.
* `tendsto_cdf_depSum_of_var_floor`: with a variance floor `E(∑ U)² ≥ c·n`, bounded summands and
  neighbourhoods of size at most `mₙ` with `mₙ⁴/n → 0`, the standardized sum is asymptotically `N(0,
  1)`. The proof rescales the dependency graph (`depGraphDivConst`) and applies the library's
  growing-degree Rinott bound `stein_cdf_clt_of_depGraph_growing`. Irregular neighbourhoods (Lemma
  2) are covered.

The paper's bound `|D_i| ≤ K²` is right, because its `Kᵢ` counts the unit (`A_ii = 1`): it is
`card_ball_le` with `K = Δ + 1`. On the 5-cycle `|B₂(i)| = 5 ≤ 9` (`c5_ball_two`), though `5 > 4`,
the square of the number of ties.
-/
module

public import ExperimentLib.Papers.Ogburn.Dependence
public import ExperimentLib.Core.Probability.GrowingDegreeCLT
public import Causalean.Experimentation.DesignBased.GaussianCDF
public import PaperLib.Probability.Distributions.StdNormal.Basic

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib
namespace Ogburn

/-! ### The cycle and the failure of Lemma 1 without a variance lower bound -/

section Cycle

open Fin.CommRing

/-- The [cycle on `n + 3` units](goal): each unit is tied to its two cyclic neighbours, so the
graph is 2-regular. -/
def cycle (n : ℕ) : Graph (Fin (n + 3)) where
  N i := {i + 1, i - 1}
  symm i j := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · right; ring
      · left; ring
    · rintro (rfl | rfl)
      · right; ring
      · left; ring
  irrefl i := by
    have h1 : (1 : Fin (n + 3)) ≠ 0 := by
      intro h; have := congrArg Fin.val h; simp at this
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => h1 (by linear_combination -h), fun h => h1 (by linear_combination h)⟩

/-- [Every unit of the cycle has degree two](goal). -/
lemma cycle_deg (n : ℕ) (i : Fin (n + 3)) : (cycle n).deg i = 2 := by
  have h2 : (2 : Fin (n + 3)) ≠ 0 := by
    simp [Fin.ext_iff, Nat.mod_eq_of_lt (show 2 < n + 3 by omega)]
  have hne : i + 1 ≠ i - 1 := fun h => h2 (by linear_combination h)
  exact Finset.card_pair hne

/-- **`|D_i| ≤ K²` needs the closed degree.** On [the 5-cycle](hyp:cycle), [every degree is
`K = 2` but the friends-of-friends neighbourhood has `5 > K²` units](goal). The bound holds with
`K` the closed degree (`card_ball_le`), the convention `A_ii = 1`. -/
theorem c5_ball_two : (∀ i, (cycle 2).deg i = 2) ∧ ((cycle 2).ball 2 0).card = 5 :=
  ⟨cycle_deg 2, by decide⟩

/-- A [Rademacher sign](goal): `+1` for `true`, `−1` for `false`. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

/-- The [i.i.d. Rademacher node design](goal) on the cycle. -/
noncomputable def rademacher (n : ℕ) : FiniteDesign (Fin (n + 3) → Bool) :=
  prodDesign fun _ => coin

/-- The [telescoping summands](goal) `U_k = ξ_k − ξ_{k+1} + 1{k = 0} ξ_0` on the cycle: bounded,
mean zero, and each a function of the signs of `k` and its neighbour `k + 1`. -/
noncomputable def telescopeU (n : ℕ) (k : Fin (n + 3)) (w : Fin (n + 3) → Bool) : ℝ :=
  sgn (w k) - sgn (w (k + 1)) + if k = 0 then sgn (w 0) else 0

/-- [The telescoping sum is the single sign `ξ₀`](goal), for [every cycle length](hyp:n). -/
lemma sum_telescopeU (n : ℕ) (w : Fin (n + 3) → Bool) :
    ∑ k, telescopeU n k w = sgn (w 0) := by
  unfold telescopeU
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hshift : ∑ k : Fin (n + 3), sgn (w (k + 1)) = ∑ k, sgn (w k) :=
    Fintype.sum_equiv (Equiv.addRight 1) _ _ fun _ => rfl
  rw [hshift, sub_self, zero_add]
  simp

lemma E_sgn_coord (n : ℕ) (j : Fin (n + 3)) : (rademacher n).E (fun w => sgn (w j)) = 0 := by
  unfold rademacher
  rw [FiniteDesign.E_prod_apply]
  simp [FiniteDesign.E, coin, sgn, Fintype.sum_bool]

/-- [Each summand has mean zero](goal). -/
lemma E_telescopeU (n : ℕ) (k : Fin (n + 3)) : (rademacher n).E (telescopeU n k) = 0 := by
  unfold telescopeU
  by_cases hk : k = 0
  · simp only [hk, if_true]
    rw [FiniteDesign.E_add, FiniteDesign.E_sub]
    norm_num [E_sgn_coord]
  · simp only [hk, if_false, add_zero]
    rw [FiniteDesign.E_sub, E_sgn_coord, E_sgn_coord]
    ring

/-- [Each summand is bounded by `3`](goal). -/
lemma abs_telescopeU_le (n : ℕ) (k : Fin (n + 3)) (w : Fin (n + 3) → Bool) :
    |telescopeU n k w| ≤ 3 := by
  unfold telescopeU sgn
  split_ifs <;> norm_num [abs_le]

/-- [`U_k` depends only on the signs in the closed neighbourhood of `k`](goal), so the
`U_k` have the paper's friends-of-friends dependency neighbourhoods (`cov_eq_zero_of_ball`). -/
lemma telescopeU_dep (n : ℕ) (k : Fin (n + 3)) (w w' : Fin (n + 3) → Bool)
    (h : ∀ j ∈ (cycle n).ball 1 k, w j = w' j) : telescopeU n k w = telescopeU n k w' := by
  have h0 : w k = w' k := h k ((cycle n).mem_ball_self 1 k)
  have h1 : w (k + 1) = w' (k + 1) := h (k + 1) (by
    rw [Graph.ball_one]; simp [Graph.cnbhd, cycle])
  unfold telescopeU
  by_cases hk : k = 0
  · subst hk; rw [h0, h1]
  · simp only [hk, if_false]; rw [h0, h1]

/-- [The variance of the sum is one for every cycle length](goal). -/
lemma var_sum_telescopeU (n : ℕ) :
    (rademacher n).Var (fun w => ∑ k, telescopeU n k w) = 1 := by
  rw [show (fun w => ∑ k, telescopeU n k w) = fun w => sgn (w 0) from
    funext (sum_telescopeU n)]
  unfold FiniteDesign.Var
  rw [E_sgn_coord]
  unfold rademacher
  rw [FiniteDesign.E_prod_apply (fun _ => coin) 0 (fun b => (sgn b - 0) ^ 2)]
  simp [FiniteDesign.E, coin, sgn]

/-- **Lemma 1 is false without a variance lower bound.** On [the 2-regular cycle with
`n + 3` units](hyp:n) (so `K²/n → 0`), the telescoping summands are
[bounded](hyp:abs_telescopeU_le), [mean zero](hyp:E_telescopeU) and [functions of the signs in
closed neighbourhoods](hyp:telescopeU_dep) of i.i.d. signs, hence have the lemma's dependency
neighbourhoods. Yet [the standardized sum is the single sign `ξ₀` for every `n`: its variance is `1`
and `P(∑ U/sd ≤ −1/2) = 1/2` for every `n`](goal), so it does not converge to `N(0, 1)`
(`not_tendsto_cdf_telescope`). The proof's claim
`var(∑ Uᵢ) ≍ ∑ R(i, j)` "by bounded fourth moments" is the missing hypothesis. -/
theorem telescope_clt_counterexample (n : ℕ) :
    (∀ w, ∑ k, telescopeU n k w = sgn (w 0)) ∧
      (rademacher n).Var (fun w => ∑ k, telescopeU n k w) = 1 ∧
      (rademacher n).Pr (fun w => (∑ k, telescopeU n k w)
        / Real.sqrt ((rademacher n).Var (fun w => ∑ k, telescopeU n k w)) ≤ -1 / 2) = 1 / 2 := by
  refine ⟨sum_telescopeU n, var_sum_telescopeU n, ?_⟩
  rw [var_sum_telescopeU, Real.sqrt_one]
  simp only [div_one, sum_telescopeU]
  unfold FiniteDesign.Pr rademacher
  rw [show FiniteDesign.ind (fun w : Fin (n + 3) → Bool => sgn (w 0) ≤ -1 / 2)
      = fun w => (fun b => if sgn b ≤ -1 / 2 then (1 : ℝ) else 0) (w 0) from rfl,
    FiniteDesign.E_prod_apply (fun _ => coin) 0 (fun b => if sgn b ≤ -1 / 2 then (1 : ℝ) else 0)]
  simp [FiniteDesign.E, coin, sgn, Fintype.sum_bool]
  norm_num

end Cycle

/-! ### Lemma 1 in the language of dependency graphs -/

section Lemma1Formal

open MeasureTheory ProbabilityTheory Filter Topology
open Causalean.Mathlib.Probability.SteinMethod

/-- [The law of a statistic under a finite design, evaluated at a half-line, is the design
probability of the event](goal). -/
lemma map_real_Iic {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (D : FiniteDesign Ω) (f : Ω → ℝ) (s : ℝ) :
    (D.toMeasure.map f).real (Set.Iic s) = D.Pr (fun w => f w ≤ s) := by
  rw [FiniteDesign.Pr_eq_measureReal, measureReal_def, measureReal_def,
    Measure.map_apply (measurable_of_countable f) measurableSet_Iic]
  rfl

/-- [`Φ(−1/2) < 1/2`](goal). -/
lemma stdNormal_neg_half_lt : (gaussianReal 0 1).real (Set.Iic (-1 / 2 : ℝ)) < 1 / 2 := by
  have h0 := stdNormalCdf_neg 0
  rw [neg_zero] at h0
  have hm := ProbabilityTheory.strictMono_stdNormalCDF (show (-1 / 2 : ℝ) < 0 by norm_num)
  change stdNormalCdf (-1 / 2) < 1 / 2
  rw [stdNormalCdf_eq] at h0 ⊢
  linarith

/-- [`Φ(−1/2) > 0`](goal). -/
lemma stdNormal_neg_half_pos : 0 < (gaussianReal 0 1).real (Set.Iic (-1 / 2 : ℝ)) := by
  change 0 < stdNormalCdf (-1 / 2)
  rw [stdNormalCdf_eq]
  exact (ProbabilityTheory.stdNormalCDF_mem_Ioo _).1

/-- The [dependency graph of the telescoping summands](goal), with the paper's neighbourhoods
`D_i = B₂(i)` (friends and friends of friends). -/
noncomputable def telescopeDep (n : ℕ) : DepGraph (telescopeU n) (rademacher n).toMeasure :=
  ballDepGraph (cycle n) (fun _ => coin) 1 (telescopeU n) (telescopeU_dep n)

/-- [Every dependency neighbourhood of the telescoping summands has at most `9 = (2 + 1)²`
units](goal), for [every cycle length](hyp:n); the degree is `2` for every unit. -/
lemma card_nbhd_telescopeDep (n : ℕ) (i : Fin (n + 3)) : ((telescopeDep n).nbhd i).card ≤ 9 := by
  have h : (telescopeDep n).nbhd i = (cycle n).ball 2 i := by
    ext j; rw [DepGraph.mem_nbhd_iff]; rfl
  rw [h]
  exact (card_ball_le (cycle n) (fun u => (cycle_deg n u).le) 2 i).trans (by norm_num)

/-- [Each telescoping summand has mean zero](goal) under the design measure. -/
lemma integral_telescopeU (n : ℕ) (k : Fin (n + 3)) :
    ∫ w, telescopeU n k w ∂(rademacher n).toMeasure = 0 := by
  rw [← FiniteDesign.E_eq_integral, E_telescopeU]

/-- [The telescoping sum has second moment one](goal) for [every cycle length](hyp:n). -/
lemma integral_depSum_telescopeU_sq (n : ℕ) :
    ∫ w, (depSum (telescopeU n) w) ^ 2 ∂(rademacher n).toMeasure = 1 := by
  rw [← FiniteDesign.E_eq_integral]
  rw [(rademacher n).E_congr (Y := fun _ => (1 : ℝ)) fun w => by
    rw [show depSum (telescopeU n) w = sgn (w 0) from sum_telescopeU n w]
    cases w 0 <;> norm_num [sgn]]
  exact FiniteDesign.E_const _ _

/-- **Lemma 1 is false as stated: the formal version.** For every `n` the telescoping summands on
the 2-regular cycle with `n + 3` units are [bounded by `3`](hyp:abs_telescopeU_le), [mean
zero](hyp:integral_telescopeU) and have [the dependency graph `D_i = B₂(i)` with at most nine
units per neighbourhood](hyp:card_nbhd_telescopeDep), so `K²/n → 0`. Yet [the CDFs of the
standardized sums `∑ Uᵢ/√Var(∑ Uᵢ)` do not converge to `Φ`](goal): at `−1/2` they are `1/2` for
every `n`, while `Φ(−1/2) < 1/2`. -/
theorem not_tendsto_cdf_telescope :
    ¬ ∀ s : ℝ, Tendsto (fun n => ((rademacher n).toMeasure.map (fun w => depSum (telescopeU n) w
        / Real.sqrt (∫ w, (depSum (telescopeU n) w) ^ 2 ∂(rademacher n).toMeasure))).real
          (Set.Iic s)) atTop (𝓝 ((gaussianReal 0 1).real (Set.Iic s))) := by
  intro h
  have hconst : ∀ n : ℕ, ((rademacher n).toMeasure.map (fun w => depSum (telescopeU n) w
      / Real.sqrt (∫ w, (depSum (telescopeU n) w) ^ 2 ∂(rademacher n).toMeasure))).real
        (Set.Iic (-1 / 2)) = 1 / 2 := by
    intro n
    rw [map_real_Iic, integral_depSum_telescopeU_sq]
    have := (telescope_clt_counterexample n).2.2
    rw [var_sum_telescopeU] at this
    exact this
  have e := h (-1 / 2)
  simp only [hconst] at e
  have := tendsto_nhds_unique tendsto_const_nhds e
  linarith [stdNormal_neg_half_lt]

/-- [Scaling every summand by one constant keeps a dependency graph](goal). -/
noncomputable def depGraphDivConst {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U : ι → Ω → ℝ} (D : DepGraph U μ)
    (σ : ℝ) : DepGraph (fun i ω => U i ω / σ) μ where
  G := D.G
  decG := D.decG
  refl := D.refl
  symm := D.symm
  meas i := (D.meas i).div_const σ
  indep A B hAB := by
    have hφ : ∀ S : Finset ι, Measurable (fun f : S → ℝ => fun k => f k / σ) := fun S => by
      fun_prop
    exact (D.indep A B hAB).comp (hφ A) (hφ B)

lemma nbhd_depGraphDivConst {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype ι] {U : ι → Ω → ℝ} (D : DepGraph U μ)
    (σ : ℝ) (i : ι) : (depGraphDivConst D σ).nbhd i = D.nbhd i := rfl

/-- **Lemma 1, corrected.** For each `n`, let [`Uₙ,ᵢ` be summands on a probability
space](hyp:μ,U) with [a dependency graph](hyp:D) whose [neighbourhoods have at most `mₙ`
members](hyp:hdeg), [bounded by `M`](hyp:hbound) and [mean zero](hyp:hmean). Add the hypothesis
the paper is missing, [a variance floor `E(∑ Uᵢ)² ≥ c·n` with `c > 0`](hyp:hc,hvar), and let
[`mₙ⁴/n → 0`](hyp:hrate). Then [the CDF of `∑ Uᵢ/√E(∑ Uᵢ)²` converges to `Φ` at every
point](goal). With friends-of-friends neighbourhoods and the paper's `K`, which
counts the unit, `mₙ ≤ K²` (`card_ball_le`) and the growth condition is `K⁸/n → 0`; with the
radius-four neighbourhoods that (A3b) needs, `mₙ ≤ K⁴` and it is `K¹⁶/n → 0`. The library's Rinott
bound gives this rate. By hand, `K²/n → 0` suffices under the stronger floor `Var(∑ Uᵢ) ≥ c n mₙ`,
from the Wasserstein bound `w1_stdNormal_of_dependencyGraph_fourthMoment`. Irregular
degrees (Lemma 2) are covered, since only `maxᵢ|D_i| ≤ mₙ` enters. -/
theorem tendsto_cdf_depSum_of_var_floor {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (μ n)] {ι : ℕ → Type*} [∀ n, Fintype (ι n)]

    (U : ∀ n, ι n → Ω n → ℝ) (D : ∀ n, DepGraph (U n) (μ n)) (m : ℕ → ℕ)
    (hdeg : ∀ n i, ((D n).nbhd i).card ≤ m n) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ n i ω, |U n i ω| ≤ M) (hmean : ∀ n i, ∫ ω, U n i ω ∂(μ n) = 0)
    {c : ℝ} (hc : 0 < c) (hN : ∀ n, 0 < Fintype.card (ι n))
    (hvar : ∀ n, c * Fintype.card (ι n) ≤ ∫ ω, (depSum (U n) ω) ^ 2 ∂(μ n))
    (hrate : Tendsto (fun n => (m n : ℝ) ^ 4 / Fintype.card (ι n)) atTop (𝓝 0)) (s : ℝ) :
    Tendsto (fun n => ((μ n).map (fun ω => depSum (U n) ω
        / Real.sqrt (∫ ω, (depSum (U n) ω) ^ 2 ∂(μ n)))).real (Set.Iic s))
      atTop (𝓝 ((gaussianReal 0 1).real (Set.Iic s))) := by
  set V : ℕ → ℝ := fun n => ∫ ω, (depSum (U n) ω) ^ 2 ∂(μ n) with hVdef
  set N : ℕ → ℝ := fun n => (Fintype.card (ι n) : ℝ) with hNdef
  have hNpos : ∀ n, 0 < N n := fun n => by simp only [hNdef]; exact_mod_cast hN n
  have hVpos : ∀ n, 0 < V n := fun n => lt_of_lt_of_le (mul_pos hc (hNpos n)) (hvar n)
  set σ : ℕ → ℝ := fun n => Real.sqrt (V n) with hσdef
  have hσpos : ∀ n, 0 < σ n := fun n => Real.sqrt_pos.mpr (hVpos n)
  have hσsq : ∀ n, σ n ^ 2 = V n := fun n => Real.sq_sqrt (hVpos n).le
  have hsum : ∀ n, depSum (fun i ω => U n i ω / σ n) = fun ω => depSum (U n) ω / σ n := by
    intro n; funext ω; simp only [depSum]; rw [Finset.sum_div]
  have key := ExperimentLib.Deps.stein_cdf_clt_of_depGraph_growing μ
    (fun n i ω => U n i ω / σ n) (fun n => depGraphDivConst (D n) (σ n)) m
    (fun n i => by rw [nbhd_depGraphDivConst]; exact hdeg n i)
    (fun n => M / σ n) (fun n => div_nonneg hM (hσpos n).le)
    (fun n i ω => by
      rw [abs_div, abs_of_pos (hσpos n)]
      exact div_le_div_of_nonneg_right (hbound n i ω) (hσpos n).le)
    ?rate1 ?rate2
    (fun n i => by rw [integral_div, hmean, zero_div])
    (fun n => by
      rw [hsum n]
      simp only [div_pow]
      rw [integral_div, hσsq n]
      exact div_self (hVpos n).ne')
    s
  · simpa only [hsum] using key
  case rate1 =>
    have hb : ∀ n, (m n : ℝ) ^ 3 * (Fintype.card (ι n) : ℝ) * (M / σ n) ^ 4
        ≤ M ^ 4 / c ^ 2 * ((m n : ℝ) ^ 4 / Fintype.card (ι n)) := by
      intro n
      have hN' := hNpos n
      have hV := hvar n
      have hσ4 : σ n ^ 4 = V n ^ 2 := by rw [← hσsq n]; ring
      have hm34 : (m n : ℝ) ^ 3 ≤ (m n : ℝ) ^ 4 := by
        rcases Nat.eq_zero_or_pos (m n) with h0 | h0
        · simp [h0]
        · exact pow_le_pow_right₀ (by exact_mod_cast h0) (by norm_num)
      change (m n : ℝ) ^ 3 * N n * (M / σ n) ^ 4 ≤ M ^ 4 / c ^ 2 * ((m n : ℝ) ^ 4 / N n)
      have hVp := hVpos n
      have hcN : (c * N n) ^ 2 ≤ V n ^ 2 := pow_le_pow_left₀ (by positivity) hV 2
      rw [div_pow, hσ4, mul_div_assoc', div_le_iff₀ (by positivity)]
      have hR : 0 ≤ M ^ 4 / c ^ 2 * ((m n : ℝ) ^ 4 / N n) := by positivity
      calc (m n : ℝ) ^ 3 * N n * M ^ 4 ≤ (m n : ℝ) ^ 4 * N n * M ^ 4 := by gcongr
        _ = M ^ 4 / c ^ 2 * ((m n : ℝ) ^ 4 / N n) * (c * N n) ^ 2 := by
            field_simp
        _ ≤ M ^ 4 / c ^ 2 * ((m n : ℝ) ^ 4 / N n) * V n ^ 2 := by gcongr
    refine squeeze_zero (fun n => by positivity) hb ?_
    simpa using hrate.const_mul (M ^ 4 / c ^ 2)
  case rate2 =>
    have hb : ∀ n, (m n : ℝ) ^ 2 * (Fintype.card (ι n) : ℝ) * (M / σ n) ^ 3
        ≤ Real.sqrt (M ^ 6 / c ^ 3 * ((m n : ℝ) ^ 4 / Fintype.card (ι n))) := by
      intro n
      have hN' := hNpos n
      have hV := hvar n
      have hVp := hVpos n
      have hσ6 : σ n ^ 6 = V n ^ 3 := by rw [← hσsq n]; ring
      change (m n : ℝ) ^ 2 * N n * (M / σ n) ^ 3 ≤ Real.sqrt (M ^ 6 / c ^ 3 * ((m n : ℝ) ^ 4 / N n))
      apply Real.le_sqrt_of_sq_le
      have hσp := hσpos n
      have hcN : (c * N n) ^ 3 ≤ V n ^ 3 := pow_le_pow_left₀ (by positivity) hV 3
      rw [show ((m n : ℝ) ^ 2 * N n * (M / σ n) ^ 3) ^ 2
          = (m n : ℝ) ^ 4 * N n ^ 2 * M ^ 6 / σ n ^ 6 by field_simp,
        hσ6, div_le_iff₀ (by positivity)]
      calc (m n : ℝ) ^ 4 * N n ^ 2 * M ^ 6
          = M ^ 6 / c ^ 3 * ((m n : ℝ) ^ 4 / N n) * (c * N n) ^ 3 := by field_simp
        _ ≤ M ^ 6 / c ^ 3 * ((m n : ℝ) ^ 4 / N n) * V n ^ 3 := by gcongr
    refine squeeze_zero (fun n => by positivity) hb ?_
    have := (hrate.const_mul (M ^ 6 / c ^ 3)).sqrt
    simpa using this

end Lemma1Formal

end Ogburn
end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.Ogburn

@[deprecated (since := "2026-12-13")] alias lemma1_counterexample := telescope_clt_counterexample
@[deprecated (since := "2026-12-13")] alias lemma1_not_clt := not_tendsto_cdf_telescope
@[deprecated (since := "2026-12-13")] alias lemma1_corrected := tendsto_cdf_depSum_of_var_floor

end ExperimentLib.Ogburn
