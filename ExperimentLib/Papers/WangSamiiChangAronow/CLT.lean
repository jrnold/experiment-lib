/-
Wang, Samii, Chang & Aronow (arXiv:2010.13599v5): Proposition 2, asymptotic normality of the HT
estimator. See `docs/notes/wang-samii-chang-aronow-proof-check.md`.

The paper's proof (Appendix A.3) builds a dependency graph from `s_{ij}(d)` and applies Stein's
method. Here the same route: HT summand `i` depends only on the coins of the nodes that interfere
with `i`'s circle average, so two summands are independent unless the nodes share an interfering
node (`s_{ij}(d) = 1`). Under C4a (at most `c` such partners per node) the dependency graph has
bounded degree and the growing-degree dependency-graph CLT
(`ExperimentLib.Deps.stein_cdf_clt_of_depGraph_growing`) applies with degree `c` and summand
bound `O(1/√N)`.

* **Proposition 2** (`tendsto_cdf_std_htEst`): with `N = n + 1` nodes, Bernoulli(`p`), circle
  averages bounded by `Y` (C2), at most `c` nodes `j` with `s_{ij}(d) = 1` for each `i` (C3 with C4,
  in the form C4a), and `N·Var(τ̂_HT) ≥ σ²_min > 0` for all large `N`, the CDF of
  `(τ̂_HT − AME)/sd(τ̂_HT)` converges to `Φ` pointwise. The proof drops the finitely many indices
  where the lower bound fails and applies `tendsto_cdf_std_htEst_of_forall` to the shifted
  sequence.
-/
module

public import ExperimentLib.Statistics.DesignBased.GrowingDegreeCLT
public import ExperimentLib.Papers.WangSamiiChangAronow.Variance
public import ExperimentLib.Statistics.DesignBased.BernoulliDepGraph
public import ExperimentLib.Core.Probability.GrowingDegreeCLT
public import Causalean.Stat.FiniteDesign.MeasureBridge
public import Causalean.Experimentation.DesignBased.EdgeVarianceBound
public import PaperLib.Probability.Distributions.StdNormal.Basic

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased
open Causalean.Experimentation.UnknownInterference

namespace ExperimentLib
namespace WangSamiiChangAronow

attribute [local instance low] Classical.propDecidable

variable {U : Type*} [Fintype U] [DecidableEq U]

omit [Fintype U] [DecidableEq U] in
/-- [An HT summand is bounded by `Y (1/p + 1/(1 − p))`](goal) when [the circle averages are
bounded by `Y`](hyp:hY) and [`p ∈ (0, 1)`](hyp:hp0,hp1). -/
theorem abs_htSummand_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (y : U → (U → Bool) → ℝ) (Y : ℝ)
    (hY : ∀ i z, |y i z| ≤ Y) (i : U) (z : U → Bool) :
    |htSummand (fun _ => p) y i z| ≤ Y * (1 / p + 1 / (1 - p)) := by
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have hY0 : 0 ≤ Y := (abs_nonneg _).trans (hY i z)
  unfold htSummand
  rcases Bool.eq_false_or_eq_true (z i) with hz | hz <;> simp only [hz, ite_true,
    Bool.false_eq_true, ite_false, one_mul, zero_mul, zero_div, sub_zero, zero_sub, abs_neg]
  · rw [abs_div, abs_of_pos hp0]
    calc |y i z| / p ≤ Y / p := div_le_div_of_nonneg_right (hY i z) hp0.le
      _ ≤ Y * (1 / p + 1 / (1 - p)) := by
        rw [mul_add, mul_one_div]; have : 0 ≤ Y * (1 / (1 - p)) := by positivity
        linarith
  · rw [abs_div, abs_of_pos hq]
    calc |y i z| / (1 - p) ≤ Y / (1 - p) := div_le_div_of_nonneg_right (hY i z) hq.le
      _ ≤ Y * (1 / p + 1 / (1 - p)) := by
        rw [mul_add, mul_one_div Y (1 - p)]; have : 0 ≤ Y * (1 / p) := by positivity
        linarith

open MeasureTheory ProbabilityTheory Filter Topology in
/-- Proposition 2 along [any sequence of node counts `N = k n + 1`](hyp:hcard) with [`k n →
∞`](hyp:hk), when [the variance lower bound holds at every index](hyp:hσmin,hσ). The other
hypotheses and [the conclusion](goal) are those of `tendsto_cdf_std_htEst`, which drops the
indices where the lower bound fails: [`p ∈ (0, 1)`](hyp:hp0,hp1), [circle averages](hyp:y)
[bounded by `Y`](hyp:hY), and [at most `c` dependent nodes per node](hyp:hc). -/
theorem tendsto_cdf_std_htEst_of_forall {U : ℕ → Type*} [∀ n, Fintype (U n)]
    [∀ n, DecidableEq (U n)] (k : ℕ → ℕ) (hk : Tendsto k atTop atTop)
    (hcard : ∀ n, Fintype.card (U n) = k n + 1) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (y : ∀ n, U n → (U n → Bool) → ℝ) (Y : ℝ) (hY : ∀ n i z, |y n i z| ≤ Y)
    (c : ℕ) (hc : ∀ n i, (univ.filter (fun j => InterfDep (y n) i j)).card ≤ c)
    (σmin : ℝ) (hσmin : 0 < σmin)
    (hσ : ∀ n : ℕ, σmin ≤ Real.sqrt ((bd p hp0 hp1).Var
      (fun z => Real.sqrt ((k n : ℝ) + 1) * htEst (fun _ => p) (y n) z))) :
    ∀ x : ℝ, Tendsto (fun n => (bd p hp0 hp1).Pr (fun ω =>
      (htEst (fun _ => p) (y n) ω - EATE (bd p hp0 hp1) (y n))
        / Real.sqrt ((bd p hp0 hp1).Var (htEst (fun _ => p) (y n))) ≤ x))
      atTop (𝓝 (ProbabilityTheory.stdNormalCDF x)) := by
  set Dn := fun n => bd (U := U n) p hp0 hp1
  set T : ∀ n, (U n → Bool) → ℝ := fun n => htEst (fun _ => p) (y n)
  set L : ∀ n, U n → (U n → Bool) → ℝ := fun n => htSummand (fun _ => p) (y n)
  set N : ℕ → ℝ := fun n => (k n : ℝ) + 1
  set sd : ℕ → ℝ := fun n => Real.sqrt ((Dn n).Var (T n))
  set κ : ℝ := 1 / p + 1 / (1 - p)
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have hκ : 0 < κ := by positivity
  have hN : ∀ n, 0 < N n := fun n => by positivity
  have hcardR : ∀ n, (Fintype.card (U n) : ℝ) = N n := fun n => by
    simp only [N, hcard n]; push_cast; ring
  have hY0 : 0 ≤ Y := by
    have : Nonempty (U 0) := Fintype.card_pos_iff.mp (by rw [hcard 0]; norm_num)
    obtain ⟨i⟩ := this
    exact (abs_nonneg _).trans (hY 0 i (fun _ => true))
  -- the centering is the AME (Proposition 1)
  have hAME : ∀ n, EATE (bd p hp0 hp1) (y n) = (Dn n).E (T n) := fun n =>
    (E_htEst_eq_EATE p hp0 hp1 (y n)).symm
  -- the standard deviation is at least `σmin/√N`
  have hlow : ∀ n, σmin ≤ Real.sqrt (N n) * sd n := by
    intro n
    have h := hσ n
    rw [FiniteDesign.Var_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq
      (Real.sqrt_nonneg _)] at h
    exact h
  have hsd : ∀ n, 0 < sd n := fun n => by
    have h1 := hlow n
    have h3 : 0 ≤ sd n := Real.sqrt_nonneg _
    rcases h3.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at h1; linarith
  have hT : ∀ n ω, T n ω = (1 / N n) * ∑ i, L n i ω := fun n ω => by
    simp only [T, L]; rw [htEst_eq_mul_sum, hcardR]
  have hET : ∀ n, (Dn n).E (T n) = (1 / N n) * ∑ i, (Dn n).E (L n i) := fun n => by
    rw [(Dn n).E_congr (hT n), FiniteDesign.E_const_mul, FiniteDesign.E_sum]
  -- the standardized summands
  set X' : ∀ n, U n → (U n → Bool) → ℝ :=
    fun n i ω => (L n i ω - (Dn n).E (L n i)) / (N n * sd n)
  have hX'dep : ∀ n i (ω ω' : U n → Bool),
      (∀ x ∈ interfSet (y n) i, ω x = ω' x) → X' n i ω = X' n i ω' :=
    fun n i ω ω' h => by
      simp only [X', L]
      have := htSummand_shift_dep (fun _ => p) (y n) 0 0 i ω ω' h
      rw [shiftY_zero] at this
      rw [this]
  have hne : ∀ n i, (interfSet (y n) i).Nonempty := fun n i =>
    ⟨i, Finset.mem_filter.mpr ⟨mem_univ _, Or.inl rfl⟩⟩
  set DG := fun n => Statistics.DesignBased.bernDepGraph hp0.le hp1.le (interfSet (y n)) (hne n)
    (X' n) (hX'dep n)
  have hdeg : ∀ n i, ((DG n).nbhd i).card ≤ c := fun n i => by
    refine le_trans (Finset.card_le_card fun j hj => ?_) (hc n i)
    rw [Causalean.Mathlib.Probability.SteinMethod.DepGraph.mem_nbhd_iff] at hj
    obtain ⟨ℓ, hℓi, hℓj⟩ := Finset.not_disjoint_iff.mp hj
    exact Finset.mem_filter.mpr ⟨mem_univ _, ℓ, (Finset.mem_filter.mp hℓi).2,
      (Finset.mem_filter.mp hℓj).2⟩
  set K : ℝ := Y * κ
  set B : ℕ → ℝ := fun n => 2 * K / (σmin * Real.sqrt (N n))
  have hB : ∀ n, 0 ≤ B n := fun n => by positivity
  have hbound : ∀ n i ω, |X' n i ω| ≤ B n := by
    intro n i ω
    have hL : ∀ ω, |L n i ω| ≤ K := fun ω => abs_htSummand_le hp0 hp1 (y n) Y (hY n) i ω
    have hEL : |(Dn n).E (L n i)| ≤ K := FiniteDesign.abs_E_le _ hL
    have hnum : |L n i ω - (Dn n).E (L n i)| ≤ 2 * K :=
      (abs_sub _ _).trans (by linarith [hL ω])
    have hden : 0 < N n * sd n := mul_pos (hN n) (hsd n)
    simp only [X', B]
    rw [abs_div, abs_of_pos hden, div_le_div_iff₀ hden (by
      have := Real.sqrt_pos.mpr (hN n); positivity)]
    have hl := hlow n
    have hs0 : 0 ≤ Real.sqrt (N n) := Real.sqrt_nonneg _
    have hK0 : 0 ≤ K := by positivity
    calc |L n i ω - (Dn n).E (L n i)| * (σmin * Real.sqrt (N n))
        ≤ 2 * K * (σmin * Real.sqrt (N n)) :=
          mul_le_mul_of_nonneg_right hnum (by positivity)
      _ = 2 * K * (Real.sqrt (N n) * σmin) := by ring
      _ ≤ 2 * K * (Real.sqrt (N n) * (Real.sqrt (N n) * sd n)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl hs0) (by positivity)
      _ = 2 * K * (N n * sd n) := by
          rw [← mul_assoc (Real.sqrt (N n)), Real.mul_self_sqrt (hN n).le]
  have hsum : ∀ n ω, Causalean.Mathlib.Probability.SteinMethod.depSum (X' n) ω
      = (T n ω - (Dn n).E (T n)) / sd n := fun n ω => by
    simp only [Causalean.Mathlib.Probability.SteinMethod.depSum, X']
    rw [← Finset.sum_div, Finset.sum_sub_distrib, hT n ω, hET n]
    have := (hN n).ne'
    have := (hsd n).ne'
    field_simp
  have hmean : ∀ n i, (Dn n).E (X' n i) = 0 := fun n i => by
    simp only [X', div_eq_mul_inv]
    rw [FiniteDesign.E_mul_const, FiniteDesign.E_sub, FiniteDesign.E_const, sub_self, zero_mul]
  -- the rates
  set c1 : ℝ := (c : ℝ) ^ 3 * (2 * K / σmin) ^ 4
  set c2 : ℝ := (c : ℝ) ^ 2 * (2 * K / σmin) ^ 3
  have hinv : Tendsto (fun n : ℕ => 1 / ((k n : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hk
  have hrate1 : Tendsto (fun n => (c : ℝ) ^ 3 * (Fintype.card (U n) : ℝ) * (B n) ^ 4)
      atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ => c1 * (1 / ((k n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using hinv.const_mul c1
    refine hlim.congr fun n => ?_
    rw [hcardR]
    have hsN : Real.sqrt (N n) ^ 4 = N n ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (hN n).le]
    simp only [B, c1, div_pow, mul_pow, hsN]
    have := (hN n).ne'
    have := hσmin.ne'
    simp only [N] at this ⊢
    field_simp
  have hrate2 : Tendsto (fun n => (c : ℝ) ^ 2 * (Fintype.card (U n) : ℝ) * (B n) ^ 3)
      atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ => c2 * Real.sqrt (1 / ((k n : ℝ) + 1))) atTop (𝓝 0) := by
      have := ((Real.continuous_sqrt.tendsto 0).comp hinv).const_mul c2
      simpa using this
    refine hlim.congr fun n => ?_
    rw [hcardR]
    have hsN : Real.sqrt (N n) ^ 3 = N n * Real.sqrt (N n) := by
      rw [pow_succ, sq, Real.mul_self_sqrt (hN n).le]
    have hs1 : Real.sqrt (1 / N n) = 1 / Real.sqrt (N n) := by
      rw [Real.sqrt_div' _ (hN n).le, Real.sqrt_one]
    simp only [N] at hs1 hsN ⊢
    rw [hs1]
    simp only [B, c2, N, div_pow, mul_pow, hsN]
    have := (hN n).ne'
    have := Real.sqrt_pos.mpr (hN n)
    have := hσmin.ne'
    field_simp
  have hclt := Statistics.DesignBased.design_cdf_clt_of_depGraph_growing Dn T
    (fun n => Real.sqrt_pos.mp (hsd n)) X' DG (fun _ => c) hdeg B hB hbound hrate1 hrate2
    hmean hsum
  intro x
  simpa only [hAME] using hclt x

open MeasureTheory ProbabilityTheory Filter Topology in
/-- **Proposition 2.** Consider [`N = n + 1` intervention nodes](hyp:hcard), [Bernoulli(`p`) with
`p ∈ (0, 1)`](hyp:hp0,hp1), [circle averages](hyp:y) [bounded by `Y`](hyp:hY) (C2), [at most `c`
nodes sharing an interfering node with each node](hyp:hc) (C4a, which the paper derives from C3 and
C4), and [`sd(√N τ̂_HT) ≥ σ_min > 0` for all large `N`](hyp:hσmin,hσ) (the paper's condition that
`N·Var(τ̂_HT)` is bounded below for all large `N`). Then
[`(τ̂_HT − AME)/sd(τ̂_HT) ⇒ N(0, 1)`](goal): its CDF converges pointwise to `Φ`. -/
theorem tendsto_cdf_std_htEst {U : ℕ → Type*} [∀ n, Fintype (U n)] [∀ n, DecidableEq (U n)]
    (hcard : ∀ n, Fintype.card (U n) = n + 1) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (y : ∀ n, U n → (U n → Bool) → ℝ) (Y : ℝ) (hY : ∀ n i z, |y n i z| ≤ Y)
    (c : ℕ) (hc : ∀ n i, (univ.filter (fun j => InterfDep (y n) i j)).card ≤ c)
    (σmin : ℝ) (hσmin : 0 < σmin)
    (hσ : ∀ᶠ n : ℕ in atTop, σmin ≤ Real.sqrt ((bd p hp0 hp1).Var
      (fun z => Real.sqrt ((n : ℝ) + 1) * htEst (fun _ => p) (y n) z))) :
    ∀ x : ℝ, Tendsto (fun n => (bd p hp0 hp1).Pr (fun ω =>
      (htEst (fun _ => p) (y n) ω - EATE (bd p hp0 hp1) (y n))
        / Real.sqrt ((bd p hp0 hp1).Var (htEst (fun _ => p) (y n))) ≤ x))
      atTop (𝓝 (ProbabilityTheory.stdNormalCDF x)) := by
  intro x
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hσ
  refine (tendsto_add_atTop_iff_nat n₀).mp ?_
  exact tendsto_cdf_std_htEst_of_forall (U := fun n => U (n + n₀)) (fun n => n + n₀)
    (tendsto_add_atTop_nat n₀) (fun n => hcard (n + n₀)) hp0 hp1 (fun n => y (n + n₀)) Y
    (fun n => hY (n + n₀)) c (fun n => hc (n + n₀)) σmin hσmin
    (fun n => hn₀ (n + n₀) (Nat.le_add_left n₀ n)) x

end WangSamiiChangAronow
end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.WangSamiiChangAronow

@[deprecated (since := "2026-12-13")] alias wsca_prop2 := tendsto_cdf_std_htEst

end ExperimentLib.WangSamiiChangAronow
