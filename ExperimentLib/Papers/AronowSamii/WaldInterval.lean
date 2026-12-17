/-
Aronow & Samii (2017), Proposition 6.2 (Wald intervals), repaired. See
`docs/notes/aronow-samii-proof-check.md` (findings 2, 9 and 11).

The printed Condition 5 is vacuous (`literalDep_of_refl`), and even under its intended
dependency-graph reading the conclusion fails when `1/πᵢⱼ` is unbounded (finding 9). This file
proves the conclusion under:

* Condition 3 as printed (`|yᵢ(d)| ≤ c₁`, `|1/πᵢ(d)| ≤ c₂`);
* Condition 5 read as a dependency graph (`DepGraphIndicator`): a symmetric `h` with row sums at
  most `m`, such that blocks of units with no `h`-edge between them have independent exposures;
* Condition 6 (`N Var τ̂ → c > 0`) and `N → ∞`;
* the added hypothesis `|1/πᵢⱼ| ≤ c₃` for the same-exposure and cross-exposure joint
  probabilities (zero pairs allowed: `1/0 = 0` in Lean).

The proof follows the paper's. The variance estimator (11) is `N⁻²∑ᵢ∑ⱼ aᵢⱼ(Dᵢ, Dⱼ)` with
`aᵢⱼ = 0` off the dependency graph (`sum_vhatPair`, `vhatPair_eq_zero`), so Causalean's
`var_edge_sum_le` gives `Var(N V̂) = O(1/N)` (`Var_card_mul_htEffectVarEstA_le`), and Chebyshev
with Proposition 5.6 shows that `N V̂` falls below `(1 − η) N Var τ̂` with vanishing probability.
The normal limit of `(τ̂ − τ)/√Var τ̂` is Causalean's dependency-graph CLT
(`dependency_studentized_cdf`), and Causalean's
`conservative_wald_liminf_of_feasible_studentized_cdf` combines the two.
-/
module

public import ExperimentLib.Papers.AronowSamii.AronowSamiiAsymptotic
public import ExperimentLib.Statistics.DesignBased.BlockIndependence
public import Causalean.Experimentation.DesignBased.EdgeVarianceBound
public import Causalean.Experimentation.DesignBased.DependencyCLT
public import Causalean.Experimentation.DesignBased.WaldCoverage
public import Causalean.Stat.FiniteDesign.Chebyshev

@[expose] public section

open scoped BigOperators Topology
open Finset Filter
open Causalean.Experimentation.DesignBased
open Causalean.Experimentation.ExposureMappingInterference
open ExperimentLib.Statistics.DesignBased (ReadsBlock E_mul_eq_of_pmf_factor
  indepFun_blocks_of_pmf_factor)

namespace ExperimentLib

/-! ### Condition 5, read as a dependency graph -/

section DepGraph

variable {Ω : Type*} [Fintype Ω] {ι Δ : Type*} [DecidableEq Δ]

/-- **Condition 5's dependency indicator, intended reading** (§6.2): [`h` is a dependency
indicator](goal) for [a family of exposures](hyp:X) under [a design](hyp:D) if any two disjoint
blocks of units with no `h`-edge between them have independent exposures. The printed text
(`LiteralDepIndicator`) is vacuous; this is the dependency graph the paper's gloss and proof use.
-/
def DepGraphIndicator (D : FiniteDesign Ω) (X : ι → Ω → Δ) (h : ι → ι → Prop) : Prop :=
  ∀ Γ1 Γ2 : Finset ι, Disjoint Γ1 Γ2 → (∀ i ∈ Γ1, ∀ j ∈ Γ2, ¬ h i j ∧ ¬ h j i) →
    BlocksIndep D X Γ1 Γ2

end DepGraph

/-! ### The variance estimator as a sum over pairs -/

section Pairs

variable {Ω : Type*} [Fintype Ω] {ι Θ Δ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq Δ]
  (D : FiniteDesign Ω) (y : ι → Δ → ℝ) (f : Ω → Θ → Δ) (θ : ι → Θ)

/-- The [diagonal term of `V̂[ŷᵀ(d)]`](goal) for [unit `i`](hyp:i). -/
noncomputable def varDiagTerm (d : Δ) (i : ι) (z : Ω) : ℝ :=
  expoInd f θ i d z * (1 - prop D f θ i d) * (Yobs y f θ i z / prop D f θ i d) ^ 2

/-- The [pair term of `V̂[ŷᵀ(d)]`](goal) for [units `i ≠ j`](hyp:i,j). -/
noncomputable def varPairTerm (d : Δ) (i j : ι) (z : Ω) : ℝ :=
  expoInd f θ i d z * expoInd f θ j d z
    * ((propPairSame D f θ i j d - prop D f θ i d * prop D f θ j d) / propPairSame D f θ i j d)
    * ((Yobs y f θ i z / prop D f θ i d) * (Yobs y f θ j z / prop D f θ j d))

/-- The [pair term of the Young correction `Â₂(d)`](goal) for [units `i ≠ j`](hyp:i,j). -/
noncomputable def a2PairTerm (d : Δ) (i j : ι) (z : Ω) : ℝ :=
  (if propPairSame D f θ i j d = 0 then (1 : ℝ) else 0)
    * (expoInd f θ i d z * (Yobs y f θ i z) ^ 2 / (2 * prop D f θ i d)
      + expoInd f θ j d z * (Yobs y f θ j z) ^ 2 / (2 * prop D f θ j d))

/-- The [pair term of `Ĉov_A`'s first sum](goal) for [units `i ≠ j`](hyp:i,j). -/
noncomputable def crossPairTerm (dk dl : Δ) (i j : ι) (z : Ω) : ℝ :=
  expoInd f θ i dk z * expoInd f θ j dl z
    * ((propPairCross D f θ i j dk dl - prop D f θ i dk * prop D f θ j dl)
        / propPairCross D f θ i j dk dl)
    * ((Yobs y f θ i z / prop D f θ i dk) * (Yobs y f θ j z / prop D f θ j dl))

/-- The [pair term of `Ĉov_A`'s Young correction](goal) for [units `i`, `j`](hyp:i,j). -/
noncomputable def youngCrossTerm (dk dl : Δ) (i j : ι) (z : Ω) : ℝ :=
  (if propPairCross D f θ i j dk dl = 0 then (1 : ℝ) else 0)
    * (expoInd f θ i dk z * (Yobs y f θ i z) ^ 2 / (2 * prop D f θ i dk)
      + expoInd f θ j dl z * (Yobs y f θ j z) ^ 2 / (2 * prop D f θ j dl))

/-- The paper's `aᵢⱼ(Dᵢ, Dⱼ)`: [the sum of the terms of `N² V̂[τ̂(d_k, d_l)]` that involve units
`i` and `j`](goal) ([eq. (11)](hyp:dk,dl), [units](hyp:i,j)). -/
noncomputable def vhatPair (dk dl : Δ) (i j : ι) (z : Ω) : ℝ :=
  (if j = i then varDiagTerm D y f θ dk i z + varDiagTerm D y f θ dl i z
    else varPairTerm D y f θ dk i j z + a2PairTerm D y f θ dk i j z
      + varPairTerm D y f θ dl i j z + a2PairTerm D y f θ dl i j z
      - 2 * crossPairTerm D y f θ dk dl i j z)
  + 2 * youngCrossTerm D y f θ dk dl i j z

omit [DecidableEq Δ] in
lemma sum_ite_eq_add_erase (a : ℝ) (B : ι → ℝ) (i : ι) :
    ∑ j, (if j = i then a else B j) = a + ∑ j ∈ univ.erase i, B j := by
  rw [← Finset.add_sum_erase _ _ (mem_univ i), if_pos rfl]
  congr 1
  exact Finset.sum_congr rfl fun j hj => if_neg (Finset.ne_of_mem_erase hj)

/-- **The pair decomposition of eq. (11).** [`∑ᵢ ∑ⱼ aᵢⱼ` is the numerator of the variance
estimator](goal), so `V̂ = N⁻² ∑ᵢ ∑ⱼ aᵢⱼ`. -/
theorem sum_vhatPair (dk dl : Δ) (z : Ω) :
    ∑ i, ∑ j, vhatPair D y f θ dk dl i j z
      = htVarEst D y f θ dk z + htA2 D y f θ dk z + htVarEst D y f θ dl z + htA2 D y f θ dl z
        - 2 * htCovEstA D y f θ dk dl z := by
  have h1 : ∀ d, htVarEst D y f θ d z = ∑ i, varDiagTerm D y f θ d i z
      + ∑ i, ∑ j ∈ univ.erase i, varPairTerm D y f θ d i j z := fun _ => rfl
  have h2 : ∀ d, htA2 D y f θ d z = ∑ i, ∑ j ∈ univ.erase i, a2PairTerm D y f θ d i j z :=
    fun _ => rfl
  have h3 : htCovEstA D y f θ dk dl z = ∑ i, ∑ j ∈ univ.erase i, crossPairTerm D y f θ dk dl i j z
      - ∑ i, ∑ j, youngCrossTerm D y f θ dk dl i j z := rfl
  rw [h1, h1, h2, h2, h3]
  unfold vhatPair
  simp only [Finset.sum_add_distrib, sum_ite_eq_add_erase, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  ring


/-! #### Bounds on the pair terms -/

section Bounds

variable {D y f θ}
variable {c1 c2 c3 : ℝ} (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3)
  (hy : ∀ i d, |y i d| ≤ c1) (hπ : ∀ i d, |1 / prop D f θ i d| ≤ c2)

omit [Fintype Ω] [Fintype ι] [DecidableEq ι] in
lemma expoInd_nonneg' (i : ι) (d : Δ) (z : Ω) : 0 ≤ expoInd f θ i d z := by
  unfold expoInd FiniteDesign.ind; split_ifs <;> simp

omit [Fintype Ω] [Fintype ι] [DecidableEq ι] in
lemma expoInd_le_one' (i : ι) (d : Δ) (z : Ω) : expoInd f θ i d z ≤ 1 := by
  unfold expoInd FiniteDesign.ind; split_ifs <;> simp

omit [Fintype ι] [DecidableEq ι] in
lemma prop_mem (i : ι) (d : Δ) : 0 ≤ prop D f θ i d ∧ prop D f θ i d ≤ 1 :=
  ⟨D.Pr_nonneg _, D.Pr_le_one _⟩

omit [Fintype ι] [DecidableEq ι] in
lemma propPairCross_mem (i j : ι) (d d' : Δ) :
    0 ≤ propPairCross D f θ i j d d' ∧ propPairCross D f θ i j d d' ≤ 1 :=
  ⟨D.E_nonneg fun z => mul_nonneg (expoInd_nonneg' i d z) (expoInd_nonneg' j d' z),
    D.E_le_one fun z => by
      have := mul_le_mul (expoInd_le_one' (f := f) (θ := θ) i d z)
        (expoInd_le_one' (f := f) (θ := θ) j d' z) (expoInd_nonneg' j d' z) zero_le_one
      linarith⟩

omit [Fintype ι] [DecidableEq ι] in
include hc1 hy hπ in
lemma abs_Yobs_div_le (i : ι) (d : Δ) (z : Ω) :
    |Yobs y f θ i z / prop D f θ i d| ≤ c1 * c2 := by
  rw [div_eq_mul_one_div, abs_mul]
  exact mul_le_mul (hy i _) (hπ i d) (abs_nonneg _) hc1

omit [Fintype ι] [DecidableEq ι] in
lemma abs_propPair_weight_le {s a b : ℝ} (hs : 0 ≤ s ∧ s ≤ 1) (ha : 0 ≤ a ∧ a ≤ 1)
    (hb : 0 ≤ b ∧ b ≤ 1) (h3 : |1 / s| ≤ c3) : |(s - a * b) / s| ≤ c3 := by
  rw [div_eq_mul_one_div, abs_mul]
  have h1 : |s - a * b| ≤ 1 :=
    abs_le.mpr ⟨by nlinarith [mul_nonneg ha.1 hb.1], by nlinarith [mul_nonneg ha.1 hb.1]⟩
  calc |s - a * b| * |1 / s| ≤ 1 * c3 := mul_le_mul h1 h3 (abs_nonneg _) zero_le_one
    _ = c3 := one_mul _

omit [Fintype ι] [DecidableEq ι] in
include hy hπ in
lemma abs_young_le (i : ι) (d : Δ) (z : Ω) :
    |expoInd f θ i d z * (Yobs y f θ i z) ^ 2 / (2 * prop D f θ i d)| ≤ c1 ^ 2 * c2 / 2 := by
  have e : expoInd f θ i d z * (Yobs y f θ i z) ^ 2 / (2 * prop D f θ i d)
      = expoInd f θ i d z * (Yobs y f θ i z) ^ 2 * (1 / prop D f θ i d) / 2 := by ring
  rw [e, abs_div, abs_mul, abs_mul, abs_pow, abs_two]
  have hY : |Yobs y f θ i z| ^ 2 ≤ c1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hy i _) 2
  have := mul_le_mul
    (mul_le_mul (abs_expoInd_le (f := f) (θ := θ) i d z) hY (by positivity) zero_le_one)
    (hπ i d) (abs_nonneg _) (by positivity)
  linarith

/-- The bound `T₀ = c₃(c₁c₂)² + (c₁c₂)² + c₁²c₂` on each piece of `aᵢⱼ`. -/
def pairBound (c1 c2 c3 : ℝ) : ℝ := c3 * (c1 * c2) ^ 2 + (c1 * c2) ^ 2 + c1 ^ 2 * c2

include hc1 hc2 hc3 hy hπ in
omit [Fintype ι] [DecidableEq ι] in
lemma abs_varDiagTerm_le (d : Δ) (i : ι) (z : Ω) :
    |varDiagTerm D y f θ d i z| ≤ pairBound c1 c2 c3 := by
  unfold varDiagTerm pairBound
  rw [abs_mul, abs_mul, abs_pow]
  have hp := prop_mem (D := D) (f := f) (θ := θ) i d
  have h1 : |1 - prop D f θ i d| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h2 : |Yobs y f θ i z / prop D f θ i d| ^ 2 ≤ (c1 * c2) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) (abs_Yobs_div_le hc1 hy hπ i d z) 2
  have := mul_le_mul (mul_le_mul (abs_expoInd_le (f := f) (θ := θ) i d z) h1 (abs_nonneg _)
    zero_le_one) h2 (by positivity) (by norm_num)
  nlinarith [mul_nonneg hc3 (sq_nonneg (c1 * c2)), mul_nonneg (sq_nonneg c1) hc2]

include hc1 hc2 hc3 hy hπ in
omit [Fintype ι] [DecidableEq ι] in
lemma abs_cross_le (i j : ι) (d d' : Δ) (z : Ω) (h3 : |1 / propPairCross D f θ i j d d'| ≤ c3) :
    |expoInd f θ i d z * expoInd f θ j d' z
      * ((propPairCross D f θ i j d d' - prop D f θ i d * prop D f θ j d')
        / propPairCross D f θ i j d d')
      * ((Yobs y f θ i z / prop D f θ i d) * (Yobs y f θ j z / prop D f θ j d'))|
      ≤ pairBound c1 c2 c3 := by
  unfold pairBound
  rw [abs_mul, abs_mul, abs_mul, abs_mul]
  have hw := abs_propPair_weight_le (propPairCross_mem (D := D) (f := f) (θ := θ) i j d d')
    (prop_mem (D := D) (f := f) (θ := θ) i d) (prop_mem (D := D) (f := f) (θ := θ) j d') h3
  have hI := mul_le_mul (abs_expoInd_le (f := f) (θ := θ) i d z)
    (abs_expoInd_le (f := f) (θ := θ) j d' z) (abs_nonneg _) zero_le_one
  have hY := mul_le_mul (abs_Yobs_div_le hc1 hy hπ i d z) (abs_Yobs_div_le hc1 hy hπ j d' z)
    (abs_nonneg _) (by positivity)
  have := mul_le_mul (mul_le_mul hI hw (abs_nonneg _) (by norm_num)) hY (by positivity)
    (by linarith)
  nlinarith [sq_nonneg (c1 * c2), mul_nonneg (sq_nonneg c1) hc2]

include hc3 hy hπ in
omit [Fintype ι] [DecidableEq ι] in
lemma abs_youngPair_le (i j : ι) (d d' : Δ) (P : ℝ) (z : Ω) :
    |(if P = 0 then (1 : ℝ) else 0)
      * (expoInd f θ i d z * (Yobs y f θ i z) ^ 2 / (2 * prop D f θ i d)
        + expoInd f θ j d' z * (Yobs y f θ j z) ^ 2 / (2 * prop D f θ j d'))|
      ≤ pairBound c1 c2 c3 := by
  unfold pairBound
  have h1 := abs_young_le hy hπ i d z
  have h2 := abs_young_le hy hπ j d' z
  have hs := abs_add_le (expoInd f θ i d z * (Yobs y f θ i z) ^ 2 / (2 * prop D f θ i d))
    (expoInd f θ j d' z * (Yobs y f θ j z) ^ 2 / (2 * prop D f θ j d'))
  rw [abs_mul]
  have hite : |(if P = 0 then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> simp
  have := mul_le_mul hite (hs.trans (add_le_add h1 h2)) (abs_nonneg _) zero_le_one
  nlinarith [mul_nonneg hc3 (sq_nonneg (c1 * c2)), sq_nonneg (c1 * c2)]

include hc1 hc2 hc3 hy hπ in
omit [Fintype ι] in
/-- **Each `aᵢⱼ` is bounded** by `8 T₀`, under Condition 3 and [`|1/πᵢⱼ| ≤ c₃` for both
exposures and the cross pair](hyp:hkk,hll,hkl). The paper says Condition 3 alone suffices; it
does not (finding 9). -/
theorem abs_vhatPair_le (dk dl : Δ) (hkk : ∀ i j, |1 / propPairSame D f θ i j dk| ≤ c3)
    (hll : ∀ i j, |1 / propPairSame D f θ i j dl| ≤ c3)
    (hkl : ∀ i j, |1 / propPairCross D f θ i j dk dl| ≤ c3) (i j : ι) (z : Ω) :
    |vhatPair D y f θ dk dl i j z| ≤ 8 * pairBound c1 c2 c3 := by
  have e1 := abs_le.mp (abs_varDiagTerm_le hc1 hc2 hc3 hy hπ dk i z)
  have e2 := abs_le.mp (abs_varDiagTerm_le hc1 hc2 hc3 hy hπ dl i z)
  have e3 : |varPairTerm D y f θ dk i j z| ≤ pairBound c1 c2 c3 :=
    abs_cross_le hc1 hc2 hc3 hy hπ i j dk dk z (hkk i j)
  have e4 : |varPairTerm D y f θ dl i j z| ≤ pairBound c1 c2 c3 :=
    abs_cross_le hc1 hc2 hc3 hy hπ i j dl dl z (hll i j)
  have e5 : |crossPairTerm D y f θ dk dl i j z| ≤ pairBound c1 c2 c3 :=
    abs_cross_le hc1 hc2 hc3 hy hπ i j dk dl z (hkl i j)
  have e6 : |a2PairTerm D y f θ dk i j z| ≤ pairBound c1 c2 c3 :=
    abs_youngPair_le hc3 hy hπ i j dk dk _ z
  have e7 : |a2PairTerm D y f θ dl i j z| ≤ pairBound c1 c2 c3 :=
    abs_youngPair_le hc3 hy hπ i j dl dl _ z
  have e8 : |youngCrossTerm D y f θ dk dl i j z| ≤ pairBound c1 c2 c3 :=
    abs_youngPair_le hc3 hy hπ i j dk dl _ z
  rw [abs_le] at e3 e4 e5 e6 e7 e8
  unfold vhatPair
  split_ifs
  · exact abs_le.mpr ⟨by linarith, by linarith⟩
  · exact abs_le.mpr ⟨by linarith, by linarith⟩

end Bounds

/-! #### Locality of the pair terms -/

section Locality

omit [Fintype Ω] [Fintype ι] [DecidableEq ι] in
lemma readsBlock_expoInd (i : ι) (d : Δ) :
    ReadsBlock (expo f θ) {i} (expoInd f θ i d) := fun z z' h => by
  unfold expoInd FiniteDesign.ind
  simp only [h i (Finset.mem_singleton_self i)]

omit [Fintype ι] in
/-- [`aᵢⱼ` depends only on `(Dᵢ, Dⱼ)`](goal). -/
theorem readsBlock_vhatPair (dk dl : Δ) (i j : ι) :
    ReadsBlock (expo f θ) {i, j} (vhatPair D y f θ dk dl i j) := fun z z' h => by
  have hi : expo f θ i z = expo f θ i z' := h i (by simp)
  have hj : expo f θ j z = expo f θ j z' := h j (by simp)
  simp only [vhatPair, varDiagTerm, varPairTerm, a2PairTerm, crossPairTerm, youngCrossTerm,
    expoInd, FiniteDesign.ind, Yobs, hi, hj]

omit [Fintype ι] [DecidableEq ι] in
/-- Independent exposures of `i ≠ j` [factor the joint exposure probabilities](goal). -/
lemma propPairCross_eq_mul_of_indep {i j : ι} (hind : BlocksIndep D (expo f θ) {i} {j})
    (d d' : Δ) : propPairCross D f θ i j d d' = prop D f θ i d * prop D f θ j d' :=
  E_mul_eq_of_pmf_factor D (expo f θ) {i} {j} hind (readsBlock_expoInd f θ i d)
    (readsBlock_expoInd f θ j d')

omit [Fintype ι] in
/-- **`aᵢⱼ` vanishes off the dependency graph.** For [distinct units](hyp:hij) with [independent
exposures](hyp:hind) and [nonzero exposure probabilities](hyp:hk,hl), [`aᵢⱼ = 0`](goal): the
weights `(πᵢⱼ − πᵢπⱼ)/πᵢⱼ` vanish, and no Young correction applies since `πᵢⱼ ≠ 0`. -/
theorem vhatPair_eq_zero (dk dl : Δ) (hk : ∀ i, prop D f θ i dk ≠ 0)
    (hl : ∀ i, prop D f θ i dl ≠ 0) {i j : ι} (hij : i ≠ j)
    (hind : BlocksIndep D (expo f θ) {i} {j}) :
    vhatPair D y f θ dk dl i j = fun _ => 0 := by
  funext z
  have hs : ∀ d, propPairSame D f θ i j d = prop D f θ i d * prop D f θ j d :=
    fun d => propPairCross_eq_mul_of_indep D f θ hind d d
  have hc := propPairCross_eq_mul_of_indep D f θ hind dk dl
  have hji : ¬ j = i := fun h => hij h.symm
  simp only [vhatPair, varPairTerm, a2PairTerm, crossPairTerm, youngCrossTerm, hs, hc, hji,
    if_false, sub_self, zero_div, mul_zero, zero_mul, mul_eq_zero, hk, hl, or_self]
  simp

end Locality

/-! #### The variance of the estimator -/

section Variance

variable {D y f θ}

omit [Fintype ι] in
/-- **Pair terms far apart in the dependency graph are uncorrelated.** Under [Condition 5 as a
dependency graph](hyp:hdep) with [symmetric `h`](hyp:hsymm), if [no unit of `{i, j}` equals or
neighbours a unit of `{k, l}`](hyp:hno), then [`Cov(aᵢⱼ, a_kl) = 0`](goal). -/
theorem Cov_vhatPair_eq_zero (dk dl : Δ) (h : ι → ι → Prop) (hsymm : ∀ i j, h i j → h j i)
    (hdep : DepGraphIndicator D (expo f θ) h) (i j k l : ι)
    (hno : ¬ ((i = k ∨ h i k) ∨ (i = l ∨ h i l) ∨ (j = k ∨ h j k) ∨ (j = l ∨ h j l))) :
    D.Cov (vhatPair D y f θ dk dl i j) (vhatPair D y f θ dk dl k l) = 0 := by
  push Not at hno
  obtain ⟨⟨hik, hik'⟩, ⟨hil, hil'⟩, ⟨hjk, hjk'⟩, ⟨hjl, hjl'⟩⟩ := hno
  have hdisj : Disjoint ({i, j} : Finset ι) {k, l} := by
    simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left, Finset.mem_insert,
      Finset.mem_singleton]
    tauto
  have hedge : ∀ a ∈ ({i, j} : Finset ι), ∀ b ∈ ({k, l} : Finset ι), ¬ h a b ∧ ¬ h b a := by
    intro a ha b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      exact ⟨by assumption, fun hba => absurd (hsymm _ _ hba) (by assumption)⟩
  rw [D.Cov_eq, E_mul_eq_of_pmf_factor D (expo f θ) {i, j} {k, l} (hdep _ _ hdisj hedge)
    (readsBlock_vhatPair D y f θ dk dl i j) (readsBlock_vhatPair D y f θ dk dl k l), sub_self]

open Classical in
/-- **The paper's quadruple count.** Under Condition 3, [`|1/πᵢⱼ| ≤ c₃`](hyp:hkk,hll,hkl), and
Condition 5 as a dependency graph ([symmetric `h`](hyp:hsymm) with [row sums at most
`m`](hyp:hdeg) and [independent separated blocks](hyp:hdep)),
[`Var(∑ᵢ ∑ⱼ aᵢⱼ) ≤ 8 (8T₀)² (m + 1)³ N`](goal), so `Var(N V̂) = O(1/N)`. -/
theorem Var_sum_vhatPair_le {c1 c2 c3 : ℝ} (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3)
    (hy : ∀ i d, |y i d| ≤ c1) (hπ : ∀ i d, |1 / prop D f θ i d| ≤ c2)
    (dk dl : Δ) (hk : ∀ i, prop D f θ i dk ≠ 0) (hl : ∀ i, prop D f θ i dl ≠ 0)
    (hkk : ∀ i j, |1 / propPairSame D f θ i j dk| ≤ c3)
    (hll : ∀ i j, |1 / propPairSame D f θ i j dl| ≤ c3)
    (hkl : ∀ i j, |1 / propPairCross D f θ i j dk dl| ≤ c3)
    (h : ι → ι → Prop) (hsymm : ∀ i j, h i j → h j i) (m : ℕ)
    (hdeg : ∀ i, (univ.filter (h i)).card ≤ m) (hdep : DepGraphIndicator D (expo f θ) h) :
    D.Var (fun z => ∑ i, ∑ j, vhatPair D y f θ dk dl i j z)
      ≤ 8 * (8 * pairBound c1 c2 c3) ^ 2
        * (((m + 1 : ℕ) : ℝ) ^ 3 * (Fintype.card ι : ℝ)) := by
  have hT : 0 ≤ pairBound c1 c2 c3 := by unfold pairBound; positivity
  refine FiniteDesign.var_edge_sum_le D (vhatPair D y f θ dk dl) (fun a b => a = b ∨ h a b)
    (by positivity) (fun i j _ z => abs_vhatPair_le hc1 hc2 hc3 hy hπ dk dl hkk hll hkl i j z)
    (fun i j hij => hij.elim (fun e => Or.inl e.symm) fun e => Or.inr (hsymm i j e))
    (fun i => ?_) (fun i j hij => ?_) (fun i j k l hno => ?_)
  · calc (univ.filter fun j => i = j ∨ h i j).card ≤ (insert i (univ.filter (h i))).card :=
          Finset.card_le_card fun j hj => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            rcases hj with rfl | hj
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (by simpa using hj)
      _ ≤ (univ.filter (h i)).card + 1 := Finset.card_insert_le _ _
      _ ≤ m + 1 := by have := hdeg i; omega
  · push Not at hij
    refine vhatPair_eq_zero D y f θ dk dl hk hl hij.1 (hdep _ _ ?_ ?_)
    · exact Finset.disjoint_singleton.mpr hij.1
    · intro a ha b hb
      rw [Finset.mem_singleton] at ha hb
      subst ha hb
      exact ⟨hij.2, fun hba => hij.2 (hsymm _ _ hba)⟩
  · exact Cov_vhatPair_eq_zero dk dl h hsymm hdep i j k l hno

end Variance

/-! #### The unit contributions to `N(τ̂ − τ)` -/

section Summand

/-- [Unit `i`'s contribution to `N(τ̂(d_k, d_l) − τ(d_k, d_l))`](goal):
`1[Dᵢ = d_k] Yᵢ/πᵢ(d_k) − 1[Dᵢ = d_l] Yᵢ/πᵢ(d_l) − (yᵢ(d_k) − yᵢ(d_l))`. -/
noncomputable def htSummand (dk dl : Δ) (i : ι) (z : Ω) : ℝ :=
  expoInd f θ i dk z * Yobs y f θ i z / prop D f θ i dk
    - expoInd f θ i dl z * Yobs y f θ i z / prop D f θ i dl - (y i dk - y i dl)

omit [DecidableEq ι] in
lemma sum_htSummand (dk dl : Δ) (z : Ω) :
    ∑ i, htSummand D y f θ dk dl i z
      = (Fintype.card ι : ℝ) * (htEffect D y f θ dk dl z - tauTrue y dk dl) := by
  unfold htSummand htEffect htMean tauTrue muTrue htTotal
  simp only [Finset.sum_sub_distrib]
  rcases eq_or_ne (Fintype.card ι : ℝ) 0 with h0 | h0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (by exact_mod_cast h0)
    simp
  · field_simp

omit [Fintype ι] [DecidableEq ι] in
lemma E_expoInd_mul_Yobs_div (i : ι) (d : Δ) (hπ : prop D f θ i d ≠ 0) :
    D.E (fun z => expoInd f θ i d z * Yobs y f θ i z / prop D f θ i d) = y i d := by
  have e : ∀ z, expoInd f θ i d z * Yobs y f θ i z / prop D f θ i d
      = expoInd f θ i d z * (y i d / prop D f θ i d) := fun z => by
    unfold expoInd FiniteDesign.ind Yobs
    split_ifs with h
    · rw [h]; ring
    · ring
  rw [D.E_congr e, D.E_mul_const, E_expoInd]
  field_simp

omit [Fintype ι] [DecidableEq ι] in
lemma E_htSummand (dk dl : Δ) (i : ι) (hk : prop D f θ i dk ≠ 0) (hl : prop D f θ i dl ≠ 0) :
    D.E (htSummand D y f θ dk dl i) = 0 := by
  unfold htSummand
  rw [D.E_sub, D.E_sub, E_expoInd_mul_Yobs_div D y f θ i dk hk,
    E_expoInd_mul_Yobs_div D y f θ i dl hl, D.E_const]
  ring

omit [Fintype ι] [DecidableEq ι] in
lemma readsBlock_htSummand (dk dl : Δ) (i : ι) :
    ReadsBlock (expo f θ) {i} (htSummand D y f θ dk dl i) := fun z z' h => by
  have hi : expo f θ i z = expo f θ i z' := h i (Finset.mem_singleton_self i)
  simp only [htSummand, expoInd, FiniteDesign.ind, Yobs, hi]

omit [Fintype ι] [DecidableEq ι] in
lemma abs_htSummand_le {c1 c2 : ℝ} (hc1 : 0 ≤ c1) (hy : ∀ i d, |y i d| ≤ c1)
    (hπ : ∀ i d, |1 / prop D f θ i d| ≤ c2) (dk dl : Δ) (i : ι) (z : Ω) :
    |htSummand D y f θ dk dl i z| ≤ 2 * (c1 * c2) + 2 * c1 := by
  have hb : ∀ d, |expoInd f θ i d z * Yobs y f θ i z / prop D f θ i d| ≤ c1 * c2 := fun d => by
    rw [mul_div_assoc, abs_mul]
    have := mul_le_mul (abs_expoInd_le (f := f) (θ := θ) i d z)
      (abs_Yobs_div_le hc1 hy hπ i d z) (abs_nonneg _) zero_le_one
    linarith
  have h1 := abs_le.mp (hb dk)
  have h2 := abs_le.mp (hb dl)
  have h3 := abs_le.mp (hy i dk)
  have h4 := abs_le.mp (hy i dl)
  unfold htSummand
  exact abs_le.mpr ⟨by linarith, by linarith⟩

open Causalean.Mathlib.Probability.SteinMethod in
/-- [The dependency graph of the unit contributions](goal) `htSummand`: `i ~ j` iff `i = j` or
`hᵢⱼ = 1`, for [a symmetric](hyp:hsymm) [Condition 5 indicator](hyp:hdep). -/
noncomputable def summandDepGraph [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (dk dl : Δ)
    (h : ι → ι → Prop) (hsymm : ∀ i j, h i j → h j i)
    (hdep : DepGraphIndicator D (expo f θ) h) :
    DepGraph (htSummand D y f θ dk dl) D.toMeasure where
  G a b := a = b ∨ h a b
  decG := Classical.decRel _
  refl _ := Or.inl rfl
  symm a b hab := hab.elim (fun e => Or.inl e.symm) fun e => Or.inr (hsymm a b e)
  meas _ := measurable_of_finite _
  indep A B hAB := indepFun_blocks_of_pmf_factor D (expo f θ) A B
    (hdep A B (Finset.disjoint_left.mpr fun {a} ha hb => hAB a ha a hb (Or.inl rfl))
      fun a ha b hb => ⟨fun e => hAB a ha b hb (Or.inr e),
        fun e => hAB a ha b hb (Or.inr (hsymm _ _ e))⟩)
    _ (readsBlock_htSummand D y f θ dk dl)

open Classical Causalean.Mathlib.Probability.SteinMethod in
lemma card_nbhd_summandDepGraph_le [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (dk dl : Δ)
    (h : ι → ι → Prop) (hsymm : ∀ i j, h i j → h j i)
    (hdep : DepGraphIndicator D (expo f θ) h) (m : ℕ)
    (hdeg : ∀ i, (univ.filter (h i)).card ≤ m) (i : ι) :
    ((summandDepGraph D y f θ dk dl h hsymm hdep).nbhd i).card ≤ m + 1 := by
  calc ((summandDepGraph D y f θ dk dl h hsymm hdep).nbhd i).card
      ≤ (insert i (univ.filter (h i))).card := Finset.card_le_card fun j hj => by
        rw [DepGraph.mem_nbhd_iff] at hj
        change i = j ∨ h i j at hj
        rcases hj with rfl | hj
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (by simpa using hj)
    _ ≤ (univ.filter (h i)).card + 1 := Finset.card_insert_le _ _
    _ ≤ m + 1 := by have := hdeg i; omega

end Summand

/-! #### One stage: the second moment of `N(τ̂ − τ)` and the undershoot of `N V̂` -/

section Stage

omit [DecidableEq ι] in
/-- [`E[(∑ᵢ Xᵢ)²] = N² Var τ̂`](goal) for the unit contributions `Xᵢ` of `htSummand`, given
[nonzero exposure probabilities](hyp:hk,hl). -/
lemma E_sum_htSummand_sq (dk dl : Δ) (hk : ∀ i, prop D f θ i dk ≠ 0)
    (hl : ∀ i, prop D f θ i dl ≠ 0) :
    D.E (fun ω => (∑ i, htSummand D y f θ dk dl i ω) ^ 2)
      = (Fintype.card ι : ℝ) ^ 2 * D.Var (htEffect D y f θ dk dl) := by
  set N : ℝ := (Fintype.card ι : ℝ)
  have hsum : ∀ ω, ∑ i, htSummand D y f θ dk dl i ω
      = N * htEffect D y f θ dk dl ω - N * tauTrue y dk dl := fun ω => by
    rw [sum_htSummand]; ring
  have hE := E_htEffect D y f θ dk dl hk hl
  have hEX : D.E (fun ω => N * htEffect D y f θ dk dl ω - N * tauTrue y dk dl) = 0 := by
    rw [D.E_sub, D.E_const_mul, D.E_const, hE]; ring
  have hV := D.Var_eq (fun ω => N * htEffect D y f θ dk dl ω - N * tauTrue y dk dl)
  rw [Var_affine, hEX] at hV
  rw [D.E_congr fun ω => by rw [hsum ω]]
  linarith

open Classical in
/-- **The undershoot bound.** At one stage with [`N > 0`](hyp:hN) and [`N Var τ̂ > 0`](hyp:hV),
under the hypotheses of `Var_sum_vhatPair_le` and [distinct exposures](hyp:hne), for
[`η > 0`](hyp:hη), [`Pr(N V̂ < (1 − η) N Var τ̂) ≤ 8 (8T₀)² (m + 1)³ / (N (η N Var τ̂)²)`](goal)
(Chebyshev with Proposition 5.6). -/
theorem Pr_undershoot_le {c1 c2 c3 : ℝ} (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3)
    (hy : ∀ i d, |y i d| ≤ c1) (hπ : ∀ i d, |1 / prop D f θ i d| ≤ c2)
    (dk dl : Δ) (hne : dk ≠ dl) (hk : ∀ i, prop D f θ i dk ≠ 0) (hl : ∀ i, prop D f θ i dl ≠ 0)
    (hkk : ∀ i j, |1 / propPairSame D f θ i j dk| ≤ c3)
    (hll : ∀ i j, |1 / propPairSame D f θ i j dl| ≤ c3)
    (hkl : ∀ i j, |1 / propPairCross D f θ i j dk dl| ≤ c3)
    (h : ι → ι → Prop) (hsymm : ∀ i j, h i j → h j i) (m : ℕ)
    (hdeg : ∀ i, (univ.filter (h i)).card ≤ m) (hdep : DepGraphIndicator D (expo f θ) h)
    (hN : 0 < (Fintype.card ι : ℝ))
    (hV : 0 < (Fintype.card ι : ℝ) * D.Var (htEffect D y f θ dk dl)) {η : ℝ} (hη : 0 < η) :
    D.Pr (fun ω => (Fintype.card ι : ℝ) * htEffectVarEstA D y f θ dk dl ω
        < (1 - η) * ((Fintype.card ι : ℝ) * D.Var (htEffect D y f θ dk dl)))
      ≤ 8 * (8 * pairBound c1 c2 c3) ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 3
        / ((Fintype.card ι : ℝ) * (η * ((Fintype.card ι : ℝ) * D.Var (htEffect D y f θ dk dl))) ^ 2)
      := by
  set N : ℝ := (Fintype.card ι : ℝ) with hNdef
  set V : ℝ := D.Var (htEffect D y f θ dk dl)
  set W : Ω → ℝ := fun ω => N * htEffectVarEstA D y f θ dk dl ω with hW
  set S : Ω → ℝ := fun ω => ∑ i, ∑ j, vhatPair D y f θ dk dl i j ω
  have hWS : ∀ ω, W ω = N⁻¹ * S ω := fun ω => by
    simp only [hW, S, sum_vhatPair, htEffectVarEstA, ← hNdef]
    field_simp
  have hEW : N * V ≤ D.E W := by
    have hc := isConservative_htEffectVarEstA D y f θ dk dl hne hk hl
    rw [show D.E W = N * D.E (htEffectVarEstA D y f θ dk dl) from D.E_const_mul _ _]
    exact mul_le_mul_of_nonneg_left hc hN.le
  have hVarW : D.Var W ≤ 8 * (8 * pairBound c1 c2 c3) ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 3 / N := by
    rw [D.Var_congr hWS, FiniteDesign.Var_const_mul]
    have hS := Var_sum_vhatPair_le hc1 hc2 hc3 hy hπ dk dl hk hl hkk hll hkl h hsymm m hdeg hdep
    rw [inv_pow, ← div_eq_inv_mul, div_le_div_iff₀ (by positivity) hN]
    calc D.Var S * N ≤ 8 * (8 * pairBound c1 c2 c3) ^ 2 * (((m + 1 : ℕ) : ℝ) ^ 3 * N) * N :=
          mul_le_mul_of_nonneg_right hS hN.le
      _ = _ := by ring
  have hε : 0 < η * (N * V) := mul_pos hη hV
  calc D.Pr (fun ω => W ω < (1 - η) * (N * V))
      ≤ D.Pr (fun ω => η * (N * V) ≤ |W ω - D.E W|) := D.Pr_mono _ _ fun ω hω => by
        rw [abs_sub_comm]
        exact le_trans (by linarith) (le_abs_self _)
    _ ≤ D.Var W / (η * (N * V)) ^ 2 := D.chebyshev W hε
    _ ≤ 8 * (8 * pairBound c1 c2 c3) ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 3 / N / (η * (N * V)) ^ 2 :=
        div_le_div_of_nonneg_right hVarW (by positivity)
    _ = _ := by rw [div_div]

end Stage

end Pairs

/-! ### Proposition 6.2, repaired -/

section Wald

lemma studentize_eq {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * x / Real.sqrt (a ^ 2 * b) = Real.sqrt a * x / Real.sqrt (a * b) := by
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.2 hb
  rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le, Real.sqrt_mul ha.le]
  rw [mul_div_mul_left _ _ ha.ne', mul_div_mul_left _ _ hsa.ne']

open Classical Causalean.Mathlib.Probability.SteinMethod in
/-- **Aronow & Samii, Proposition 6.2, repaired.** Along [a sequence of experiments](hyp:Exp)
with [two distinct exposures](hyp:dk,dl,hne) of [nonzero probability](hyp:hk,hl), assume
Condition 3 ([outcomes bounded by `c₁`](hyp:c1,hc1,hy) and [inverse exposure probabilities
bounded by `c₂`](hyp:c2,hc2,hπ)); Condition 5 read as a dependency graph ([a symmetric
indicator `h`](hyp:h,hsymm) with [at most `m` neighbours per unit](hyp:m,hdeg) such that
[blocks with no `h`-edge between them have independent exposures](hyp:hdep)); [`N → ∞`](hyp:hN);
Condition 6 ([`N Var τ̂ → c > 0`](hyp:c,hc,hvar)); and, beyond the paper, [`|1/πᵢⱼ| ≤ c₃` for
the joint exposure probabilities of both exposures and the cross pair](hyp:c3,hc3,hkk,hll,hkl)
(pairs with `πᵢⱼ = 0` allowed). Then for [`z ≥ 0` with `Φ(z) = 1 − α/2`](hyp:α,z,hz0,hz)
[the Wald interval `τ̂ ± z √V̂`, with `V̂` the estimator (11), covers `τ(d_k, d_l)` with liminf
probability at least `1 − α`](goal). Without the bound on `1/πᵢⱼ` the conclusion fails (finding
9), and with Condition 5 as printed it fails too (finding 2). -/
theorem htEffect_wald_coverage (Exp : ℕ → Experiment) (dk dl : ∀ n, (Exp n).Δ)
    (hne : ∀ n, dk n ≠ dl n)
    (hk : ∀ n i, prop (Exp n).D (Exp n).f (Exp n).θ i (dk n) ≠ 0)
    (hl : ∀ n i, prop (Exp n).D (Exp n).f (Exp n).θ i (dl n) ≠ 0)
    {c1 c2 c3 : ℝ} (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3)
    (hy : ∀ n i d, |(Exp n).y i d| ≤ c1)
    (hπ : ∀ n i d, |1 / prop (Exp n).D (Exp n).f (Exp n).θ i d| ≤ c2)
    (hkk : ∀ n i j, |1 / propPairSame (Exp n).D (Exp n).f (Exp n).θ i j (dk n)| ≤ c3)
    (hll : ∀ n i j, |1 / propPairSame (Exp n).D (Exp n).f (Exp n).θ i j (dl n)| ≤ c3)
    (hkl : ∀ n i j, |1 / propPairCross (Exp n).D (Exp n).f (Exp n).θ i j (dk n) (dl n)| ≤ c3)
    (h : ∀ n, (Exp n).ι → (Exp n).ι → Prop) (hsymm : ∀ n i j, h n i j → h n j i) (m : ℕ)
    (hdeg : ∀ n i, (univ.filter (h n i)).card ≤ m)
    (hdep : ∀ n, DepGraphIndicator (Exp n).D (expo (Exp n).f (Exp n).θ) (h n))
    (hN : Tendsto (fun n => (Exp n).N) atTop atTop)
    {c : ℝ} (hc : 0 < c)
    (hvar : Tendsto (fun n => ((Exp n).N : ℝ)
      * (Exp n).D.Var (htEffect (Exp n).D (Exp n).y (Exp n).f (Exp n).θ (dk n) (dl n)))
      atTop (𝓝 c))
    (α z : ℝ) (hz0 : 0 ≤ z) (hz : stdNormalCdf z = 1 - α / 2) :
    1 - α ≤ liminf (fun n => (Exp n).D.Pr (fun ω =>
      |tauTrue (Exp n).y (dk n) (dl n)
          - htEffect (Exp n).D (Exp n).y (Exp n).f (Exp n).θ (dk n) (dl n) ω|
        ≤ z * Real.sqrt
          (htEffectVarEstA (Exp n).D (Exp n).y (Exp n).f (Exp n).θ (dk n) (dl n) ω))) atTop := by
  let _ : ∀ n, MeasurableSpace (Exp n).Ω := fun _ => ⊤
  have _ : ∀ n, MeasurableSingletonClass (Exp n).Ω :=
    fun _ => ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  -- the population size and the oracle variance
  let NN : ℕ → ℝ := fun n => ((Exp n).N : ℝ)
  let V : ℕ → ℝ := fun n =>
    (Exp n).D.Var (htEffect (Exp n).D (Exp n).y (Exp n).f (Exp n).θ (dk n) (dl n))
  have hNreal : Tendsto NN atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hNpos : ∀ᶠ n in atTop, 0 < NN n := hNreal.eventually_gt_atTop 0
  have hNV : ∀ᶠ n in atTop, c / 2 < NN n * V n := hvar.eventually (Ioi_mem_nhds (by linarith))
  -- positive stand-ins for the normalization and the variance scale
  let m' : ℕ → ℝ := fun n => if 0 < NN n then NN n else 1
  let v' : ℕ → ℝ := fun n => if 0 < NN n * V n then NN n * V n else 1
  have hm'pos : ∀ n, 0 < m' n := fun n => by
    simp only [m']; split_ifs with hn
    · exact hn
    · exact one_pos
  have hv'pos : ∀ n, 0 < v' n := fun n => by
    simp only [v']; split_ifs with hn
    · exact hn
    · exact one_pos
  -- the CLT for the unit contributions
  let X : ∀ n, (Exp n).ι → (Exp n).Ω → ℝ := fun n =>
    htSummand (Exp n).D (Exp n).y (Exp n).f (Exp n).θ (dk n) (dl n)
  let vv : ℕ → ℝ := fun n => (Exp n).D.E (fun ω => depSum (X n) ω ^ 2)
  have hvv : ∀ n, vv n = NN n ^ 2 * V n := fun n =>
    E_sum_htSummand_sq (Exp n).D (Exp n).y (Exp n).f (Exp n).θ (dk n) (dl n) (hk n) (hl n)
  have hvc : ∀ᶠ n in atTop, c / 2 * (Fintype.card (Exp n).ι : ℝ) ≤ vv n := by
    filter_upwards [hNpos, hNV] with n hn hnv
    rw [hvv]
    change c / 2 * NN n ≤ NN n ^ 2 * V n
    nlinarith
  have hclt0 := fun t => dependency_studentized_cdf (fun n => (Exp n).D) X
    (fun n => summandDepGraph (Exp n).D (Exp n).y (Exp n).f (Exp n).θ (dk n) (dl n) (h n)
      (hsymm n) (hdep n)) (m + 1)
    (fun n i => card_nbhd_summandDepGraph_le (Exp n).D (Exp n).y (Exp n).f (Exp n).θ (dk n) (dl n)
      (h n) (hsymm n) (hdep n) m (hdeg n) i)
    (2 * (c1 * c2) + 2 * c1) (by positivity)
    (fun n i ω => abs_htSummand_le (Exp n).D (Exp n).y (Exp n).f (Exp n).θ hc1 (hy n) (hπ n)
      (dk n) (dl n) i ω)
    (fun n i => E_htSummand (Exp n).D (Exp n).y (Exp n).f (Exp n).θ (dk n) (dl n) i (hk n i)
      (hl n i))
    vv (fun _ => rfl) (c / 2) (by positivity) hvc hN t
  have hclt : ∀ t : ℝ, Tendsto (fun n => (Exp n).D.Pr (fun ω =>
      Real.sqrt (m' n) * (htEffect (Exp n).D (Exp n).y (Exp n).f (Exp n).θ (dk n) (dl n) ω
        - tauTrue (Exp n).y (dk n) (dl n)) / Real.sqrt (v' n) ≤ t))
      atTop (𝓝 (stdNormalCdf t)) := by
    intro t
    refine (hclt0 t).congr' ?_
    filter_upwards [hNpos, hNV] with n hn hnv
    have hnv' : 0 < NN n * V n := by linarith
    have hVpos : 0 < V n := pos_of_mul_pos_right hnv' hn.le
    refine (Exp n).D.Pr_congr _ _ fun ω => ?_
    have hm : m' n = NN n := if_pos hn
    have hv : v' n = NN n * V n := if_pos hnv'
    have hd : depSum (X n) ω = NN n * (htEffect (Exp n).D (Exp n).y (Exp n).f (Exp n).θ (dk n)
        (dl n) ω - tauTrue (Exp n).y (dk n) (dl n)) :=
      sum_htSummand (Exp n).D (Exp n).y (Exp n).f (Exp n).θ (dk n) (dl n) ω
    rw [hm, hv, hd, hvv, studentize_eq hn hVpos]
  -- the undershoot of `N V̂`
  have hVhat : ∀ η : ℝ, 0 < η → Tendsto (fun n => (Exp n).D.Pr (fun ω =>
      NN n * htEffectVarEstA (Exp n).D (Exp n).y (Exp n).f (Exp n).θ (dk n) (dl n) ω
        < (1 - η) * v' n)) atTop (𝓝 0) := by
    intro η hη
    set K : ℝ := 8 * (8 * pairBound c1 c2 c3) ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 3
    have hK : 0 ≤ K := by
      have : 0 ≤ pairBound c1 c2 c3 := by unfold pairBound; positivity
      positivity
    have hlim : Tendsto (fun n => K / (NN n * (η * (c / 2)) ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hNreal.atTop_mul_const (by positivity))
    refine squeeze_zero' (Eventually.of_forall fun n => (Exp n).D.Pr_nonneg _) ?_ hlim
    filter_upwards [hNpos, hNV] with n hn hnv
    have hnv' : 0 < NN n * V n := by linarith
    have hv : v' n = NN n * V n := if_pos hnv'
    rw [hv]
    refine (Pr_undershoot_le (Exp n).D (Exp n).y (Exp n).f (Exp n).θ hc1 hc2 hc3 (hy n) (hπ n)
      (dk n) (dl n) (hne n) (hk n) (hl n) (hkk n) (hll n) (hkl n) (h n) (hsymm n) m (hdeg n)
      (hdep n) hn hnv' hη).trans ?_
    refine div_le_div_of_nonneg_left hK (by positivity) ?_
    refine mul_le_mul_of_nonneg_left ?_ hn.le
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hnv.le hη.le) 2
  have hW := conservative_wald_liminf_of_feasible_studentized_cdf (fun n => (Exp n).D)
    (fun n => htEffect (Exp n).D (Exp n).y (Exp n).f (Exp n).θ (dk n) (dl n))
    (fun n => tauTrue (Exp n).y (dk n) (dl n)) v' m'
    (fun n ω => NN n * htEffectVarEstA (Exp n).D (Exp n).y (Exp n).f (Exp n).θ (dk n) (dl n) ω)
    hm'pos hv'pos hVhat α z hclt hz0 hz
  refine hW.trans_eq (Filter.liminf_congr ?_)
  filter_upwards [hNpos] with n hn
  refine (Exp n).D.Pr_congr _ _ fun ω => ?_
  have hm : m' n = NN n := if_pos hn
  rw [hm, mul_div_cancel_left₀ _ hn.ne']

end Wald

/-! ### The gap in the paper's proof: Condition 3 does not bound `aᵢⱼ` -/

section Unbounded

/-- The two-unit design of finding 9: `P(D₁ = D₂) = 2ε`, split equally, so `πᵢ(d) = 1/2` and
`π₁₂(1, 1) = ε`. -/
noncomputable def tinyPairDesign (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 2) :
    FiniteDesign (Bool × Bool) where
  p z := if z.1 = z.2 then ε else 1 / 2 - ε
  p_nonneg z := by split_ifs <;> linarith
  p_sum := by simp [Fintype.sum_prod_type]; ring

/-- **Condition 3 does not bound the terms of `V̂`.** The proof of Proposition 6.2 says every
`aᵢⱼ(Dᵢ, Dⱼ)` is bounded by a constant "by Condition 3". For [every `K`](hyp:K) there is a
two-unit design with `πᵢ(d) = 1/2` and outcomes `±1` (Condition 3 with `c₁ = 1`, `c₂ = 2`) in
which [the pair term of `V̂[ŷᵀ(1)]` exceeds `K` at an assignment of positive probability](goal):
it equals `1/ε − 4` when `π₁₂(1) = ε`. At the witness assignment (`d = true`, `i = false`,
`j = true`, both coordinates `true`) every other summand of `aᵢⱼ` vanishes: the `d_l` and cross
indicators are `0`, and `πᵢⱼ ≠ 0` removes the Young terms. So `aᵢⱼ` itself equals this term,
not just one piece of it. This is the step that fails in finding 9; the repair bounds `1/πᵢⱼ`. -/
theorem varPairTerm_unbounded (K : ℝ) :
    ∃ D : FiniteDesign (Bool × Bool),
      (∀ i d, |1 / prop D (fun z (t : Bool) => if t then z.2 else z.1) id i d| ≤ 2) ∧
      ∃ z, 0 < D.p z ∧ K < |varPairTerm D (fun (i : Bool) (_ : Bool) => if i then (-1 : ℝ) else 1)
        (fun z (t : Bool) => if t then z.2 else z.1) id true false true z| := by
  set ε : ℝ := 1 / (4 * (|K| + 5)) with hε
  have hK : 0 < |K| + 5 := by positivity
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 / 2 := by
    rw [hε, div_le_div_iff₀ (by positivity) two_pos]; linarith [abs_nonneg K]
  refine ⟨tinyPairDesign ε hε0.le hε1, fun i d => ?_, (true, true), ?_, ?_⟩
  · have : prop (tinyPairDesign ε hε0.le hε1) (fun z (t : Bool) => if t then z.2 else z.1) id i d
        = 1 / 2 := by
      cases i <;> cases d <;>
        simp [prop, FiniteDesign.Pr, FiniteDesign.E, FiniteDesign.ind, expo, tinyPairDesign,
          Fintype.sum_prod_type]
    rw [this]; norm_num
  · simp [tinyPairDesign, hε0]
  · have hp : ∀ i, prop (tinyPairDesign ε hε0.le hε1) (fun z (t : Bool) => if t then z.2 else z.1)
        id i true = 1 / 2 := fun i => by
      cases i <;>
        simp [prop, FiniteDesign.Pr, FiniteDesign.E, FiniteDesign.ind, expo, tinyPairDesign,
          Fintype.sum_prod_type]
    have hpp : propPairSame (tinyPairDesign ε hε0.le hε1)
        (fun z (t : Bool) => if t then z.2 else z.1) id false true true = ε := by
      simp [propPairSame, FiniteDesign.E, expoInd, FiniteDesign.ind, expo, tinyPairDesign,
        Fintype.sum_prod_type]
    have e : varPairTerm (tinyPairDesign ε hε0.le hε1)
        (fun (i : Bool) (_ : Bool) => if i then (-1 : ℝ) else 1)
        (fun z (t : Bool) => if t then z.2 else z.1) id true false true (true, true)
        = 1 / ε - 4 := by
      unfold varPairTerm
      rw [hpp, hp, hp]
      simp [expoInd, FiniteDesign.ind, expo, Yobs]
      field_simp
      ring
    rw [e, abs_of_pos (by rw [hε]; field_simp; linarith [abs_nonneg K]), hε]
    field_simp
    linarith [le_abs_self K]

end Unbounded

end ExperimentLib
