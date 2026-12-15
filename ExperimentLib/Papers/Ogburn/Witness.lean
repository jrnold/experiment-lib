/-
Non-vacuity witnesses for the Ogburn et al. formalization.

* `witness_identification`: two units whose treatment errors share a latent trait and whose
  outcome errors share another (latent dependence inside each block), with (A1) as a product of
  the two blocks, full positivity and homogeneous outcome means. So the hypotheses of
  `gFormula`, `gFormula_pooled`, `psiPool_eq_causal` and `eif_doubleRobust_h` hold at once, and
  `witness_identification_pooled` applies `gFormula_pooled` to the example.
* `witness_tmle`: the TMLE fluctuation has a unique root for two units with outcomes `0` and `1`.
* `tendsto_cdf_depSum_signs`: every hypothesis of `tendsto_cdf_depSum_of_var_floor` (dependency
  graph, bounded summands, mean zero, variance floor, growth rate) holds for i.i.d. signs, so its
  conclusion is the classical CLT.
-/
module

public import ExperimentLib.Papers.Ogburn.Assumptions
public import ExperimentLib.Papers.Ogburn.DoubleRobust
public import ExperimentLib.Papers.Ogburn.TMLE

@[expose] public section

open scoped BigOperators
open Finset Filter Topology MeasureTheory ProbabilityTheory
open Causalean.Experimentation.DesignBased
open Causalean.Mathlib.Probability.SteinMethod

namespace ExperimentLib
namespace Ogburn
namespace Witness

/-! ### Identification: latent dependence inside each block -/

/-- A [law on two binary errors that share a latent trait](goal): they agree with probability
`3/4`, and each is a fair coin. -/
noncomputable def corr : FiniteDesign (Bool × Bool) where
  p a := if a.1 = a.2 then 3 / 8 else 1 / 8
  p_nonneg a := by split_ifs <;> norm_num
  p_sum := by norm_num [Fintype.sum_prod_type, Fintype.sum_bool]

/-- The [joint law of the pre-outcome errors `a` and the outcome errors `b`](goal): the product
of two latent-dependence blocks, so (A1) holds. -/
noncomputable def joint : FiniteDesign ((Bool × Bool) × (Bool × Bool)) where
  p ω := corr.p ω.1 * corr.p ω.2
  p_nonneg ω := mul_nonneg (corr.p_nonneg _) (corr.p_nonneg _)
  p_sum := by
    simp only [corr, Fintype.sum_prod_type, Fintype.sum_bool]
    norm_num

/-- The [error of unit `i`](goal) in a block: unit `false` reads the first coordinate, unit
`true` the second. -/
def err (i : Bool) (a : Bool × Bool) : Bool := if i then a.2 else a.1

/-- The [treatment summary](goal) `Vᵢ = (Xᵢ, X_j)`, own and alter's treatment, with `Xᵢ` the
treatment error itself (`f_X` is the identity). -/
def wV (i : Bool) (a : Bool × Bool) : Bool × Bool := (err i a, err (!i) a)

/-- [Treat both units](goal): `V*ᵢ = (1, 1)`. -/
def wVs (_ : Bool) (_ : Bool × Bool) : Bool × Bool := (true, true)

/-- [No covariates](goal). -/
def wW (_ : Bool) (_ : Bool × Bool) : Unit := ()

/-- The [outcome model](goal) `Yᵢ = Xᵢ + X_j/2 + ε_{Y,i}`, common to both units. -/
noncomputable def wF (i : Bool) (v : Bool × Bool) (_ : Unit) (b : Bool × Bool) : ℝ :=
  bit v.1 + bit v.2 / 2 + bit (err i b)

lemma joint_blockIndep : BlockIndep joint corr corr := fun _ _ => rfl

/-- [The two errors in a block are dependent](goal): `E[ε₁ε₂] = 3/8 ≠ 1/4`. -/
lemma corr_not_indep : ¬ PairIndep corr (fun a => a.1) (fun a => a.2) := by
  intro h
  have := h bit bit
  simp [FiniteDesign.E, corr, bit, Fintype.sum_prod_type] at this
  norm_num at this

/-- [Every value of `Vᵢ` has positive probability](goal), so positivity holds for every
intervention. -/
lemma hJoint_wV_ne_zero (i : Bool) (v : Bool × Bool) (w : Unit) :
    hJoint joint (liftA wV) (liftA wW) i v w ≠ 0 := by
  rw [hJoint_lift joint corr corr joint_blockIndep]
  obtain ⟨v1, v2⟩ := v
  cases i <;> cases v1 <;> cases v2 <;>
    simp [hJoint, FiniteDesign.Pr, FiniteDesign.E, FiniteDesign.ind, corr, wV, wW, err,
      Fintype.sum_prod_type] <;> norm_num

/-- [The outcome means agree across units](goal) (homogeneity), because the outcome errors are
identically distributed. -/
lemma wF_homogeneous (i j : Bool) (v : Bool × Bool) (w : Unit) :
    muY corr wF i v w = muY corr wF j v w := by
  have h : ∀ i, muY corr wF i v w = bit v.1 + bit v.2 / 2 + 1 / 2 := by
    intro i
    cases i <;> simp [muY, wF, FiniteDesign.E, corr, err, bit, Fintype.sum_prod_type] <;> ring
  rw [h i, h j]

/-- **The identification hypotheses hold together, with latent dependence.** In [the two-unit
example](hyp:joint), [(A1) holds as a product of blocks, the errors inside the treatment block
are dependent, positivity holds for treat-everyone, the pooled positivity of
`gFormula_pooled` and `eif_doubleRobust_h` holds, and the outcome means are homogeneous](goal). -/
theorem witness_identification :
    BlockIndep joint corr corr ∧ ¬ PairIndep corr (fun a => a.1) (fun a => a.2) ∧
      (∀ i v w, hJoint joint (liftA wVs) (liftA wW) i v w ≠ 0 →
        hJoint joint (liftA wV) (liftA wW) i v w ≠ 0) ∧
      (∀ i v w, hJoint joint (liftA wVs) (liftA wW) i v w ≠ 0 →
        hBar joint (liftA wV) (liftA wW) v w ≠ 0) ∧
      (∀ i j v w, muY corr wF i v w = muY corr wF j v w) :=
  ⟨joint_blockIndep, corr_not_indep, fun i v w _ => hJoint_wV_ne_zero i v w,
    fun i v w _ => hBar_ne_zero joint _ _ i v w (hJoint_wV_ne_zero i v w), wF_homogeneous⟩

/-- `gFormula_pooled` on the example: [`E[Ȳ*] = ψ_pool`](goal). -/
theorem witness_identification_pooled :
    joint.E (fun ω => (1 / (Fintype.card Bool : ℝ)) * ∑ i, Ycf wF wVs wW i ω)
      = psiPool joint (Yobs wF wV wW) (liftA wV) (liftA wVs) (liftA wW) :=
  gFormula_pooled joint corr corr joint_blockIndep wF wV wVs wW wF_homogeneous
    witness_identification.2.2.2.1

/-! ### The TMLE fluctuation -/

/-- **The TMLE fluctuation has a unique root** for [two units with weights `1`, outcomes `0` and
`1` and offsets `0`](goal): the hypotheses of `tmle_exists_unique` hold. -/
theorem witness_tmle : ∃! ε, tmleScore ![1, 1] ![0, 1] ![0, 0] ε = 0 :=
  tmle_exists_unique _ _ _ (fun i => by fin_cases i <;> norm_num)
    (by simp [Fin.sum_univ_two]) (by simp [Fin.sum_univ_two])

/-! ### Lemma 1, corrected -/

/-- The [summands](goal) `Uᵢ = ξᵢ`, i.i.d. signs. -/
noncomputable def sU (n : ℕ) (i : Fin (n + 1)) (w : Fin (n + 1) → Bool) : ℝ := sgn (w i)

lemma sU_dep (n : ℕ) (i : Fin (n + 1)) (w w' : Fin (n + 1) → Bool)
    (h : ∀ k ∈ (emptyGraph (Fin (n + 1))).ball 0 i, w k = w' k) : sU n i w = sU n i w' := by
  unfold sU; rw [h i (Finset.mem_singleton_self i)]

/-- The [dependency graph of the signs](goal): each neighbourhood is the unit itself. -/
noncomputable def sDep (n : ℕ) : DepGraph (sU n) (signs (n + 1)).toMeasure :=
  ballDepGraph (emptyGraph (Fin (n + 1))) (fun _ => coin) 0 (sU n) (sU_dep n)

lemma card_nbhd_sDep (n : ℕ) (i : Fin (n + 1)) : ((sDep n).nbhd i).card ≤ 1 := by
  have h : (sDep n).nbhd i = (emptyGraph (Fin (n + 1))).ball 0 i := by
    ext j; rw [DepGraph.mem_nbhd_iff]; rfl
  rw [h, Graph.ball_zero, Finset.card_singleton]

lemma E_sU (n : ℕ) (i : Fin (n + 1)) : (signs (n + 1)).E (sU n i) = 0 := by
  have := FiniteDesign.E_prod_apply (fun _ : Fin (n + 1) => coin) i sgn
  rw [show signs (n + 1) = prodDesign fun _ => coin from rfl]
  unfold sU
  rw [this]
  simp [FiniteDesign.E, coin, sgn]

lemma cov_sU (n : ℕ) (i j : Fin (n + 1)) :
    (signs (n + 1)).Cov (sU n i) (sU n j) = if i = j then 1 else 0 := by
  split_ifs with h
  · subst h
    rw [FiniteDesign.Cov_self, FiniteDesign.Var_eq, E_sU,
      (signs (n + 1)).E_congr (Y := fun _ => (1 : ℝ)) fun w => by
        unfold sU; cases w i <;> norm_num [sgn]]
    simp
  · exact FiniteDesign.Cov_prod_disjoint_zero (fun _ => coin) {i} {j}
      (Finset.disjoint_singleton.mpr h) _ _
      (fun w w' hw => by unfold sU; rw [hw i (Finset.mem_singleton_self i)])
      (fun w w' hw => by unfold sU; rw [hw j (Finset.mem_singleton_self j)])

lemma integral_depSum_sU_sq (n : ℕ) :
    ∫ w, (depSum (sU n) w) ^ 2 ∂(signs (n + 1)).toMeasure = (n : ℝ) + 1 := by
  rw [← FiniteDesign.E_eq_integral]
  have hE : (signs (n + 1)).E (fun w => ∑ i, sU n i w) = 0 := by
    rw [FiniteDesign.E_sum]; simp [E_sU]
  have hV := FiniteDesign.Var_eq (signs (n + 1)) (fun w => ∑ i, sU n i w)
  rw [hE] at hV
  have hlin : (signs (n + 1)).Var (fun w => ∑ i, sU n i w)
      = (signs (n + 1)).Var (fun w => ∑ i ∈ Finset.univ, (1 : ℝ) * sU n i w) := by simp
  rw [hlin, FiniteDesign.Var_linear_comb] at hV
  simp only [one_mul, cov_sU, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hV
  change (signs (n + 1)).E (fun w => (∑ i, sU n i w) ^ 2) = _
  push_cast at hV
  linarith

/-- **`tendsto_cdf_depSum_of_var_floor` is not vacuous.** For [i.i.d. signs on `n + 1`
units](hyp:sU), with the dependency graph `D_i = {i}` (`m = 1`), the bound `M = 1`, the variance
floor `c = 1` and `m⁴/n = 1/(n + 1) → 0`, [every hypothesis holds, so the standardized sums are
asymptotically `N(0, 1)`](goal). -/
theorem tendsto_cdf_depSum_signs (s : ℝ) :
    Tendsto (fun n => ((signs (n + 1)).toMeasure.map (fun w => depSum (sU n) w
        / Real.sqrt (∫ w, (depSum (sU n) w) ^ 2 ∂(signs (n + 1)).toMeasure))).real (Set.Iic s))
      atTop (𝓝 ((gaussianReal 0 1).real (Set.Iic s))) := by
  refine tendsto_cdf_depSum_of_var_floor (fun n => (signs (n + 1)).toMeasure) sU sDep (fun _ => 1)
    card_nbhd_sDep zero_le_one (fun n i w => by unfold sU; cases w i <;> norm_num [sgn])
    (fun n i => by rw [← FiniteDesign.E_eq_integral, E_sU]) one_pos
    (fun n => by simp) (fun n => by rw [integral_depSum_sU_sq]; simp) ?_ s
  simp only [Nat.cast_one, one_pow, Fintype.card_fin]
  push_cast
  exact tendsto_const_nhds.div_atTop
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-! ### Lemma 1, corrected, with a nontrivial dependency graph -/

section CycleWitness

open Fin.CommRing

lemma E_sgn_signs (m : ℕ) (i : Fin m) : (signs m).E (fun w => sgn (w i)) = 0 := by
  have := FiniteDesign.E_prod_apply (fun _ : Fin m => coin) i sgn
  rw [show signs m = prodDesign fun _ => coin from rfl, this]
  simp [FiniteDesign.E, coin, sgn]

lemma cov_sgn_signs (m : ℕ) (i j : Fin m) :
    (signs m).Cov (fun w => sgn (w i)) (fun w => sgn (w j)) = if i = j then 1 else 0 := by
  split_ifs with h
  · subst h
    rw [FiniteDesign.Cov_self, FiniteDesign.Var_eq, E_sgn_signs,
      (signs m).E_congr (Y := fun _ => (1 : ℝ)) fun w => by cases w i <;> norm_num [sgn]]
    simp
  · exact FiniteDesign.Cov_prod_disjoint_zero (fun _ => coin) {i} {j}
      (Finset.disjoint_singleton.mpr h) _ _
      (fun w w' hw => by rw [hw i (Finset.mem_singleton_self i)])
      (fun w w' hw => by rw [hw j (Finset.mem_singleton_self j)])

/-- [The sum of `m` independent signs has second moment `m`](goal). -/
lemma E_sum_sgn_sq (m : ℕ) : (signs m).E (fun w => (∑ i, sgn (w i)) ^ 2) = m := by
  have hE : (signs m).E (fun w => ∑ i, sgn (w i)) = 0 := by
    rw [FiniteDesign.E_sum]; simp [E_sgn_signs]
  have hV := FiniteDesign.Var_eq (signs m) (fun w => ∑ i, sgn (w i))
  rw [hE] at hV
  have hlin : (signs m).Var (fun w => ∑ i, sgn (w i))
      = (signs m).Var (fun w => ∑ i ∈ Finset.univ, (1 : ℝ) * sgn (w i)) := by simp
  rw [hlin, FiniteDesign.Var_linear_comb] at hV
  simp only [one_mul, cov_sgn_signs, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hV
  linarith

/-- The [summands](goal) `U_k = ξ_k + ξ_{k+1}` on the cycle with `n + 3` units: each reads the
signs of `k` and its neighbour, so the dependency neighbourhoods are `B₂(k)`, and the sum
`2 ∑ ξ_k` has variance `4(n + 3)`. -/
noncomputable def cU (n : ℕ) (k : Fin (n + 3)) (w : Fin (n + 3) → Bool) : ℝ :=
  sgn (w k) + sgn (w (k + 1))

lemma cU_dep (n : ℕ) (k : Fin (n + 3)) (w w' : Fin (n + 3) → Bool)
    (h : ∀ j ∈ (cycle n).ball 1 k, w j = w' j) : cU n k w = cU n k w' := by
  have h0 : w k = w' k := h k ((cycle n).mem_ball_self 1 k)
  have h1 : w (k + 1) = w' (k + 1) := h (k + 1) (by
    rw [Graph.ball_one]; simp [Graph.cnbhd, cycle])
  unfold cU; rw [h0, h1]

/-- The [dependency graph of `U_k`](goal): `D_k = B₂(k)`. -/
noncomputable def cDep (n : ℕ) : DepGraph (cU n) (signs (n + 3)).toMeasure :=
  ballDepGraph (cycle n) (fun _ => coin) 1 (cU n) (cU_dep n)

lemma card_nbhd_cDep (n : ℕ) (i : Fin (n + 3)) : ((cDep n).nbhd i).card ≤ 9 := by
  have h : (cDep n).nbhd i = (cycle n).ball 2 i := by
    ext j; rw [DepGraph.mem_nbhd_iff]; rfl
  rw [h]
  exact (card_ball_le (cycle n) (fun u => (cycle_deg n u).le) 2 i).trans (by norm_num)

lemma sum_cU (n : ℕ) (w : Fin (n + 3) → Bool) : ∑ k, cU n k w = 2 * ∑ k, sgn (w k) := by
  unfold cU
  rw [Finset.sum_add_distrib]
  have hshift : ∑ k : Fin (n + 3), sgn (w (k + 1)) = ∑ k, sgn (w k) :=
    Fintype.sum_equiv (Equiv.addRight 1) _ _ fun _ => rfl
  rw [hshift]; ring

lemma integral_depSum_cU_sq (n : ℕ) :
    ∫ w, (depSum (cU n) w) ^ 2 ∂(signs (n + 3)).toMeasure = 4 * ((n : ℝ) + 3) := by
  rw [← FiniteDesign.E_eq_integral,
    (signs (n + 3)).E_congr (Y := fun w => 4 * (∑ k, sgn (w k)) ^ 2) fun w => by
      show (∑ k, cU n k w) ^ 2 = _
      rw [sum_cU]; ring,
    FiniteDesign.E_const_mul, E_sum_sgn_sq]
  push_cast; ring

/-- **`tendsto_cdf_depSum_of_var_floor` with overlapping neighbourhoods.** For [`U_k = ξ_k +
ξ_{k+1}` on the cycle with `n + 3` units](hyp:cU), with the dependency graph `D_k = B₂(k)` (`m =
9`), the bound `M = 2`, the variance floor `c = 4` (the variance is exactly `4(n + 3)`) and
`m⁴/n = 9⁴/(n + 3) → 0`, [every hypothesis holds, so the standardized sums are asymptotically
`N(0, 1)`](goal). -/
theorem tendsto_cdf_depSum_cycle (s : ℝ) :
    Tendsto (fun n => ((signs (n + 3)).toMeasure.map (fun w => depSum (cU n) w
        / Real.sqrt (∫ w, (depSum (cU n) w) ^ 2 ∂(signs (n + 3)).toMeasure))).real (Set.Iic s))
      atTop (𝓝 ((gaussianReal 0 1).real (Set.Iic s))) := by
  refine tendsto_cdf_depSum_of_var_floor (fun n => (signs (n + 3)).toMeasure) cU cDep (fun _ => 9)
    card_nbhd_cDep (by norm_num : (0 : ℝ) ≤ 2)
    (fun n i w => by unfold cU; cases w i <;> cases w (i + 1) <;> norm_num [sgn, abs_le])
    (fun n i => by
      rw [← FiniteDesign.E_eq_integral]
      unfold cU
      rw [FiniteDesign.E_add, E_sgn_signs, E_sgn_signs, add_zero])
    (by norm_num : (0 : ℝ) < 4)
    (fun n => by simp) (fun n => by rw [integral_depSum_cU_sq]; simp) ?_ s
  simp only [Fintype.card_fin]
  push_cast
  exact tendsto_const_nhds.div_atTop
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

end CycleWitness

end Witness
end Ogburn
end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.Ogburn.Witness

@[deprecated (since := "2026-12-13")] alias witness_lemma1 := tendsto_cdf_depSum_signs
@[deprecated (since := "2026-12-13")] alias witness_lemma1_cycle := tendsto_cdf_depSum_cycle

end ExperimentLib.Ogburn.Witness
