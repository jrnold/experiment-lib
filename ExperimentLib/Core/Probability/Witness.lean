/-
Vacuity sweep: the hypotheses of the dependency-graph CLTs in `Deps/GrowingDegreeCLT.lean` have a
model. See `docs/notes/vacuity-sweep.md`.

The model has `N` fair coins `zᵢ` (`design (C := Fin N) (1/2)`, each unit its own cluster) and
Rademacher summands `Xᵢ = ±1/√N`. The dependency graph is the identity relation: functions of
disjoint sets of coins are independent under the product design. Every neighborhood is `{i}`,
`|Xᵢ| = 1/√N`, `E Xᵢ = 0`, and `E(∑ Xᵢ)² = 1` for `N ≥ 1`.

* `growing_witness`: `stein_cdf_clt_of_depGraph_growing` on stages `N = n + 1`, with `mₙ = 1` and
  `Bₙ = 1/√(n+1)`. Its unit-variance hypothesis is for every `n`, so the stages start at one unit.
* `leung_rates_witness`, `leung_witness`: `leung_rates_tendsto_zero` and
  `stein_cdf_clt_of_depGraph_leung` on stages `N = n` (as `card (ι n) = n` requires), with
  `mₙ = min n 1`, `Mₙ = n`, `Bₙ = 1/√n` and `c = c' = 1`. Unit variance holds for `n ≥ 1`.
-/
module

public import ExperimentLib.Core.Probability.GrowingDegreeCLT
public import ExperimentLib.Core.Exposure.ClusterIndicators
public import Causalean.Stat.FiniteDesign.MeasureBridge

@[expose] public section

open scoped BigOperators
open Finset Filter Topology MeasureTheory ProbabilityTheory
open Causalean.Experimentation.DesignBased
open Causalean.Mathlib.Probability.SteinMethod

namespace ExperimentLib.Witness.Deps

/-- The [fair-coin design](goal) on [`N` units](hyp:N). -/
noncomputable abbrev fair (N : ℕ) : FiniteDesign (Fin N → Bool) :=
  design (C := Fin N) (1 / 2) (by norm_num) (by norm_num)

/-- The [Rademacher summand](goal) `Xᵢ = ±1/√N` of [unit `i`](hyp:i) at [the assignment
`z`](hyp:z). -/
noncomputable def radX (N : ℕ) (i : Fin N) (z : Fin N → Bool) : ℝ :=
  (if z i then 1 else -1) / Real.sqrt N

lemma E_coord (N : ℕ) (i : Fin N) (v : Bool → ℝ) :
    (fair N).E (fun z => v (z i)) = 1 / 2 * v true + (1 - 1 / 2) * v false := by
  have h := E_prod_coords (C := Fin N) (1 / 2) (by norm_num) (by norm_num)
    (fun c b => if c = i then v b else 1)
  have e : (fun z : Fin N → Bool => ∏ c, (fun c b => if c = i then v b else 1) c (z c))
      = fun z => v (z i) := by
    funext z; simp
  rw [e] at h
  rw [h, Finset.prod_congr rfl
    (g := fun x => if x = i then 1 / 2 * v true + (1 - 1 / 2) * v false else 1)
    (fun x _ => by split_ifs <;> ring)]
  simp

lemma E_radX (N : ℕ) (i : Fin N) : (fair N).E (radX N i) = 0 := by
  have := E_coord N i (fun b => (if b then 1 else -1) / Real.sqrt N)
  simp only at this
  rw [show radX N i = fun z => (if z i then (1 : ℝ) else -1) / Real.sqrt N from rfl, this]
  simp; ring

lemma radX_sq (N : ℕ) (i : Fin N) (z : Fin N → Bool) : radX N i z ^ 2 = (1 : ℝ) / N := by
  unfold radX
  rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  split_ifs <;> norm_num

lemma abs_radX (N : ℕ) (i : Fin N) (z : Fin N → Bool) : |radX N i z| = 1 / Real.sqrt N := by
  unfold radX
  rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  split_ifs <;> norm_num

lemma radX_dep (N : ℕ) (i : Fin N) (z z' : Fin N → Bool)
    (h : ∀ c ∈ ({i} : Finset (Fin N)), z c = z' c) : radX N i z = radX N i z' := by
  unfold radX; rw [h i (Finset.mem_singleton_self i)]

lemma cov_radX (N : ℕ) (i j : Fin N) :
    (fair N).Cov (radX N i) (radX N j) = if i = j then (1 : ℝ) / N else 0 := by
  split_ifs with h
  · subst h
    rw [FiniteDesign.Cov_self, FiniteDesign.Var_eq, E_radX,
      (fair N).E_congr (Y := fun _ => (1 : ℝ) / N) (radX_sq N i), FiniteDesign.E_const]
    ring
  · have hd : Disjoint ({i} : Finset (Fin N)) {j} := Finset.disjoint_singleton.mpr h
    unfold fair design clusterDesign bernoulliDesign
    exact FiniteDesign.Cov_prod_disjoint_zero _ _ _ hd _ _ (radX_dep N i) (radX_dep N j)

/-- The [second moment of the Rademacher sum is one](goal) for [`N ≥ 1`](hyp:hN). -/
lemma E_sum_sq (N : ℕ) (hN : 1 ≤ N) :
    (fair N).E (fun z => (∑ i, radX N i z) ^ 2) = 1 := by
  have hE : (fair N).E (fun z => ∑ i, radX N i z) = 0 := by
    rw [FiniteDesign.E_sum]; simp [E_radX]
  have hV := FiniteDesign.Var_eq (fair N) (fun z => ∑ i, radX N i z)
  rw [hE] at hV
  have hlin : (fair N).Var (fun z => ∑ i, radX N i z)
      = (fair N).Var (fun z => ∑ i ∈ Finset.univ, (1 : ℝ) * radX N i z) := by simp
  rw [hlin, FiniteDesign.Var_linear_comb] at hV
  simp only [one_mul, cov_radX, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hV
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  rw [mul_one_div_cancel hN'] at hV
  linarith

open Classical in
/-- The [identity dependency graph](goal) of the Rademacher summands: distinct units are not
adjacent, and functions of disjoint sets of coins are independent. -/
noncomputable def radDepGraph (N : ℕ) : DepGraph (radX N) (fair N).toMeasure where
  G i j := i = j
  decG := inferInstance
  refl _ := rfl
  symm _ _ h := h.symm
  meas _ := measurable_of_countable _
  indep A B hAB := by
    have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun a ha hb => hAB a ha a hb rfl
    unfold fair design clusterDesign bernoulliDesign
    exact indepFun_prodDesign_of_depends_on_disjoint_blocks _ hdisj _ _
      (fun w w' h => funext fun k => radX_dep N k w w' fun c hc => by
        rw [Finset.mem_singleton.mp hc]; exact h k k.2)
      (fun w w' h => funext fun k => radX_dep N k w w' fun c hc => by
        rw [Finset.mem_singleton.mp hc]; exact h k k.2)

lemma nbhd_radDepGraph (N : ℕ) (i : Fin N) : (radDepGraph N).nbhd i = {i} := by
  ext j
  rw [DepGraph.mem_nbhd_iff, Finset.mem_singleton]
  exact eq_comm

lemma integral_radX (N : ℕ) (i : Fin N) : ∫ ω, radX N i ω ∂(fair N).toMeasure = 0 := by
  rw [← FiniteDesign.E_eq_integral, E_radX]

lemma integral_depSum_sq (N : ℕ) (hN : 1 ≤ N) :
    ∫ ω, (depSum (radX N) ω) ^ 2 ∂(fair N).toMeasure = 1 := by
  rw [← FiniteDesign.E_eq_integral]
  exact E_sum_sq N hN

/-- `1/√(n+1) → 0` along the naturals. -/
lemma tendsto_inv_sqrt_succ :
    Tendsto (fun n : ℕ => 1 / Real.sqrt ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))

/-- **`stein_cdf_clt_of_depGraph_growing` is not vacuous.** Its hypotheses hold for the
Rademacher model on `n + 1` units, so its conclusion is the classical CLT for
`∑ᵢ ±1/√(n+1)`. -/
theorem growing_witness (s : ℝ) :
    Tendsto (fun n => ((fair (n + 1)).toMeasure.map (depSum (radX (n + 1)))).real (Set.Iic s))
      atTop (𝓝 ((gaussianReal 0 1).real (Set.Iic s))) := by
  have hpos : ∀ n : ℕ, 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) := fun n =>
    Real.sqrt_pos.mpr (by positivity)
  refine Deps.stein_cdf_clt_of_depGraph_growing (fun n => (fair (n + 1)).toMeasure)
    (fun n => radX (n + 1)) (fun n => radDepGraph (n + 1)) (fun _ => 1)
    (fun n i => by rw [nbhd_radDepGraph, Finset.card_singleton])
    (fun n => 1 / Real.sqrt ((n + 1 : ℕ) : ℝ)) (fun n => by positivity)
    (fun n i ω => (abs_radX _ i ω).le) ?_ ?_ (fun n i => integral_radX _ i)
    (fun n => integral_depSum_sq _ (by omega)) s
  · -- `1 · (n+1) · (n+1)⁻² = 1/(n+1) → 0`
    have e : ∀ n : ℕ, ((1 : ℕ) : ℝ) ^ 3 * (Fintype.card (Fin (n + 1)) : ℝ)
        * (1 / Real.sqrt ((n + 1 : ℕ) : ℝ)) ^ 4 = 1 / ((n + 1 : ℕ) : ℝ) := fun n => by
      have h2 : Real.sqrt ((n + 1 : ℕ) : ℝ) ^ 2 = ((n + 1 : ℕ) : ℝ) :=
        Real.sq_sqrt (Nat.cast_nonneg _)
      have h1 := (hpos n).ne'
      rw [Fintype.card_fin]
      generalize Real.sqrt ((n + 1 : ℕ) : ℝ) = t at h1 h2 ⊢
      rw [← h2]; push_cast; field_simp
    simp only [e]
    exact tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  · -- `1 · (n+1) · (n+1)^{-3/2} = 1/√(n+1) → 0`
    have e : ∀ n : ℕ, ((1 : ℕ) : ℝ) ^ 2 * (Fintype.card (Fin (n + 1)) : ℝ)
        * (1 / Real.sqrt ((n + 1 : ℕ) : ℝ)) ^ 3 = 1 / Real.sqrt ((n + 1 : ℕ) : ℝ) := fun n => by
      have h2 : Real.sqrt ((n + 1 : ℕ) : ℝ) ^ 2 = ((n + 1 : ℕ) : ℝ) :=
        Real.sq_sqrt (Nat.cast_nonneg _)
      have h1 := (hpos n).ne'
      rw [Fintype.card_fin]
      generalize Real.sqrt ((n + 1 : ℕ) : ℝ) = t at h1 h2 ⊢
      rw [← h2]; push_cast; field_simp
    simp only [e]
    exact tendsto_inv_sqrt_succ

/-- **`leung_rates_tendsto_zero` is not vacuous.** Its hypotheses hold with `mₙ = min n 1`,
`Bₙ = 1/√n`, `Mₙ = n` and `c = c' = 1`. -/
theorem leung_rates_witness :
    Tendsto (fun n : ℕ => (((min n 1 : ℕ) : ℝ)) ^ 3 * (n : ℝ) * (1 / Real.sqrt n) ^ 4)
        atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => (((min n 1 : ℕ) : ℝ)) ^ 2 * (n : ℝ) * (1 / Real.sqrt n) ^ 3)
        atTop (𝓝 0) :=
  Deps.leung_rates_tendsto_zero (fun n => ((min n 1 : ℕ) : ℝ)) (fun n => 1 / Real.sqrt n)
    (fun n => (n : ℝ)) (c := 1) (c' := 1) zero_le_one (fun n => Nat.cast_nonneg _)
    (fun n => by positivity) (fun n => hm_w n) (fun n => hB_w n) tendsto_natCast_atTop_atTop
where
  hm_w (n : ℕ) : ((min n 1 : ℕ) : ℝ) ≤ 1 * n / n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp
    · rw [Nat.min_eq_right h, one_mul, div_self (by exact_mod_cast h.ne')]; simp
  hB_w (n : ℕ) : 1 / Real.sqrt n ≤ 1 * Real.sqrt n / n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp
    · have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast h)
      have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
      rw [one_mul, div_le_div_iff₀ hs (by exact_mod_cast h)]
      linarith

/-- **`stein_cdf_clt_of_depGraph_leung` is not vacuous.** Its hypotheses hold for the Rademacher
model on `n` units (unit variance for `n ≥ 1`), with `mₙ = min n 1`, `Bₙ = 1/√n`, `Mₙ = n` and
`c = c' = 1`. -/
theorem leung_witness (s : ℝ) :
    Tendsto (fun n => ((fair n).toMeasure.map (depSum (radX n))).real (Set.Iic s))
      atTop (𝓝 ((gaussianReal 0 1).real (Set.Iic s))) :=
  Deps.stein_cdf_clt_of_depGraph_leung (fun n => (fair n).toMeasure) (fun n => Fintype.card_fin n)
    (fun n => radX n) (fun n => radDepGraph n) (fun n => min n 1)
    (fun n i => by
      rw [nbhd_radDepGraph, Finset.card_singleton]
      exact Nat.le_min.mpr ⟨Nat.one_le_iff_ne_zero.mpr fun h => by subst h; exact i.elim0,
        le_rfl⟩)
    (fun n => 1 / Real.sqrt n) (fun n => (n : ℝ)) (c := 1) (c' := 1) zero_le_one
    (fun n => by positivity) (fun n i ω => (abs_radX n i ω).le)
    (fun n => leung_rates_witness.hm_w n) (fun n => leung_rates_witness.hB_w n)
    tendsto_natCast_atTop_atTop (fun n i => integral_radX n i)
    (by filter_upwards [eventually_ge_atTop 1] with n hn using integral_depSum_sq n hn) s

end ExperimentLib.Witness.Deps

/-! ### Coordinate probabilities of the fair-coin design -/

namespace ExperimentLib.Witness.Deps

/-- Under [the fair-coin design](hyp:n), [each coordinate takes each value with probability
`1/2`](goal). Moved from `Papers/AronowSamii/Witness.lean` (JRN-696). -/
lemma pr_coord (n : ℕ) (i : Fin n) (d : Bool) : (fair n).Pr (fun z => z i = d) = 1 / 2 := by
  have h := E_coord n i (fun b => if b = d then (1 : ℝ) else 0)
  unfold FiniteDesign.Pr FiniteDesign.ind
  rw [h]
  cases d <;> norm_num

/-- [Distinct coins are independent](goal) under [the fair-coin design](hyp:n), for [distinct
units](hyp:hij). Moved from `Papers/AronowSamii/Witness.lean` (JRN-696). -/
lemma pr_pair (n : ℕ) {i j : Fin n} (hij : i ≠ j) (a b : Bool) :
    (fair n).Pr (fun z => z i = a ∧ z j = b)
      = (fair n).Pr (fun z => z i = a) * (fair n).Pr (fun z => z j = b) := by
  have hcov : (fair n).Cov (FiniteDesign.ind fun z : Fin n → Bool => z i = a)
      (FiniteDesign.ind fun z : Fin n → Bool => z j = b) = 0 := by
    have hd : Disjoint ({i} : Finset (Fin n)) {j} := Finset.disjoint_singleton.mpr hij
    unfold fair design clusterDesign bernoulliDesign
    exact FiniteDesign.Cov_prod_disjoint_zero _ _ _ hd _ _
      (fun w w' hw => by simp only [FiniteDesign.ind, hw i (Finset.mem_singleton_self i)])
      (fun w w' hw => by simp only [FiniteDesign.ind, hw j (Finset.mem_singleton_self j)])
  rw [FiniteDesign.Cov_eq] at hcov
  unfold FiniteDesign.Pr
  have e : FiniteDesign.ind (fun z : Fin n → Bool => z i = a ∧ z j = b)
      = fun z => FiniteDesign.ind (fun z : Fin n → Bool => z i = a) z
        * FiniteDesign.ind (fun z : Fin n → Bool => z j = b) z := by
    funext z
    unfold FiniteDesign.ind
    by_cases h1 : z i = a <;> by_cases h2 : z j = b <;> simp [h1, h2]
  rw [e]
  linarith

end ExperimentLib.Witness.Deps
