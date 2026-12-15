/-
M11: exact variance of the first-order pseudoinverse (SNIPE) estimator analyzed on any graph
when outcomes do not depend on treatment, and its expectation under cluster random effects.

This extends M4 (`E_var_tauHat_randomEffects`) from Horvitz–Thompson to the cluster-linear
family of M8/M9. It is `clustersel.estimators.cluster_linear_variance_re`:
`σ²/(n p(1−p)) · [(1−ρ) M₁ + ρ M₂] + m² ∑_c |R_c|² / (n² p(1−p))`, where `R_c` is the set of
units whose analysis sees cluster `c`, `M₁ = (1/n) ∑_c |R_c|` and
`M₂ = (1/n) ∑_{c,g} n_cg²` with `n_cg = |{i ∈ R_c : c(i) = g}|`.

Two hypotheses matter, and both are needed:
- outcomes do not depend on treatment (the sharp null, or residualized validation outcomes);
- cluster effects are uncorrelated *across* clusters. M4 did not need this, because each
  Horvitz–Thompson cluster term involves only its own cluster's effect; a SNIPE term for
  cluster `c` mixes the effects of every cluster whose units see `c`.
-/
module

public import ExperimentLib.Results.Variance
public import ExperimentLib.Results.Uncovered
@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib

variable {U C : Type*} [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C]

/-- For [a graph](hyp:G), [a clustering](hyp:clus) and [a cluster](hyp:c), the [units whose
analysis sees the cluster](goal): `R_c = {i : c touches N_i ∪ {i}}`. -/
def seenBy (G : Graph U) (clus : U → C) (c : C) : Finset U :=
  univ.filter (fun i => c ∈ touching G clus i)

/-- For [a graph](hyp:G), [a clustering](hyp:clus) and [clusters](hyp:c,g), the [number of
units of cluster `g` whose analysis sees cluster `c`](goal), `n_cg`. -/
def seenFrom (G : Graph U) (clus : U → C) (c g : C) : ℕ :=
  ((seenBy G clus c).filter (fun i => clus i = g)).card

/-- The [first SNIPE design effect](goal) `M₁ = (1/n) ∑_c |R_c|`, the mean number of
clusters a unit's analysis sees, for [a graph](hyp:G) and [a clustering](hyp:clus). -/
noncomputable def snipeM1 (G : Graph U) (clus : U → C) : ℝ :=
  (1 / (Fintype.card U : ℝ)) * ∑ c, ((seenBy G clus c).card : ℝ)

/-- The [second SNIPE design effect](goal) `M₂ = (1/n) ∑_{c,g} n_cg²`, for [a graph](hyp:G)
and [a clustering](hyp:clus). -/
noncomputable def snipeM2 (G : Graph U) (clus : U → C) : ℝ :=
  (1 / (Fintype.card U : ℝ)) * ∑ c, ∑ g, ((seenFrom G clus c g : ℕ) : ℝ) ^ 2

section Proofs

variable (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (G : Graph U) (clus : U → C)

omit [Fintype C] in
lemma mem_seenBy (c : C) (i : U) : i ∈ seenBy G clus c ↔ c ∈ touching G clus i := by
  simp [seenBy]

include hp0 hp1 in
/-- When outcomes don't depend on treatment, the SNIPE estimate is a sum of per-cluster coin
functions: cluster `c` contributes `±` the total outcome of the units that see it. -/
lemma snipeHat_noEffect_eq (y : U → ℝ) (z : C → Bool) :
    snipeHat p G clus (noInterference y y) z
      = ∑ c, (1 / (Fintype.card U : ℝ)) *
          (if z c then (∑ i ∈ seenBy G clus c, y i) / p
            else -((∑ i ∈ seenBy G clus c, y i) / (1 - p))) := by
  have hp : p ≠ 0 := hp0.ne'
  have h1p : 1 - p ≠ 0 := by linarith
  unfold snipeHat
  rw [← Finset.mul_sum]
  congr 1
  have hswap : ∑ i, noInterference y y i (lift clus z) * snipeWeight p G clus i z
      = ∑ c, (treatInd c z - p) / (p * (1 - p)) * ∑ i ∈ seenBy G clus c, y i := by
    simp only [noInterference, ite_self, snipeWeight, Finset.mul_sum]
    rw [Finset.sum_comm' (t' := univ) (s' := fun c => seenBy G clus c)]
    · refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => ?_
      ring
    · intro i c
      simp [mem_seenBy]
  rw [hswap]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hz : z c
  · simp only [treatInd, hz, if_true]
    field_simp
  · simp only [treatInd, hz, if_false, Bool.false_eq_true]
    field_simp
    ring

/-- **Exact SNIPE variance when outcomes don't depend on treatment.** For [a common treatment
probability strictly between zero and one](hyp:hp0,hp1), the SNIPE estimator analyzed on [any
graph](hyp:G) has design variance `(1/n)² ∑_c (∑_{i ∈ R_c} yᵢ)² / (p(1−p))`, which is
`clustersel.estimators.cluster_linear_variance`. With the empty graph it is M4's
`var_tauHat_noInterference` with `y1 = y0`. -/
theorem var_snipeHat_noEffect (y : U → ℝ) :
    (design (C := C) p hp0.le hp1.le).Var (snipeHat p G clus (noInterference y y))
      = (1 / (Fintype.card U : ℝ)) ^ 2 *
          ∑ c, (∑ i ∈ seenBy G clus c, y i) ^ 2 / (p * (1 - p)) := by
  have hp : p ≠ 0 := hp0.ne'
  have h1p : 1 - p ≠ 0 := by linarith
  rw [FiniteDesign.Var_congr _ (snipeHat_noEffect_eq p hp0 hp1 G clus y)]
  simp only [design, clusterDesign, bernoulliDesign]
  rw [FiniteDesign.Var_prod_linear_comb (fun _ => coinDesign p hp0.le hp1.le)
    (fun _ => 1 / (Fintype.card U : ℝ))
    (fun c w => if w then (∑ i ∈ seenBy G clus c, y i) / p
      else -((∑ i ∈ seenBy G clus c, y i) / (1 - p)))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [coin_Var_two_point]
  field_simp
  ring

section RandomEffects

variable {Ω : Type*} [Fintype Ω]

omit [Fintype C] [Fintype U] in
/-- Second moments of the random-effects outcome for a pair of units, when cluster effects
are also uncorrelated across clusters. -/
lemma E_reOutcome_mul (N : FiniteDesign Ω) (u : C → Ω → ℝ) (e : U → Ω → ℝ)
    (σu2 σe2 m : ℝ) (hre : RandomEffects N u e σu2 σe2)
    (hu : ∀ c g, c ≠ g → N.E (fun ω => u c ω * u g ω) = 0) (i j : U) :
    N.E (fun ω => reOutcome clus m u e ω i * reOutcome clus m u e ω j)
      = m ^ 2 + (if clus i = clus j then σu2 else 0) + (if i = j then σe2 else 0) := by
  have hpt : ∀ ω, reOutcome clus m u e ω i * reOutcome clus m u e ω j
      = m ^ 2 + m * u (clus j) ω + m * e j ω + m * u (clus i) ω
        + u (clus i) ω * u (clus j) ω + u (clus i) ω * e j ω
        + m * e i ω + u (clus j) ω * e i ω + e i ω * e j ω := by
    intro ω; simp only [reOutcome]; ring
  have huu : N.E (fun ω => u (clus i) ω * u (clus j) ω)
      = if clus i = clus j then σu2 else 0 := by
    split_ifs with h
    · rw [h]; exact hre.u_cov _
    · exact hu _ _ h
  rw [N.E_congr hpt]
  simp only [FiniteDesign.E_add, FiniteDesign.E_const_mul, FiniteDesign.E_const,
    hre.u_mean, hre.e_mean, hre.ue_cov, hre.e_cov, huu]
  ring

omit [DecidableEq U] [Fintype U] in
/-- The number of ordered same-cluster pairs in a set of units is `∑_g n_g²`. -/
lemma sum_sum_same_cluster (R : Finset U) :
    ∑ i ∈ R, ∑ j ∈ R, (if clus i = clus j then (1 : ℝ) else 0)
      = ∑ g, (((R.filter (fun i => clus i = g)).card : ℕ) : ℝ) ^ 2 := by
  rw [← Finset.sum_fiberwise R clus]
  refine Finset.sum_congr rfl fun g _ => ?_
  have hin : ∀ i ∈ R.filter (fun i => clus i = g),
      ∑ j ∈ R, (if clus i = clus j then (1 : ℝ) else 0)
        = ((R.filter (fun j => clus j = g)).card : ℝ) := by
    intro i hi
    rw [(Finset.mem_filter.mp hi).2, Finset.sum_boole]
    congr 2
    exact Finset.filter_congr fun j _ => eq_comm
  rw [Finset.sum_congr rfl hin, Finset.sum_const, nsmul_eq_mul]
  ring

omit [Fintype U] in
/-- Second moment of the total random-effects outcome over a set of units. -/
lemma E_sum_reOutcome_sq (N : FiniteDesign Ω) (u : C → Ω → ℝ) (e : U → Ω → ℝ)
    (σu2 σe2 m : ℝ) (hre : RandomEffects N u e σu2 σe2)
    (hu : ∀ c g, c ≠ g → N.E (fun ω => u c ω * u g ω) = 0) (R : Finset U) :
    N.E (fun ω => (∑ i ∈ R, reOutcome clus m u e ω i) ^ 2)
      = m ^ 2 * (R.card : ℝ) ^ 2
        + σu2 * ∑ g, (((R.filter (fun i => clus i = g)).card : ℕ) : ℝ) ^ 2
        + σe2 * (R.card : ℝ) := by
  simp only [sq, Finset.sum_mul_sum]
  rw [FiniteDesign.E_sum]
  rw [Finset.sum_congr rfl fun i _ => FiniteDesign.E_sum N R _]
  simp only [E_reOutcome_mul clus N u e σu2 σe2 m hre hu, Finset.sum_add_distrib,
    Finset.sum_const, nsmul_eq_mul]
  have h1 : ∑ i ∈ R, ∑ j ∈ R, (if clus i = clus j then σu2 else 0)
      = σu2 * ∑ g, (((R.filter (fun i => clus i = g)).card : ℕ) : ℝ) ^ 2 := by
    rw [← sum_sum_same_cluster clus R, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  have h2 : ∑ i ∈ R, ∑ j ∈ R, (if i = j then σe2 else 0) = σe2 * R.card := by
    simp only [Finset.sum_ite_eq]
    rw [Finset.sum_congr rfl fun i hi => if_pos hi]
    simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [h1, h2]
  simp only [sq]
  ring

/-- **Expected SNIPE variance under cluster random effects.** Suppose outcomes are
`Yᵢ = m + u_{c(i)} + eᵢ` with no treatment effect, [the random-effects moment
conditions](hyp:hre), and [cluster effects uncorrelated across clusters](hyp:hu). Then for
[a common treatment probability strictly between zero and one](hyp:hp0,hp1) the SNIPE
estimator analyzed on [any graph](hyp:G) has expected design variance
`(1/n)² ∑_c (m² |R_c|² + σu² ∑_g n_cg² + σe² |R_c|) / (p(1−p))`. -/
theorem E_var_snipeHat_randomEffects (N : FiniteDesign Ω) (u : C → Ω → ℝ) (e : U → Ω → ℝ)
    (σu2 σe2 m : ℝ) (hre : RandomEffects N u e σu2 σe2)
    (hu : ∀ c g, c ≠ g → N.E (fun ω => u c ω * u g ω) = 0) :
    N.E (fun ω => (design (C := C) p hp0.le hp1.le).Var
        (snipeHat p G clus (noInterference (reOutcome clus m u e ω) (reOutcome clus m u e ω))))
      = (1 / (Fintype.card U : ℝ)) ^ 2 * ∑ c,
          (m ^ 2 * ((seenBy G clus c).card : ℝ) ^ 2
            + σu2 * ∑ g, ((seenFrom G clus c g : ℕ) : ℝ) ^ 2
            + σe2 * ((seenBy G clus c).card : ℝ)) / (p * (1 - p)) := by
  rw [N.E_congr fun ω => var_snipeHat_noEffect p hp0 hp1 G clus _]
  rw [FiniteDesign.E_const_mul, FiniteDesign.E_sum]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [div_eq_mul_inv]
  rw [FiniteDesign.E_mul_const,
    E_sum_reOutcome_sq clus N u e σu2 σe2 m hre hu (seenBy G clus c)]
  rfl

/-- **`clustersel`'s formula.** With total variance [σ²](hyp:σ2) split by [the ICC
ρ](hyp:hσu,hσe) (`σu² = ρσ²`, `σe² = (1−ρ)σ²`) and [a nonempty population](hyp:hU), the
expected SNIPE variance is `σ²/(n p(1−p)) · [(1−ρ) M₁ + ρ M₂] + m² ∑_c |R_c|² / (n² p(1−p))`:
exactly `clustersel.estimators.cluster_linear_variance_re`. -/
theorem E_var_snipeHat_re (N : FiniteDesign Ω) (u : C → Ω → ℝ) (e : U → Ω → ℝ)
    (σ2 ρ σu2 σe2 m : ℝ) (hre : RandomEffects N u e σu2 σe2)
    (hu : ∀ c g, c ≠ g → N.E (fun ω => u c ω * u g ω) = 0)
    (hσu : σu2 = ρ * σ2) (hσe : σe2 = (1 - ρ) * σ2) (hU : 0 < Fintype.card U) :
    N.E (fun ω => (design (C := C) p hp0.le hp1.le).Var
        (snipeHat p G clus (noInterference (reOutcome clus m u e ω) (reOutcome clus m u e ω))))
      = σ2 / ((Fintype.card U : ℝ) * (p * (1 - p))) *
          ((1 - ρ) * snipeM1 G clus + ρ * snipeM2 G clus)
        + m ^ 2 * (∑ c, ((seenBy G clus c).card : ℝ) ^ 2)
          / ((Fintype.card U : ℝ) ^ 2 * (p * (1 - p))) := by
  have hp : p ≠ 0 := hp0.ne'
  have h1p : 1 - p ≠ 0 := by linarith
  have hn : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast hU.ne'
  rw [E_var_snipeHat_randomEffects p hp0 hp1 G clus N u e σu2 σe2 m hre hu, hσu, hσe]
  unfold snipeM1 snipeM2
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum]
  field_simp
  ring

end RandomEffects

omit [Fintype C] in
/-- With no analysis graph a unit sees only its own cluster: `R_c` is cluster `c`. -/
lemma seenBy_empty (c : C) : seenBy (Graph.empty U) clus c = univ.filter (fun i => clus i = c) := by
  ext i
  simp [seenBy, touching, Graph.empty, eq_comm]

/-- With no analysis graph, `M₁ = 1`: Horvitz–Thompson sees one cluster per unit. -/
theorem snipeM1_empty (hU : 0 < Fintype.card U) : snipeM1 (Graph.empty U) clus = 1 := by
  have hn : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast hU.ne'
  have hsizes : ∑ c, (clusterSize clus c : ℝ) = Fintype.card U := by
    have := Finset.card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := clus)
      (fun _ _ => Finset.mem_univ _)
    simp only [clusterSize]
    exact_mod_cast this.symm
  unfold snipeM1
  simp only [seenBy_empty]
  change (1 / (Fintype.card U : ℝ)) * ∑ c, (clusterSize clus c : ℝ) = 1
  rw [hsizes]
  field_simp

/-- With no analysis graph, `M₂ = m_w = ∑_k n_k² / n`, the Horvitz–Thompson design effect
of M4's `E_var_tauHat_centered`. -/
theorem snipeM2_empty :
    snipeM2 (Graph.empty U) clus
      = (∑ c, (clusterSize clus c : ℝ) ^ 2) / (Fintype.card U : ℝ) := by
  unfold snipeM2 seenFrom
  simp only [seenBy_empty, Finset.filter_filter]
  rw [one_div_mul_eq_div]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single c]
  · simp [clusterSize]
  · intro g _ hgc
    have : univ.filter (fun i => clus i = c ∧ clus i = g) = ∅ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_and]
      intro h1 h2; exact hgc (h2 ▸ h1)
    simp [this]
  · simp

end Proofs

end ExperimentLib
