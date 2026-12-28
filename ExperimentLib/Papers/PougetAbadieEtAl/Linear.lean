module

public import ExperimentLib.Papers.PougetAbadieEtAl.Setting
public import ExperimentLib.Statistics.DesignBased.LinearOutcomes
public import ExperimentLib.Results.LinearInterference

/-!
# The linear model of interference (Lemma 3 and Theorem 4)

Pouget-Abadie et al. (2019), equation (1): `Y_i(Z) = α + β Z_i + γ ρ_i + ε_i`, with `ρ_i` the
treated share of unit `i`'s neighbourhood `N_i`. We state the results for general interference
weights, `Y_i(Z) = a0_i + β Z_i + γ Σ_j G_ij Z_j`, with `G_ii = 0` and rows summing to one; the
paper's model is `G = nbWeight N` (`nbWeight_spec`, `sum_nbWeight_mul`) with `a0_i = α + ε_i`
for a fixed noise draw. `ρ_C = N⁻¹ Σ_i Σ_{j ∈ C(i)} G_ij` (`rhoC`) is the paper's average share
of a unit's neighbours in its own cluster (`rhoC_nbWeight`).

## Main results

* `expect_tauCr_linear`: under complete randomization, `E(τ̂_cr) = β - γ/(N-1)` (Lemma 3).
* `expect_tauCbr_linear`: under cluster randomization (clusters of any sizes),
  `E(τ̂_cbr) = β + γ(Mρ_C - 1)/(M-1)` (Lemma 3).

Both Lemma 3 results are corollaries of `E_tauHat_balanced` (`Results/LinearInterference.lean`),
which gives the Horvitz–Thompson expectation under the general linear model
`linB a B` [eckles2017]; here `B = linCoef β γ G`.
* `expect_deltaLin`: under the hierarchical design, with clusters of `k` units,
  `E(Δ) = -γ/(n₁-1) {ρ_C + (1-ρ_C)(m₁-1)/(M-1)} - γ(Mρ_C - 1)/(M-1)` (Theorem 4, corrected).
* `abs_expect_deltaLin_add_le`: `|E(Δ) + γρ_C| ≤ |γ|(1/(n₁-1) + 1/(M-1))`, so `E(Δ) ≈ -γρ_C`.

## References

* [pougetabadie2019]
-/

@[expose] public section

open scoped BigOperators
open Finset ExperimentLib.Statistics.DesignBased

namespace ExperimentLib.PougetAbadieEtAl

section General

variable {U C : Type*} [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C]

/-- [Interference weights](goal): no self-weight, nonnegative, and each row sums to one. -/
structure InterferenceWeights (G : U → U → ℝ) : Prop where
  diag : ∀ i, G i i = 0
  row_sum : ∀ i, ∑ j, G i j = 1
  nonneg : ∀ i j, 0 ≤ G i j

/-- The paper's weights: [`G_ij = 1{j ∈ N_i}/|N_i|`](goal), so `Σ_j G_ij Z_j = ρ_i`. -/
noncomputable def nbWeight (N : U → Finset U) (i j : U) : ℝ :=
  if j ∈ N i then ((N i).card : ℝ)⁻¹ else 0

theorem sum_nbWeight_mul (N : U → Finset U) (Z : U → ℝ) (i : U) :
    ∑ j, nbWeight N i j * Z j = (∑ j ∈ N i, Z j) / (N i).card := by
  unfold nbWeight
  simp_rw [ite_mul, zero_mul]
  rw [sum_ite_mem, univ_inter, ← mul_sum, div_eq_inv_mul]

/-- With [nonempty neighbourhoods that exclude the unit itself](hyp:hirr), [the neighbourhood
weights are interference weights](goal). -/
theorem nbWeight_spec (N : U → Finset U) (hne : ∀ i, (N i).Nonempty) (hirr : ∀ i, i ∉ N i) :
    InterferenceWeights (nbWeight N) where
  diag i := by simp [nbWeight, hirr i]
  row_sum i := by
    have h := sum_nbWeight_mul N (fun _ => 1) i
    simp only [mul_one, sum_const, nsmul_eq_mul] at h
    rw [h]
    have : ((N i).card : ℝ) ≠ 0 := by exact_mod_cast (hne i).card_pos.ne'
    field_simp
  nonneg i j := by unfold nbWeight; split_ifs <;> positivity

/-- The [linear model of interference](goal) `Y_i(Z) = a0_i + β Z_i + γ Σ_j G_ij Z_j`. -/
noncomputable def linOutcome (a0 : U → ℝ) (β γ : ℝ) (G : U → U → ℝ) (Z : U → ℝ) (i : U) : ℝ :=
  a0 i + β * Z i + γ * ∑ j, G i j * Z j

/-- The [linear model's coefficients on the assignment](goal), `β 1{j = i} + γ G_ij`. -/
noncomputable def linCoef (β γ : ℝ) (G : U → U → ℝ) (i j : U) : ℝ :=
  β * (if j = i then 1 else 0) + γ * G i j

theorem linOutcome_eq (a0 : U → ℝ) (β γ : ℝ) (G : U → U → ℝ) (Z : U → ℝ) :
    linOutcome a0 β γ G Z = fun i => a0 i + ∑ j, linCoef β γ G i j * Z j := by
  funext i
  unfold linOutcome linCoef
  simp only [add_mul, sum_add_distrib, mul_assoc, ← mul_sum, ite_mul, one_mul, zero_mul,
    sum_ite_eq', mem_univ, ite_true]
  ring

/-- The paper's [`ρ_C`, the average weight a unit puts on its own cluster](goal),
`N⁻¹ Σ_i Σ_{j : cl j = cl i} G_ij`. -/
noncomputable def rhoC (G : U → U → ℝ) (cl : U → C) : ℝ :=
  (∑ i, ∑ j ∈ univ.filter (fun j => cl j = cl i), G i j) / Fintype.card U

omit [Fintype C] in
/-- For neighbourhood weights, [`ρ_C = N⁻¹ Σ_i |N_i ∩ C(i)|/|N_i|`](goal), the paper's
definition. -/
theorem rhoC_nbWeight (N : U → Finset U) (cl : U → C) :
    rhoC (nbWeight N) cl =
      (∑ i, ((N i).filter (fun j => cl j = cl i)).card / ((N i).card : ℝ)) /
        Fintype.card U := by
  unfold rhoC nbWeight
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, div_eq_mul_inv, filter_filter]
  rw [show (univ.filter fun a => cl a = cl i ∧ a ∈ N i) = (N i).filter (fun j => cl j = cl i)
    from by ext j; simp [and_comm]]

/-! ### Cluster totals of affine outcomes -/

/-- The [total of `y` over cluster `c`](goal) for a cluster map `cl`. -/
noncomputable def clTotal (cl : U → C) (y : U → ℝ) (c : C) : ℝ :=
  ∑ i ∈ univ.filter (fun i => cl i = c), y i

/-- The [cluster-level coefficients](goal) `Σ_{i ∈ c} Σ_{j ∈ d} a_ij`. -/
noncomputable def clMass (cl : U → C) (a : U → U → ℝ) (c d : C) : ℝ :=
  ∑ i ∈ univ.filter (fun i => cl i = c), ∑ j ∈ univ.filter (fun j => cl j = d), a i j

omit [DecidableEq U] in
theorem sum_fiberwise_dep (cl : U → C) (F : U → C → ℝ) :
    ∑ d, ∑ j ∈ univ.filter (fun j => cl j = d), F j d = ∑ j, F j (cl j) := by
  rw [← Finset.sum_fiberwise univ cl (fun j => F j (cl j))]
  refine sum_congr rfl fun d _ => sum_congr rfl fun j hj => ?_
  rw [(mem_filter.mp hj).2]

omit [DecidableEq U] in
theorem sum_mul_ind_cl (cl : U → C) (B : Finset C) (f : U → ℝ) :
    ∑ j, f j * ind B (cl j) = ∑ d, (∑ j ∈ univ.filter (fun j => cl j = d), f j) * ind B d := by
  rw [← sum_fiberwise_dep cl (fun j d => f j * ind B d)]
  exact sum_congr rfl fun d _ => (sum_mul _ _ _).symm

omit [DecidableEq U] in
theorem clTotal_linear (cl : U → C) (c0 : U → ℝ) (a : U → U → ℝ) (B : Finset C) :
    clTotal cl (fun i => c0 i + ∑ j, a i j * ind B (cl j)) =
      fun c => clTotal cl c0 c + ∑ d, clMass cl a c d * ind B d := by
  funext c
  unfold clTotal clMass
  rw [sum_add_distrib]
  congr 1
  simp_rw [sum_mul_ind_cl cl B]
  rw [sum_comm]
  exact sum_congr rfl fun d _ => (sum_mul _ _ _).symm

omit [DecidableEq U] in
theorem sum_clMass_diag (cl : U → C) (a : U → U → ℝ) :
    ∑ c, clMass cl a c c = ∑ i, ∑ j ∈ univ.filter (fun j => cl j = cl i), a i j :=
  sum_fiberwise_dep cl (fun i c => ∑ j ∈ univ.filter (fun j => cl j = c), a i j)

omit [DecidableEq U] in
theorem sum_sum_clMass (cl : U → C) (a : U → U → ℝ) :
    ∑ c, ∑ d, clMass cl a c d = ∑ i, ∑ j, a i j := by
  unfold clMass
  have h := Finset.sum_fiberwise univ cl (fun i => ∑ j, a i j)
  beta_reduce at h
  rw [← h]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  exact Finset.sum_fiberwise univ cl (fun j => a i j)

/-! ### Lemma 3

Both cases are corollaries of `ExperimentLib.E_tauHat_balanced` (the exact Horvitz–Thompson
expectation under the general linear model and complete randomization of clusters). With
treatment probability `p = m_t/M`, `tauHat` is the paper's `τ̂_cbr = (M/N)(Ȳ⁺_t - Ȳ⁺_c)`; with
singleton clusters (`clus = id`) and `p = n_t/N` it is the difference in means `τ̂_cr`. -/

theorem sum_linCoef_eq (β γ : ℝ) {G : U → U → ℝ} (hG : InterferenceWeights G) (i : U) :
    ∑ j, linCoef β γ G i j = β + γ := by
  simp [linCoef, sum_add_distrib, ← mul_sum, hG.row_sum]

omit [Fintype C] in
theorem sum_filter_linCoef_eq (cl : U → C) (β γ : ℝ) (G : U → U → ℝ) (i : U) :
    ∑ j ∈ univ.filter (fun j => cl i = cl j), linCoef β γ G i j =
      β + γ * ∑ j ∈ univ.filter (fun j => cl j = cl i), G i j := by
  rw [filter_congr (q := fun j => cl j = cl i) fun j _ => eq_comm]
  simp [linCoef, sum_add_distrib, ← mul_sum]

/-- **Lemma 3, cluster-randomized design.** Clusters given by `cl` (of any sizes); a uniform
`m_t`-subset of the `M` clusters is treated (`balancedDesign`), and `τ̂_cbr` is the
Horvitz–Thompson estimator `tauHat` with `p = m_t/M`, which equals `(M/N)(Ȳ⁺_t - Ȳ⁺_c)`. Under
the linear model with [interference weights](hyp:hG), [`E(τ̂_cbr) = β + γ(Mρ_C - 1)/(M-1)`](goal).
-/
theorem expect_tauCbr_linear (cl : U → C) {G : U → U → ℝ} (hG : InterferenceWeights G)
    (hU : 0 < Fintype.card U) {mt : ℕ} (hn : mt ≤ Fintype.card C) (h0 : 0 < mt)
    (h1 : mt < Fintype.card C) (a0 : U → ℝ) (β γ : ℝ) :
    (balancedDesign (C := C) mt hn).E
        (tauHat ((mt : ℝ) / Fintype.card C) cl (linB a0 (linCoef β γ G))) =
      β + γ * ((Fintype.card C : ℝ) * rhoC G cl - 1) / ((Fintype.card C : ℝ) - 1) := by
  rw [E_tauHat_balanced cl a0 (linCoef β γ G) mt hn h0 h1]
  have hM : (2 : ℝ) ≤ Fintype.card C := by
    have : 2 ≤ Fintype.card C := by omega
    exact_mod_cast this
  set M : ℝ := (Fintype.card C : ℝ)
  have hrow : ∀ i, ∑ j, (if cl i = cl j then linCoef β γ G i j
      else -(linCoef β γ G i j) / (M - 1)) =
      (β + γ * ∑ j ∈ univ.filter (fun j => cl j = cl i), G i j) -
        ((β + γ) - (β + γ * ∑ j ∈ univ.filter (fun j => cl j = cl i), G i j)) / (M - 1) := by
    intro i
    rw [sum_ite, sum_filter_linCoef_eq, ← sum_linCoef_eq β γ hG i,
      ← sum_filter_add_sum_filter_not univ (fun j => cl i = cl j) (linCoef β γ G i),
      sum_filter_linCoef_eq]
    simp only [neg_div, sum_neg_distrib, ← sum_div]
    ring
  simp only [hrow]
  unfold rhoC
  rw [sum_sub_distrib, ← sum_div, sum_sub_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum,
    sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul]
  have hN : (0 : ℝ) < Fintype.card U := by exact_mod_cast hU
  have h1' : M - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- **Lemma 3, completely randomized design.** Complete randomization of `n_t` of the `N` units
is `balancedDesign` with singleton clusters, and `tauHat` with `p = n_t/N` is then the difference
in means `τ̂_cr`. Under the linear model with [interference weights](hyp:hG) and
[`0 < n_t < N`](hyp:h0), [`E(τ̂_cr) = β - γ/(N-1)`](goal). -/
theorem expect_tauCr_linear {G : U → U → ℝ} (hG : InterferenceWeights G) {nt : ℕ}
    (hn : nt ≤ Fintype.card U) (h0 : 0 < nt) (h1 : nt < Fintype.card U) (a0 : U → ℝ)
    (β γ : ℝ) :
    (balancedDesign (C := U) nt hn).E
        (tauHat ((nt : ℝ) / Fintype.card U) id (linB a0 (linCoef β γ G))) =
      β - γ / ((Fintype.card U : ℝ) - 1) := by
  rw [expect_tauCbr_linear id hG (by omega) hn h0 h1]
  have hρ : rhoC G (id : U → U) = 0 := by
    unfold rhoC
    simp [filter_eq', hG.diag]
  rw [hρ]
  ring

end General

/-! ### Theorem 4: the hierarchical design -/

section Hierarchical

variable {C : Type*} [Fintype C] [DecidableEq C] {k : ℕ}

/-- The [assignment under the hierarchical design](goal): unit `j` is treated when it is in `A`
(treated in the cr arm) or its cluster is in `B` (treated in the cbr arm). -/
noncomputable def hierZ (A : Finset (C × Fin k)) (B : Finset C) (j : C × Fin k) : ℝ :=
  ind A j + ind B j.1

/-- The [statistic `Δ = τ̂_cr - τ̂_cbr` under the linear model of interference](goal): both
estimators use the observed outcomes `Y_i(Z)`, with `Z = hierZ A B`. -/
noncomputable def deltaLin (n1t m2t : ℕ) (a0 : C × Fin k → ℝ) (β γ : ℝ)
    (G : C × Fin k → C × Fin k → ℝ) (ω : Finset C) (A : Finset (C × Fin k)) (B : Finset C) :
    ℝ :=
  dimOn (crUnits k ω) n1t (linOutcome a0 β γ G (hierZ A B)) (linOutcome a0 β γ G (hierZ A B))
      A -
    (k : ℝ)⁻¹ * dimOn (cbrClusters ω) m2t (clusterTotal (linOutcome a0 β γ G (hierZ A B)))
      (clusterTotal (linOutcome a0 β γ G (hierZ A B))) B

theorem linOutcome_hierZ_A (a0 : C × Fin k → ℝ) (β γ : ℝ) (G : C × Fin k → C × Fin k → ℝ)
    (A : Finset (C × Fin k)) (B : Finset C) :
    linOutcome a0 β γ G (hierZ A B) = fun i =>
      (a0 i + ∑ j, linCoef β γ G i j * ind B j.1) + ∑ j, linCoef β γ G i j * ind A j := by
  rw [linOutcome_eq]; funext i; unfold hierZ
  simp only [mul_add, sum_add_distrib]; ring

theorem linOutcome_hierZ_B (a0 : C × Fin k → ℝ) (β γ : ℝ) (G : C × Fin k → C × Fin k → ℝ)
    (A : Finset (C × Fin k)) (B : Finset C) :
    linOutcome a0 β γ G (hierZ A B) = fun i =>
      (a0 i + ∑ j, linCoef β γ G i j * ind A j) + ∑ j, linCoef β γ G i j * ind B j.1 := by
  rw [linOutcome_eq]; funext i; unfold hierZ
  simp only [mul_add, sum_add_distrib]; ring

omit [DecidableEq C] in
theorem filter_fst_eq [DecidableEq C] (c : C) :
    (univ.filter fun i : C × Fin k => i.1 = c) = {c} ×ˢ univ := by
  ext ⟨x, a⟩; simp [eq_comm]

theorem card_filter_fst (c : C) : (univ.filter fun i : C × Fin k => i.1 = c).card = k := by
  rw [filter_fst_eq, card_product, card_singleton, card_univ, Fintype.card_fin, one_mul]

theorem clusterTotal_eq_clTotal (y : C × Fin k → ℝ) : clusterTotal y = clTotal Prod.fst y := by
  funext c; unfold clusterTotal clTotal; rw [filter_fst_eq, sum_product, sum_singleton]

theorem sum_crUnits (ω : Finset C) (F : C × Fin k → ℝ) :
    ∑ i ∈ crUnits k ω, F i = ∑ c ∈ ω, clTotal Prod.fst F c := by
  unfold crUnits; rw [sum_product]
  refine sum_congr rfl fun c _ => ?_
  rw [← congrFun (clusterTotal_eq_clTotal F) c]; rfl

theorem clMass_linCoef (β γ : ℝ) (G : C × Fin k → C × Fin k → ℝ) (c d : C) :
    clMass Prod.fst (linCoef β γ G) c d =
      β * (if d = c then (k : ℝ) else 0) + γ * clMass Prod.fst G c d := by
  unfold clMass linCoef
  simp only [sum_add_distrib, ← mul_sum]
  congr 2
  have h : ∀ i ∈ univ.filter (fun i : C × Fin k => i.1 = c),
      ∑ j ∈ univ.filter (fun j : C × Fin k => j.1 = d), (if j = i then (1 : ℝ) else 0) =
        if d = c then 1 else 0 := by
    intro i hi
    rw [sum_ite_eq']
    have := (mem_filter.mp hi).2
    by_cases hdc : d = c <;> simp [this, hdc, eq_comm]
  rw [sum_congr rfl h, sum_const, card_filter_fst, nsmul_eq_mul]
  split_ifs <;> simp

variable {m1 n1t m2t : ℕ} {G : C × Fin k → C × Fin k → ℝ}

/-- The [mean of `τ̂_cr` given the arms and the cbr arm's assignment](goal):
`β - γ Q(ω)/(n₁(n₁-1))`, with `Q(ω)` the interference weight inside the cr arm. -/
theorem expect_crPart (h : Sizes C k m1 n1t m2t) (hG : InterferenceWeights G) {ω : Finset C}
    (hω : ω ∈ powersetCard m1 (univ : Finset C)) (B : Finset C) (a0 : C × Fin k → ℝ)
    (β γ : ℝ) :
    subsetAvg (crUnits k ω) n1t (fun A => dimOn (crUnits k ω) n1t
      (linOutcome a0 β γ G (hierZ A B)) (linOutcome a0 β γ G (hierZ A B)) A) =
      β - γ * (∑ c ∈ ω, ∑ d ∈ ω, clMass Prod.fst G c d) /
        (((m1 : ℝ) * k) * ((m1 : ℝ) * k - 1)) := by
  have hcr := card_crUnits (k := k) hω
  simp_rw [linOutcome_hierZ_A]
  rw [subsetAvg_dimOn_linear h.n1t_pos (by rw [hcr]; exact h.n1t_lt), hcr]
  have hd : ∀ i, linCoef β γ G i i = β := fun i => by simp [linCoef, hG.diag]
  have hs : ∀ i ∈ crUnits k ω, ∑ j ∈ crUnits k ω, linCoef β γ G i j =
      β + γ * ∑ j ∈ crUnits k ω, G i j := fun i hi => by
    simp [linCoef, sum_add_distrib, ← mul_sum, hi]
  have hQ : ∑ i ∈ crUnits k ω, ∑ j ∈ crUnits k ω, G i j =
      ∑ c ∈ ω, ∑ d ∈ ω, clMass Prod.fst G c d := by
    rw [sum_crUnits]
    refine sum_congr rfl fun c _ => ?_
    unfold clTotal clMass
    simp_rw [sum_crUnits]
    unfold clTotal
    rw [sum_comm]
  rw [sum_congr rfl hs]
  simp only [hd, sum_const, hcr, nsmul_eq_mul, sum_add_distrib, ← mul_sum, hQ]
  push_cast
  have hn : (2 : ℝ) ≤ (m1 : ℝ) * k := by exact_mod_cast h.n1_two
  have h1 : (m1 : ℝ) * k - 1 ≠ 0 := by linarith
  have h6 : (m1 : ℝ) ≠ 0 := by
    have := h.m1_pos; positivity
  have h7 : (k : ℝ) ≠ 0 := by
    have := h.k_pos; positivity
  field_simp
  ring

/-- The [mean of `τ̂_cbr` given the arms and the cr arm's assignment](goal). -/
theorem expect_cbrPart (h : Sizes C k m1 n1t m2t) {ω : Finset C}
    (hω : ω ∈ powersetCard m1 (univ : Finset C)) (A : Finset (C × Fin k)) (a0 : C × Fin k → ℝ)
    (β γ : ℝ) :
    subsetAvg (cbrClusters ω) m2t (fun B => (k : ℝ)⁻¹ * dimOn (cbrClusters ω) m2t
      (clusterTotal (linOutcome a0 β γ G (hierZ A B)))
      (clusterTotal (linOutcome a0 β γ G (hierZ A B))) B) =
      β + γ * ((∑ c ∈ cbrClusters ω, clMass Prod.fst G c c) /
          ((k : ℝ) * ((Fintype.card C : ℝ) - m1)) -
        (∑ c ∈ cbrClusters ω, ∑ d ∈ cbrClusters ω, clMass Prod.fst G c d -
            ∑ c ∈ cbrClusters ω, clMass Prod.fst G c c) /
          ((k : ℝ) * ((Fintype.card C : ℝ) - m1) * ((Fintype.card C : ℝ) - m1 - 1))) := by
  have hcbr := card_cbrClusters hω
  simp_rw [linOutcome_hierZ_B, clusterTotal_eq_clTotal, clTotal_linear]
  rw [subsetAvg_const_mul, subsetAvg_dimOn_linear h.m2t_pos (by rw [hcbr]; exact h.m2t_lt), hcbr]
  have hs : ∀ c ∈ cbrClusters ω, ∑ d ∈ cbrClusters ω, clMass Prod.fst (linCoef β γ G) c d =
      β * k + γ * ∑ d ∈ cbrClusters ω, clMass Prod.fst G c d := fun c hc => by
    simp [clMass_linCoef, sum_add_distrib, ← mul_sum, hc]
  rw [sum_congr rfl hs]
  simp only [clMass_linCoef, ite_true, sum_add_distrib, ← mul_sum, sum_const, hcbr,
    nsmul_eq_mul]
  rw [Nat.cast_sub h.m1_le]
  have hk : (0 : ℝ) < k := by exact_mod_cast h.k_pos
  have hm2 : (m1 : ℝ) + 2 ≤ Fintype.card C := by exact_mod_cast h.m2_two
  have h1 : (Fintype.card C : ℝ) - m1 ≠ 0 := by linarith
  have h2 : (Fintype.card C : ℝ) - m1 - 1 ≠ 0 := by linarith
  have h3 : (k : ℝ) ≠ 0 := hk.ne'
  field_simp
  ring

/-- The [mean of `Δ` given the arms](goal), linear in three sums over the cluster-level weights
`H(c, d) = clMass Prod.fst G c d`. -/
theorem inner_deltaLin (h : Sizes C k m1 n1t m2t) (hG : InterferenceWeights G) {ω : Finset C}
    (hω : ω ∈ powersetCard m1 (univ : Finset C)) (a0 : C × Fin k → ℝ) (β γ : ℝ) :
    subsetAvg (crUnits k ω) n1t (fun A => subsetAvg (cbrClusters ω) m2t
      (deltaLin n1t m2t a0 β γ G ω A)) =
      -(γ / (((m1 : ℝ) * k) * ((m1 : ℝ) * k - 1))) *
          (∑ c ∈ ω, ∑ d ∈ ω, clMass Prod.fst G c d) +
        (-(γ / ((k : ℝ) * ((Fintype.card C : ℝ) - m1))) -
            γ / ((k : ℝ) * ((Fintype.card C : ℝ) - m1) * ((Fintype.card C : ℝ) - m1 - 1))) *
          (∑ c ∈ cbrClusters ω, clMass Prod.fst G c c) +
        γ / ((k : ℝ) * ((Fintype.card C : ℝ) - m1) * ((Fintype.card C : ℝ) - m1 - 1)) *
          (∑ c ∈ cbrClusters ω, ∑ d ∈ cbrClusters ω, clMass Prod.fst G c d) := by
  have hcr := card_crUnits (k := k) hω
  have hcbr := card_cbrClusters hω
  have hr : n1t ≤ (crUnits k ω).card := by rw [hcr]; exact h.n1t_lt.le
  have hq : m2t ≤ (cbrClusters ω).card := by rw [hcbr]; exact h.m2t_lt.le
  unfold deltaLin
  simp only [subsetAvg_sub]
  rw [subsetAvg_comm, subsetAvg_congr _ _ (fun B _ => expect_crPart h hG hω B a0 β γ),
    subsetAvg_const hq, subsetAvg_congr _ _ (fun A _ => expect_cbrPart (G := G) h hω A a0 β γ),
    subsetAvg_const hr]
  ring

/-- **Theorem 4, corrected.** With clusters of `k` units, [nondegenerate arms](hyp:h) and
[interference weights](hyp:hG), under the hierarchical design [`E(Δ) = -γ/(n₁-1) {ρ_C +
(1-ρ_C)(m₁-1)/(M-1)} - γ(Mρ_C - 1)/(M-1)`](goal). -/
theorem expect_deltaLin (h : Sizes C k m1 n1t m2t) (hG : InterferenceWeights G)
    (a0 : C × Fin k → ℝ) (β γ : ℝ) :
    hierE k m1 n1t m2t (deltaLin n1t m2t a0 β γ G) =
      -γ / ((m1 : ℝ) * k - 1) * (rhoC G Prod.fst +
          (1 - rhoC G Prod.fst) * ((m1 : ℝ) - 1) / ((Fintype.card C : ℝ) - 1)) -
        γ * ((Fintype.card C : ℝ) * rhoC G Prod.fst - 1) / ((Fintype.card C : ℝ) - 1) := by
  unfold hierE
  rw [subsetAvg_congr _ _ (fun ω hω => inner_deltaLin h hG hω a0 β γ)]
  have hM := h.card_univ_ge
  have hMm : Fintype.card C - m1 ≤ (univ : Finset C).card := by rw [card_univ]; omega
  rw [subsetAvg_add, subsetAvg_add, subsetAvg_const_mul, subsetAvg_const_mul,
    subsetAvg_const_mul, subsetAvg_sum_sum_mem hM]
  unfold cbrClusters
  rw [subsetAvg_compl hM (fun S => ∑ c ∈ S, clMass Prod.fst G c c),
    subsetAvg_compl hM (fun S => ∑ c ∈ S, ∑ d ∈ S, clMass Prod.fst G c d),
    subsetAvg_sum_mem (by rw [card_univ] at *; omega), subsetAvg_sum_sum_mem (by
      rw [card_univ] at *; omega), card_univ, Nat.cast_sub h.m1_le]
  have hD : ∑ c, clMass Prod.fst G c c =
      ((Fintype.card C : ℝ) * k) * rhoC G (Prod.fst : C × Fin k → C) := by
    rw [sum_clMass_diag]
    unfold rhoC
    rw [Fintype.card_prod, Fintype.card_fin]
    have hk : (0 : ℝ) < k := by exact_mod_cast h.k_pos
    have hM2 : (2 : ℝ) ≤ Fintype.card C := by exact_mod_cast h.M_two
    push_cast
    field_simp
  have hT : ∑ c, ∑ d, clMass Prod.fst G c d = (Fintype.card C : ℝ) * k := by
    rw [sum_sum_clMass]
    simp [hG.row_sum, Fintype.card_prod]
  rw [hD, hT]
  set ρ := rhoC G (Prod.fst : C × Fin k → C)
  have hk : (0 : ℝ) < k := by exact_mod_cast h.k_pos
  have hm : (1 : ℝ) ≤ m1 := by exact_mod_cast h.m1_pos
  have hmM : (m1 : ℝ) + 2 ≤ Fintype.card C := by exact_mod_cast h.m2_two
  have hn : (2 : ℝ) ≤ (m1 : ℝ) * k := by exact_mod_cast h.n1_two
  have h1 : (Fintype.card C : ℝ) - m1 ≠ 0 := by linarith
  have h2 : (Fintype.card C : ℝ) - m1 - 1 ≠ 0 := by linarith
  have h3 : (Fintype.card C : ℝ) - 1 ≠ 0 := by linarith
  have h4 : (Fintype.card C : ℝ) ≠ 0 := by linarith
  have h5 : (m1 : ℝ) * k - 1 ≠ 0 := by linarith
  have h6 : (m1 : ℝ) ≠ 0 := by linarith
  have h7 : (k : ℝ) ≠ 0 := hk.ne'
  field_simp
  ring

omit [Fintype C] [DecidableEq C] in
theorem rhoC_mem {U C : Type*} [Fintype U] [DecidableEq U] [DecidableEq C] {G : U → U → ℝ}
    (hG : InterferenceWeights G) (cl : U → C) (hU : 0 < Fintype.card U) :
    0 ≤ rhoC G cl ∧ rhoC G cl ≤ 1 := by
  unfold rhoC
  have hN : (0 : ℝ) < Fintype.card U := by exact_mod_cast hU
  have hle : ∑ i, ∑ j ∈ univ.filter (fun j => cl j = cl i), G i j ≤ Fintype.card U := by
    calc ∑ i, ∑ j ∈ univ.filter (fun j => cl j = cl i), G i j ≤ ∑ i : U, ∑ j, G i j :=
          sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            fun j _ _ => hG.nonneg i j
      _ = Fintype.card U := by simp [hG.row_sum]
  refine ⟨div_nonneg (sum_nonneg fun i _ => sum_nonneg fun j _ => hG.nonneg i j) hN.le, ?_⟩
  rw [div_le_one hN]; exact hle

/-- **Theorem 4, the approximation.** Under the same hypotheses,
[`|E(Δ) + γρ_C| ≤ |γ| (1/(n₁-1) + 1/(M-1))`](goal): `E(Δ) ≈ -γρ_C` when `n₁` and `M` are
large, not the paper's `+γρ_C`. -/
theorem abs_expect_deltaLin_add_le (h : Sizes C k m1 n1t m2t) (hG : InterferenceWeights G)
    (a0 : C × Fin k → ℝ) (β γ : ℝ) :
    |hierE k m1 n1t m2t (deltaLin n1t m2t a0 β γ G) + γ * rhoC G Prod.fst| ≤
      |γ| * (1 / ((m1 : ℝ) * k - 1) + 1 / ((Fintype.card C : ℝ) - 1)) := by
  rw [expect_deltaLin h hG]
  have hU : 0 < Fintype.card (C × Fin k) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_pos (by have := h.M_two; omega) h.k_pos
  obtain ⟨hρ0, hρ1⟩ := rhoC_mem hG (Prod.fst : C × Fin k → C) hU
  set ρ := rhoC G (Prod.fst : C × Fin k → C)
  have hm : (1 : ℝ) ≤ m1 := by exact_mod_cast h.m1_pos
  have hmM : (m1 : ℝ) + 2 ≤ Fintype.card C := by exact_mod_cast h.m2_two
  have hn : (2 : ℝ) ≤ (m1 : ℝ) * k := by exact_mod_cast h.n1_two
  have hM1 : (0 : ℝ) < (Fintype.card C : ℝ) - 1 := by linarith
  have hn1 : (0 : ℝ) < (m1 : ℝ) * k - 1 := by linarith
  set q := ((m1 : ℝ) - 1) / ((Fintype.card C : ℝ) - 1)
  have hq0 : 0 ≤ q := div_nonneg (by linarith) hM1.le
  have hq1 : q ≤ 1 := by rw [div_le_one hM1]; linarith
  set X := ρ + (1 - ρ) * q
  have hX0 : 0 ≤ X := by have := mul_nonneg (sub_nonneg.mpr hρ1) hq0; linarith
  have hX1 : X ≤ 1 := by nlinarith
  have e : -γ / ((m1 : ℝ) * k - 1) * (ρ + (1 - ρ) * ((m1 : ℝ) - 1) /
        ((Fintype.card C : ℝ) - 1)) -
        γ * ((Fintype.card C : ℝ) * ρ - 1) / ((Fintype.card C : ℝ) - 1) + γ * ρ =
      γ * (-(X / ((m1 : ℝ) * k - 1)) + (1 - ρ) / ((Fintype.card C : ℝ) - 1)) := by
    simp only [X, q]
    field_simp
    ring
  rw [e, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg γ)
  have a1 : X / ((m1 : ℝ) * k - 1) ≤ 1 / ((m1 : ℝ) * k - 1) :=
    div_le_div_of_nonneg_right hX1 hn1.le
  have a2 : 0 ≤ X / ((m1 : ℝ) * k - 1) := div_nonneg hX0 hn1.le
  have a3 : (1 - ρ) / ((Fintype.card C : ℝ) - 1) ≤ 1 / ((Fintype.card C : ℝ) - 1) :=
    div_le_div_of_nonneg_right (by linarith) hM1.le
  have a4 : 0 ≤ (1 - ρ) / ((Fintype.card C : ℝ) - 1) := div_nonneg (by linarith) hM1.le
  rw [abs_le]
  constructor <;> linarith

/-- **Theorem 4, the printed sign.** Under the same hypotheses, [`E(Δ)` differs from the
printed `γρ_C` by at least `2|γ|ρ_C - |γ|(1/(n₁-1) + 1/(M-1))`](goal), which stays away from
zero as the arms grow whenever `γρ_C ≠ 0`. -/
theorem abs_expect_deltaLin_sub_ge (h : Sizes C k m1 n1t m2t) (hG : InterferenceWeights G)
    (a0 : C × Fin k → ℝ) (β γ : ℝ) :
    2 * |γ| * rhoC G Prod.fst -
        |γ| * (1 / ((m1 : ℝ) * k - 1) + 1 / ((Fintype.card C : ℝ) - 1)) ≤
      |hierE k m1 n1t m2t (deltaLin n1t m2t a0 β γ G) - γ * rhoC G Prod.fst| := by
  have hb := abs_expect_deltaLin_add_le h hG a0 β γ
  have hU : 0 < Fintype.card (C × Fin k) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_pos (by have := h.M_two; omega) h.k_pos
  have hρ0 := (rhoC_mem hG (Prod.fst : C × Fin k → C) hU).1
  set E := hierE k m1 n1t m2t (deltaLin n1t m2t a0 β γ G)
  set ρ := rhoC G (Prod.fst : C × Fin k → C)
  have h2 : |2 * γ * ρ| = 2 * |γ| * ρ := by
    rw [abs_mul, abs_mul, abs_of_nonneg hρ0]; norm_num
  have tri : |2 * γ * ρ| ≤ |E + γ * ρ| + |E - γ * ρ| := by
    have : 2 * γ * ρ = (E + γ * ρ) - (E - γ * ρ) := by ring
    rw [this]; exact abs_sub _ _
  linarith

end Hierarchical

end ExperimentLib.PougetAbadieEtAl
