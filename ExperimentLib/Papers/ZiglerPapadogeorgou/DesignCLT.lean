/-
Design-based asymptotic normality of the population IPTW estimator (16) of Zigler &
Papadogeorgou (arXiv:1807.08660v1, §5.2), for a fixed population of `K` clusters with a known
cluster propensity and assignment independent across clusters.

The paper asserts (l. 294) that eq. (16) is "asymptotically normal … as the number of clusters
`K` increases" and gives no proof. Here the population is fixed and only the treatment vectors
are random: cluster `k` draws `A^k` from its own design `D_k` (any law on its treatment vectors,
for example a covariate-dependent Bernoulli design), independently across clusters, so the
assignment law is the product design `∏_k D_k`. Eq. (16) is then the average
`K⁻¹ ∑_k Ŷ^k(A^k)` of independent cluster estimates.

* `indep_kolmogorov`: for any independent cluster estimates `e_k` with `|e_k − E e_k| ≤ B` and
  `Var Ŷ > 0`, a finite-`K` Kolmogorov (Berry–Esseen type) bound
  `sup_s |Pr[(Ŷ − E Ŷ)/√Var Ŷ ≤ s] − Φ(s)| ≤ rinottErr(1, K, B/(K √Var Ŷ))`, from Rinott's
  theorem with the diagonal dependency graph (`ExperimentLib.Probability.rinottErr`).
* `indep_kolmogorov_floor`: under `Var Ŷ ≥ c/K` the bound is `rinottErr(1, K, B/√(cK))`, which is
  `O(1/√K)`; `tendsto_rinottErr_one` shows it tends to zero.
* `Var_clusterAvg`: `Var Ŷ = K⁻² ∑_k Var Ŷ^k`.
* `design_kolmogorov`: the IPTW form. With weights `|g| ≤ G`, outcomes `|Y| ≤ B` and a known
  cluster propensity at least `ρ > 0`, the bound holds with `B` replaced by `2GB/ρ`, around the
  target `K⁻¹ ∑_k barY_k` (the mean of `Ŷ`, `E_ipwAvg`).
* `ipwAvg_kolmogorov_le`, `ipwAvgDE_kolmogorov_le`: eq. (16) and the direct-effect contrast of eq.
  (13), with the key-associated weights.
* `design_clt`: the CLT corollary, uniform over populations: for bounded outcomes, propensity at
  least `ρ` and `Var Ŷ ≥ c/K`, for every `ε > 0` there is `K₀` such that every population with at
  least `K₀` clusters has Kolmogorov distance at most `ε`.
-/
module

public import ExperimentLib.Statistics.DesignBased.Variance
public import ExperimentLib.Papers.ZiglerPapadogeorgou.Estimator
public import ExperimentLib.Probability.RinottError
public import Causalean.Experimentation.DesignBased.IndepSummandsCLT
public import Causalean.Experimentation.DesignBased.ProductVariance

@[expose] public section

open scoped BigOperators Topology
open Finset Filter MeasureTheory ProbabilityTheory
open Causalean.Experimentation.DesignBased

namespace ExperimentLib
namespace ZP

open PSIM (Loc res pi1 Pos wt barY)
open ExperimentLib.Probability (rinottErr rinottErr_mono)

/-! ### Two facts about finite designs -/

section DesignFacts

variable {Ω : Type*} [Fintype Ω]

/-- [A statistic that takes different values at two assignments of positive probability has
positive variance](goal). -/
lemma Var_pos_of_ne (D : FiniteDesign Ω) (X : Ω → ℝ) {z₀ z₁ : Ω} (h₀ : 0 < D.p z₀)
    (h₁ : 0 < D.p z₁) (hne : X z₀ ≠ X z₁) : 0 < D.Var X := by
  classical
  unfold FiniteDesign.Var FiniteDesign.E
  have hnn : ∀ z, 0 ≤ D.p z * (X z - ∑ z', D.p z' * X z') ^ 2 :=
    fun z => mul_nonneg (D.p_nonneg z) (sq_nonneg _)
  by_cases h : X z₀ = ∑ z', D.p z' * X z'
  · have hne' : X z₁ - ∑ z', D.p z' * X z' ≠ 0 := by
      intro h'; exact hne (by linarith)
    exact lt_of_lt_of_le (mul_pos h₁ (pow_pos (abs_pos.2 hne') 2 |>.trans_eq (sq_abs _)))
      (Finset.single_le_sum (fun z _ => hnn z) (Finset.mem_univ z₁))
  · have hne' : X z₀ - ∑ z', D.p z' * X z' ≠ 0 := sub_ne_zero.2 h
    exact lt_of_lt_of_le (mul_pos h₀ (pow_pos (abs_pos.2 hne') 2 |>.trans_eq (sq_abs _)))
      (Finset.single_le_sum (fun z _ => hnn z) (Finset.mem_univ z₀))

end DesignFacts

/-! ### Independent cluster estimates -/

section Generic

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {α : κ → Type*} [∀ k, Fintype (α k)]

/-- The [population average](goal) `K⁻¹ ∑_k e_k(w_k)` of [cluster estimates `e_k`, each a
function of its own cluster's treatment vector](hyp:e), at [the assignment `w`](hyp:w). -/
noncomputable def clusterAvg (e : ∀ k, α k → ℝ) (w : ∀ k, α k) : ℝ :=
  (∑ k, e k (w k)) / (Fintype.card κ : ℝ)

/-- [`E Ŷ = K⁻¹ ∑_k E e_k`](goal) under [independent cluster designs](hyp:D). -/
lemma E_clusterAvg (D : ∀ k, FiniteDesign (α k)) (e : ∀ k, α k → ℝ) :
    (prodDesign D).E (clusterAvg e) = (∑ k, (D k).E (e k)) / (Fintype.card κ : ℝ) := by
  unfold clusterAvg
  simp_rw [div_eq_mul_inv]
  rw [FiniteDesign.E_mul_const, FiniteDesign.E_sum]
  congr 1
  exact Finset.sum_congr rfl fun k _ => FiniteDesign.E_prod_apply D k (e k)

/-- [`Var Ŷ = K⁻² ∑_k Var e_k`](goal) under [independent cluster designs](hyp:D). -/
lemma Var_clusterAvg (D : ∀ k, FiniteDesign (α k)) (e : ∀ k, α k → ℝ) :
    (prodDesign D).Var (clusterAvg e)
      = (∑ k, (D k).Var (e k)) / (Fintype.card κ : ℝ) ^ 2 := by
  have h : clusterAvg e = fun w => ∑ k, (Fintype.card κ : ℝ)⁻¹ * e k (w k) := by
    funext w; unfold clusterAvg; rw [div_eq_inv_mul, Finset.mul_sum]
  rw [h, FiniteDesign.Var_prod_linear_comb D (fun _ => (Fintype.card κ : ℝ)⁻¹) e, ← Finset.mul_sum,
    inv_pow, inv_mul_eq_div]

variable [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSingletonClass (α k)]

/-- **Finite-`K` Kolmogorov bound for independent cluster estimates.** For [independent cluster
designs](hyp:D) and [cluster estimates](hyp:e) with [`|e_k − E e_k| ≤ B`](hyp:hB) and
[`Var Ŷ > 0`](hyp:hV), [for every `s`,
`|Pr[(Ŷ − E Ŷ)/√Var Ŷ ≤ s] − Φ(s)| ≤ rinottErr(1, K, B/(K √Var Ŷ))`](goal). Rinott's theorem with
the diagonal dependency graph (each cluster depends only on itself). -/
theorem indep_kolmogorov (D : ∀ k, FiniteDesign (α k)) (e : ∀ k, α k → ℝ) (B : ℝ)
    (hB : ∀ k a, |e k a - (D k).E (e k)| ≤ B)
    (hV : 0 < (prodDesign D).Var (clusterAvg e)) (s : ℝ) :
    |(prodDesign D).Pr (fun w => (clusterAvg e w - (prodDesign D).E (clusterAvg e)) /
        Real.sqrt ((prodDesign D).Var (clusterAvg e)) ≤ s) - stdNormalCdf s|
      ≤ rinottErr 1 (Fintype.card κ)
          (B / (Fintype.card κ * Real.sqrt ((prodDesign D).Var (clusterAvg e)))) := by
  classical
  set P := prodDesign D with hPdef
  set T := clusterAvg e with hTdef
  set σ := Real.sqrt (P.Var T) with hσdef
  have hσ : 0 < σ := Real.sqrt_pos.2 hV
  have hn : 0 < Fintype.card κ := by
    rcases Nat.eq_zero_or_pos (Fintype.card κ) with h0 | h
    · exfalso
      have hT : T = fun _ => 0 := funext fun w => by simp [hTdef, clusterAvg, h0]
      have : P.Var T = 0 := by
        rw [hT]; unfold FiniteDesign.Var; simp
      linarith
    · exact h
  set n : ℝ := (Fintype.card κ : ℝ) with hndef
  have hn' : 0 < n := by simp only [hndef]; exact_mod_cast hn
  set g : ℕ → ∀ k, α k → ℝ := fun _ k a => (e k a - (D k).E (e k)) / (n * σ) with hgdef
  set DG := diagDepGraph (ι := fun _ => κ) (α := fun _ => α) (fun _ => D) g 0 with hDG
  have hdeg : ∀ i, (DG.nbhd i).card ≤ 1 := by
    intro i
    have hsub : DG.nbhd i ⊆ {i} := by
      intro j hj
      rw [Finset.mem_singleton]
      exact (DG.mem_nbhd_iff.mp hj).symm
    calc (DG.nbhd i).card ≤ ({i} : Finset κ).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton i
  have hbound : ∀ i (w : ∀ k, α k), |g 0 i (w i)| ≤ B / (n * σ) := by
    intro i w
    simp only [hgdef, abs_div, abs_of_pos (mul_pos hn' hσ)]
    exact div_le_div_of_nonneg_right (hB i (w i)) (mul_pos hn' hσ).le
  have hmean : ∀ i, ∫ w, g 0 i (w i) ∂(prodDesign D).toMeasure = 0 := by
    intro i
    rw [FiniteDesign.integral_toMeasure, FiniteDesign.E_prod_apply D i (g 0 i)]
    simp only [hgdef, div_eq_mul_inv]
    rw [FiniteDesign.E_mul_const, FiniteDesign.E_sub, FiniteDesign.E_const, sub_self, zero_mul]
  have hET := E_clusterAvg D e
  have hsum : ∀ w, Causalean.Mathlib.Probability.SteinMethod.depSum
      (fun (i : κ) (w : ∀ k, α k) => g 0 i (w i)) w = (T w - P.E T) / σ := by
    intro w
    simp only [Causalean.Mathlib.Probability.SteinMethod.depSum, hgdef]
    rw [hET, ← Finset.sum_div, Finset.sum_sub_distrib]
    simp only [hTdef, clusterAvg, hndef]
    field_simp
  have hvar : ∫ w, (Causalean.Mathlib.Probability.SteinMethod.depSum
      (fun (i : κ) (w : ∀ k, α k) => g 0 i (w i)) w) ^ 2 ∂(prodDesign D).toMeasure = 1 := by
    rw [FiniteDesign.integral_toMeasure]
    simp only [hsum]
    rw [show (fun w => ((T w - P.E T) / σ) ^ 2) =
        fun w => (T w - P.E T) ^ 2 * (1 / σ ^ 2) from funext fun w => by ring,
      FiniteDesign.E_mul_const, hσdef, Real.sq_sqrt hV.le]
    exact mul_one_div_cancel hV.ne'
  have h := Causalean.Mathlib.Probability.SteinMethod.DepGraph.abs_map_depSum_Iic_sub_le DG hdeg
    hbound hmean hvar s
  rw [← stdNormalCDF_eq_measureReal_Iic] at h
  have hconv : ((prodDesign D).toMeasure.map (Causalean.Mathlib.Probability.SteinMethod.depSum
      (fun (i : κ) (w : ∀ k, α k) => g 0 i (w i)))).real (Set.Iic s)
      = P.Pr (fun w => (T w - P.E T) / σ ≤ s) := by
    rw [Measure.real, Measure.map_apply (measurable_of_countable _) measurableSet_Iic,
      FiniteDesign.Pr_eq_measureReal, Measure.real]
    congr 2
    ext w
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq, hsum]
  rw [hconv] at h
  rw [stdNormalCdf_eq]
  unfold rinottErr
  simpa using h

/-- **Finite-`K` Kolmogorov bound under a variance floor.** If, in addition, [`B ≥ 0`](hyp:hB0)
and [`K Var Ŷ ≥ c > 0`](hyp:hc,hfloor), then [for every `s`,
`|Pr[(Ŷ − E Ŷ)/√Var Ŷ ≤ s] − Φ(s)| ≤ rinottErr(1, K, B/√(cK))`](goal), which is `O(1/√K)`. -/
theorem indep_kolmogorov_floor (D : ∀ k, FiniteDesign (α k)) (e : ∀ k, α k → ℝ) (B : ℝ)
    (hB0 : 0 ≤ B) (hB : ∀ k a, |e k a - (D k).E (e k)| ≤ B) (c : ℝ) (hc : 0 < c)
    (hfloor : c ≤ (Fintype.card κ : ℝ) * (prodDesign D).Var (clusterAvg e)) (s : ℝ) :
    |(prodDesign D).Pr (fun w => (clusterAvg e w - (prodDesign D).E (clusterAvg e)) /
        Real.sqrt ((prodDesign D).Var (clusterAvg e)) ≤ s) - stdNormalCdf s|
      ≤ rinottErr 1 (Fintype.card κ) (B / Real.sqrt (c * Fintype.card κ)) := by
  set V := (prodDesign D).Var (clusterAvg e) with hVdef
  have hV0 : 0 ≤ V := (prodDesign D).E_nonneg fun _ => sq_nonneg _
  have hn0 : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  have hnpos : (0 : ℝ) < Fintype.card κ := by
    rcases hn0.lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at hfloor; linarith
  have hVpos : 0 < V := by
    rcases hV0.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hfloor; linarith
  refine (indep_kolmogorov D e B hB hVpos s).trans ?_
  refine rinottErr_mono zero_le_one hn0 (by positivity) ?_
  have hcn : 0 < c * Fintype.card κ := mul_pos hc hnpos
  refine div_le_div_of_nonneg_left hB0 (Real.sqrt_pos.2 hcn) ?_
  rw [show (Fintype.card κ : ℝ) * Real.sqrt V = Real.sqrt ((Fintype.card κ : ℝ) ^ 2 * V) by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn0]]
  refine Real.sqrt_le_sqrt ?_
  nlinarith

end Generic

/-- **The rate vanishes.** For [`B ≥ 0`](hyp:hB0) and [`c > 0`](hyp:hc),
[`rinottErr(1, K, B/√(cK)) → 0` as `K → ∞`](goal). -/
theorem tendsto_rinottErr_one {B c : ℝ} (hB0 : 0 ≤ B) (hc : 0 < c) :
    Tendsto (fun K : ℕ => rinottErr 1 K (B / Real.sqrt (c * K))) atTop (𝓝 0) := by
  have hN : ∀ᶠ K : ℕ in atTop, (0 : ℝ) < K := by
    filter_upwards [eventually_gt_atTop 0] with K hK
    exact_mod_cast hK
  have h := Probability.tendsto_rinottErr (fun _ => 1) (fun K => (K : ℝ)) (fun _ => B)
    (fun _ => zero_le_one) (fun _ => hB0) (fun _ => Nat.cast_nonneg _) hN c hc
    (by simpa using tendsto_const_div_atTop_nhds_zero_nat (B ^ 2))
    (by simpa using tendsto_const_div_atTop_nhds_zero_nat (B ^ 6))
  exact h

/-! ### The IPTW estimator of eq. (16) under independent cluster designs -/

section IPTW

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
  {N M : κ → Type*} [∀ k, Fintype (N k)] [∀ k, DecidableEq (N k)] [∀ k, Fintype (M k)]

/-- The [cluster IPTW estimate](goal) `Ŷ^k = |M^k|⁻¹ ∑_{j ∈ M^k} g_j(A^k) Y_j(A^k)/f_k(A^k)` of
[cluster `k`](hyp:k) at its own treatment vector, with [its design](hyp:D), [interference
sets](hyp:S), [weights](hyp:g) and [outcomes](hyp:Y). With the cluster block mapping
(`T_j = P^k`) and `g` the key-associated weights it is eq. (15). -/
noncomputable def ipwk (D : ∀ k, FiniteDesign (N k → Bool)) (S : ∀ k, M k → Finset (N k))
    (g Y : ∀ k, (j : M k) → Loc (S k) j → ℝ) (k : κ) : (N k → Bool) → ℝ :=
  PSIM.hatY (D k) (S k) (g k) (Y k)

/-- [The population IPTW estimator](goal) `Ŷ = K⁻¹ ∑_k Ŷ^k(A^k)` (eq. (16)). -/
noncomputable def ipwAvg (D : ∀ k, FiniteDesign (N k → Bool)) (S : ∀ k, M k → Finset (N k))
    (g Y : ∀ k, (j : M k) → Loc (S k) j → ℝ) : (∀ k, N k → Bool) → ℝ :=
  clusterAvg (ipwk D S g Y)

/-- [The population target](goal) `K⁻¹ ∑_k barY_k`, with `barY_k = |M^k|⁻¹ ∑_j ∑_v g_j(v) Y_j(v)`
(for the key-associated weights, `K⁻¹ ∑_k Ȳ^k`, eq. (16)'s estimand). -/
noncomputable def ipwTarget (S : ∀ k, M k → Finset (N k))
    (g Y : ∀ k, (j : M k) → Loc (S k) j → ℝ) : ℝ :=
  (∑ k, barY (S k) (g k) (Y k)) / (Fintype.card κ : ℝ)

/-- [Eq. (16) is unbiased for the population target](goal) under [positivity where the weights
are nonzero](hyp:hpos). -/
theorem E_ipwAvg (D : ∀ k, FiniteDesign (N k → Bool)) (S : ∀ k, M k → Finset (N k))
    (g Y : ∀ k, (j : M k) → Loc (S k) j → ℝ) (hpos : ∀ k, Pos (D k) (S k) (g k)) :
    (prodDesign D).E (ipwAvg D S g Y) = ipwTarget S g Y := by
  unfold ipwAvg ipwTarget
  rw [E_clusterAvg]
  congr 1
  exact Finset.sum_congr rfl fun k _ => PSIM.E_hatY (D k) (S k) (g k) (Y k) (hpos k)

omit [Fintype κ] [DecidableEq κ] in
/-- [`|Ŷ^k| ≤ GB/ρ`](goal) when [`|g| ≤ G`](hyp:hg), [`|Y| ≤ B`](hyp:hY) and [the cluster
propensity is at least `ρ > 0`](hyp:hρ,hprop). -/
lemma abs_ipwk_le (D : ∀ k, FiniteDesign (N k → Bool)) (S : ∀ k, M k → Finset (N k))
    (g Y : ∀ k, (j : M k) → Loc (S k) j → ℝ) {G B ρ : ℝ} (hG : 0 ≤ G) (hB : 0 ≤ B)
    (hρ : 0 < ρ) (hg : ∀ k j v, |g k j v| ≤ G) (hY : ∀ k j v, |Y k j v| ≤ B)
    (hprop : ∀ k j v, ρ ≤ pi1 (D k) (S k) j v) (k : κ) (z : N k → Bool) :
    |ipwk D S g Y k z| ≤ G * B / ρ := by
  have hterm : ∀ j, |wt (D k) (S k) (g k) (Y k) j (res (S k) j z)| ≤ G * B / ρ := by
    intro j
    set v := res (S k) j z
    have hp : 0 < pi1 (D k) (S k) j v := lt_of_lt_of_le hρ (hprop k j v)
    unfold wt
    rw [abs_div, abs_mul, abs_of_pos hp]
    calc |g k j v| * |Y k j v| / pi1 (D k) (S k) j v ≤ G * B / pi1 (D k) (S k) j v := by
          gcongr
          · exact hg k j v
          · exact hY k j v
      _ ≤ G * B / ρ := div_le_div_of_nonneg_left (by positivity) hρ (hprop k j v)
  unfold ipwk PSIM.hatY
  rcases Nat.eq_zero_or_pos (Fintype.card (M k)) with h0 | hpos
  · simp only [h0, Nat.cast_zero, div_zero, abs_zero]; positivity
  have hM : (0 : ℝ) < Fintype.card (M k) := by exact_mod_cast hpos
  rw [abs_div, abs_of_pos hM, div_le_iff₀ hM]
  calc |∑ j, wt (D k) (S k) (g k) (Y k) j (res (S k) j z)|
      ≤ ∑ j, |wt (D k) (S k) (g k) (Y k) j (res (S k) j z)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : M k, G * B / ρ := Finset.sum_le_sum fun j _ => hterm j
    _ = G * B / ρ * Fintype.card (M k) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_comm]

omit [Fintype κ] [DecidableEq κ] in
/-- [`|Ŷ^k − E Ŷ^k| ≤ 2GB/ρ`](goal) under the hypotheses of `abs_ipwk_le`. -/
lemma abs_ipwk_sub_le (D : ∀ k, FiniteDesign (N k → Bool)) (S : ∀ k, M k → Finset (N k))
    (g Y : ∀ k, (j : M k) → Loc (S k) j → ℝ) {G B ρ : ℝ} (hG : 0 ≤ G) (hB : 0 ≤ B)
    (hρ : 0 < ρ) (hg : ∀ k j v, |g k j v| ≤ G) (hY : ∀ k j v, |Y k j v| ≤ B)
    (hprop : ∀ k j v, ρ ≤ pi1 (D k) (S k) j v) (k : κ) (z : N k → Bool) :
    |ipwk D S g Y k z - (D k).E (ipwk D S g Y k)| ≤ 2 * (G * B / ρ) := by
  have h1 := abs_ipwk_le D S g Y hG hB hρ hg hY hprop k z
  have h2 := FiniteDesign.abs_E_le (D k) (abs_ipwk_le D S g Y hG hB hρ hg hY hprop k)
  calc _ ≤ |ipwk D S g Y k z| + |(D k).E (ipwk D S g Y k)| := abs_sub _ _
    _ ≤ G * B / ρ + G * B / ρ := add_le_add h1 h2
    _ = 2 * (G * B / ρ) := by ring

/-- **§5.2, design-based asymptotic normality of eq. (16), finite-`K` form.** For [independent
cluster designs](hyp:D) with [a known cluster propensity at least `ρ > 0`](hyp:hρ,hprop),
[weights `|g| ≤ G`](hyp:hg), [outcomes `|Y| ≤ B`](hyp:hY) and [`K Var Ŷ ≥ c > 0`](hyp:hc,hfloor),
[for every `s`,
`|Pr[(Ŷ − K⁻¹ ∑_k barY_k)/√Var Ŷ ≤ s] − Φ(s)| ≤ rinottErr(1, K, (2GB/ρ)/√(cK))`](goal). -/
theorem design_kolmogorov (D : ∀ k, FiniteDesign (N k → Bool)) (S : ∀ k, M k → Finset (N k))
    (g Y : ∀ k, (j : M k) → Loc (S k) j → ℝ) {G B ρ : ℝ} (hG : 0 ≤ G) (hB : 0 ≤ B)
    (hρ : 0 < ρ) (hg : ∀ k j v, |g k j v| ≤ G) (hY : ∀ k j v, |Y k j v| ≤ B)
    (hprop : ∀ k j v, ρ ≤ pi1 (D k) (S k) j v) (c : ℝ) (hc : 0 < c)
    (hfloor : c ≤ (Fintype.card κ : ℝ) * (prodDesign D).Var (ipwAvg D S g Y)) (s : ℝ) :
    |(prodDesign D).Pr (fun w => (ipwAvg D S g Y w - ipwTarget S g Y) /
        Real.sqrt ((prodDesign D).Var (ipwAvg D S g Y)) ≤ s) - stdNormalCdf s|
      ≤ rinottErr 1 (Fintype.card κ) (2 * (G * B / ρ) / Real.sqrt (c * Fintype.card κ)) := by
  have hpos : ∀ k, Pos (D k) (S k) (g k) := fun k j v _ =>
    (lt_of_lt_of_le hρ (hprop k j v)).ne'
  have hA0 : 0 ≤ 2 * (G * B / ρ) := by positivity
  have h := indep_kolmogorov_floor D (ipwk D S g Y) _ hA0
    (abs_ipwk_sub_le D S g Y hG hB hρ hg hY hprop) c hc hfloor s
  rwa [show (prodDesign D).E (clusterAvg (ipwk D S g Y)) = ipwTarget S g Y from
    E_ipwAvg D S g Y hpos] at h

/-- [The key-associated weights are bounded by one](goal) when [the allocation is](hyp:hπ). -/
lemma abs_gKey_le {N M : Type*} [Fintype N] [DecidableEq N] {S : M → Finset N} (π : Alloc S)
    (hπ : ∀ j i a s, |π j i a s| ≤ 1) (key : (j : M) → ↥(S j)) (a : Bool) (j : M)
    (v : Loc S j) : |gKey π key a j v| ≤ 1 := by
  unfold gKey gAt
  split_ifs
  · exact hπ _ _ _ _
  · simp

/-- **§5.2, eq. (16), design-based Kolmogorov bound.** With the key-associated weights of
[allocations bounded by one](hyp:hπ), [outcomes `|Y| ≤ B`](hyp:hY), [a known cluster propensity
at least `ρ > 0`](hyp:hρ,hprop) and [`K Var Ŷ ≥ c > 0`](hyp:hc,hfloor), [for every `s`,
`|Pr[(Ŷ(A_{i*} = a; α) − K⁻¹ ∑_k Ȳ^k)/√Var ≤ s] − Φ(s)| ≤ rinottErr(1, K, (2B/ρ)/√(cK))`](goal),
where `Ȳ^k = |M^k|⁻¹ ∑_j Ȳ_j(A_{i*} = a, α)` (eq. (10)). -/
theorem ipwAvg_kolmogorov_le (D : ∀ k, FiniteDesign (N k → Bool))
    (S : ∀ k, M k → Finset (N k)) (π : ∀ k, Alloc (S k)) (hπ : ∀ k j i b s, |π k j i b s| ≤ 1)
    (key : ∀ k, (j : M k) → ↥(S k j)) (Y : ∀ k, (j : M k) → Loc (S k) j → ℝ) (a : Bool)
    {B ρ : ℝ} (hB : 0 ≤ B) (hρ : 0 < ρ) (hY : ∀ k j v, |Y k j v| ≤ B)
    (hprop : ∀ k j v, ρ ≤ pi1 (D k) (S k) j v) (c : ℝ) (hc : 0 < c)
    (hfloor : c ≤ (Fintype.card κ : ℝ) *
      (prodDesign D).Var (ipwAvg D S (fun k => gKey (π k) (key k) a) Y)) (s : ℝ) :
    |(prodDesign D).Pr (fun w => (ipwAvg D S (fun k => gKey (π k) (key k) a) Y w
        - (∑ k, (∑ j, Yi (Y k) (π k) j (key k j) a) / (Fintype.card (M k) : ℝ))
          / (Fintype.card κ : ℝ)) /
        Real.sqrt ((prodDesign D).Var (ipwAvg D S (fun k => gKey (π k) (key k) a) Y)) ≤ s)
        - stdNormalCdf s|
      ≤ rinottErr 1 (Fintype.card κ) (2 * (1 * B / ρ) / Real.sqrt (c * Fintype.card κ)) := by
  have h := design_kolmogorov D S (fun k => gKey (π k) (key k) a) Y zero_le_one hB hρ
    (fun k j v => abs_gKey_le (π k) (hπ k) (key k) a j v) hY hprop c hc hfloor s
  have ht : ipwTarget S (fun k => gKey (π k) (key k) a) Y
      = (∑ k, (∑ j, Yi (Y k) (π k) j (key k j) a) / (Fintype.card (M k) : ℝ))
          / (Fintype.card κ : ℝ) := by
    unfold ipwTarget
    congr 1
    exact Finset.sum_congr rfl fun k _ => barY_gKey (Y k) (π k) (key k) a
  rwa [ht] at h

/-- **§5.2, the direct-effect contrast of eq. (13), design-based Kolmogorov bound.** For
`Ŷ(A_{i*} = 1; α) − Ŷ(A_{i*} = 0; α)` (the weights `g^1 − g^0`; `g^1` and `g^0` have disjoint
supports, the key unit's treatment being `1` or `0`, so `|g^1 − g^0| ≤ 1`), under the hypotheses of
`ipwAvg_kolmogorov_le`, [for every `s`,
`|Pr[(D̂E − DE^*(α))/√Var ≤ s] − Φ(s)| ≤ rinottErr(1, K, (2B/ρ)/√(cK))`](goal), with `DE^*(α)`
eq. (13)'s `K⁻¹ ∑_k DE^{k*}(α)`. -/
theorem ipwAvgDE_kolmogorov_le (D : ∀ k, FiniteDesign (N k → Bool))
    (S : ∀ k, M k → Finset (N k)) (π : ∀ k, Alloc (S k)) (hπ : ∀ k j i b s, |π k j i b s| ≤ 1)
    (key : ∀ k, (j : M k) → ↥(S k j)) (Y : ∀ k, (j : M k) → Loc (S k) j → ℝ)
    {B ρ : ℝ} (hB : 0 ≤ B) (hρ : 0 < ρ) (hY : ∀ k j v, |Y k j v| ≤ B)
    (hprop : ∀ k j v, ρ ≤ pi1 (D k) (S k) j v) (c : ℝ) (hc : 0 < c)
    (hfloor : c ≤ (Fintype.card κ : ℝ) * (prodDesign D).Var
      (ipwAvg D S (fun k j v => gKey (π k) (key k) true j v - gKey (π k) (key k) false j v) Y))
    (s : ℝ) :
    |(prodDesign D).Pr (fun w =>
        (ipwAvg D S (fun k j v => gKey (π k) (key k) true j v - gKey (π k) (key k) false j v) Y w
          - (∑ k, (∑ j, DEij (Y k) (π k) j (key k j)) / (Fintype.card (M k) : ℝ))
            / (Fintype.card κ : ℝ)) /
        Real.sqrt ((prodDesign D).Var (ipwAvg D S
          (fun k j v => gKey (π k) (key k) true j v - gKey (π k) (key k) false j v) Y)) ≤ s)
        - stdNormalCdf s|
      ≤ rinottErr 1 (Fintype.card κ) (2 * (1 * B / ρ) / Real.sqrt (c * Fintype.card κ)) := by
  have hg : ∀ k j v, |gKey (π k) (key k) true j v - gKey (π k) (key k) false j v| ≤ 1 :=
    fun k j v => by
      by_cases hv : v (key k j) = true
      · have h0 : gKey (π k) (key k) false j v = 0 := by simp [gKey, gAt, hv]
        rw [h0, sub_zero]
        exact abs_gKey_le (π k) (hπ k) (key k) true j v
      · have h1 : gKey (π k) (key k) true j v = 0 := by simp [gKey, gAt, hv]
        rw [h1, zero_sub, abs_neg]
        exact abs_gKey_le (π k) (hπ k) (key k) false j v
  have h := design_kolmogorov D S _ Y zero_le_one hB hρ hg hY hprop c hc hfloor s
  have ht : ipwTarget S (fun k j v => gKey (π k) (key k) true j v
        - gKey (π k) (key k) false j v) Y
      = (∑ k, (∑ j, DEij (Y k) (π k) j (key k j)) / (Fintype.card (M k) : ℝ))
          / (Fintype.card κ : ℝ) := by
    unfold ipwTarget
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold barY DEij
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← sum_gAt_Y (Y k) (π k) true j (key k j), ← sum_gAt_Y (Y k) (π k) false j (key k j),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [gKey]
    ring
  rwa [ht] at h

end IPTW

/-! ### The CLT corollary, uniform over populations -/

/-- **§5.2, design-based CLT for eq. (16).** Fix [an outcome bound `B ≥ 0`](hyp:hB0), [a
propensity floor `ρ > 0`](hyp:hρ) and [a variance floor `c > 0`](hyp:hc). [For every `ε > 0` there
is `K₀` such that, for every population of `K ≥ K₀` clusters with independent cluster designs,
allocations bounded by one, `|Y| ≤ B`, cluster propensity at least `ρ` and `Var Ŷ ≥ c/K`, the
Kolmogorov distance between the standardized eq. (16) and `N(0, 1)` is at most `ε`](goal). -/
theorem design_clt {B ρ c : ℝ} (hB0 : 0 ≤ B) (hρ : 0 < ρ) (hc : 0 < c) {ε : ℝ} (hε : 0 < ε) :
    ∃ K₀ : ℕ, ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (N M : κ → Type)
      [∀ k, Fintype (N k)] [∀ k, DecidableEq (N k)] [∀ k, Fintype (M k)]
      (D : ∀ k, FiniteDesign (N k → Bool)) (S : ∀ k, M k → Finset (N k))
      (π : ∀ k, Alloc (S k)) (key : ∀ k, (j : M k) → ↥(S k j))
      (Y : ∀ k, (j : M k) → Loc (S k) j → ℝ) (a : Bool),
      K₀ ≤ Fintype.card κ → (∀ k j i b s, |π k j i b s| ≤ 1) → (∀ k j v, |Y k j v| ≤ B) →
      (∀ k j v, ρ ≤ pi1 (D k) (S k) j v) →
      c ≤ (Fintype.card κ : ℝ) *
        (prodDesign D).Var (ipwAvg D S (fun k => gKey (π k) (key k) a) Y) →
      ∀ s, |(prodDesign D).Pr (fun w => (ipwAvg D S (fun k => gKey (π k) (key k) a) Y w
          - (∑ k, (∑ j, Yi (Y k) (π k) j (key k j) a) / (Fintype.card (M k) : ℝ))
            / (Fintype.card κ : ℝ)) /
          Real.sqrt ((prodDesign D).Var (ipwAvg D S (fun k => gKey (π k) (key k) a) Y)) ≤ s)
          - stdNormalCdf s| ≤ ε := by
  have hA : 0 ≤ 2 * (1 * B / ρ) := by positivity
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1
    ((tendsto_rinottErr_one hA hc).eventually (ge_mem_nhds hε))
  refine ⟨K₀, fun κ _ _ N M _ _ _ D S π key Y a hK hπ hY hprop hfloor s => ?_⟩
  exact (ipwAvg_kolmogorov_le D S π hπ key Y a hB0 hρ hY hprop c hc hfloor s).trans
    (hK₀ _ hK)

end ZP
end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.ZP

@[deprecated (since := "2026-12-13")] alias sec_5_2_design_kolmogorov := ipwAvg_kolmogorov_le
@[deprecated (since := "2026-12-13")] alias sec_5_2_design_DE_kolmogorov := ipwAvgDE_kolmogorov_le

end ExperimentLib.ZP
