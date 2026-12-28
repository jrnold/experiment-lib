module

public import ExperimentLib.Papers.PougetAbadieEtAl.Setting

/-!
# The exact variance of `Δ` and the variance estimator (Theorems 1 to 3)

Under no interference, the exact variance of `Δ = τ̂_cr - τ̂_cbr` under the hierarchical design,
and the exact expectation of the paper's variance estimator `σ̂²` (equation (2)). With `k` the
cluster size, `N = Mk`, `n₁ = m₁k`, `m₂ = M - m₁` and

    a = n₁(N-1)/((n₁-1)N),   b = m₂/(N(n₁-1)),   E_W(S_{cr}(y)) = a S(y) - b S⁺(y),

the variance is

    var(Δ) = E_W S_{cr}(y1)/n₁t + E_W S_{cr}(y0)/n₁c - E_W S_{cr}(y1-y0)/n₁
             + k⁻² (S⁺(y1)/m₂t + S⁺(y0)/m₂c - S⁺_tc/m₂) + M/(n₁n₂) S⁺_tc.

The paper's Theorem 1 writes `E_W S_{cr}(y)` with `(M-1)/M` for `(N-1)/N` and claims the
remainder is `O(M²σ²_cr/(n₁N²))`; its Theorem 2 claims `E(σ̂²) ≥ var(Δ)`, but

    E(σ̂²) - var(Δ) = E_W S_{cr}(y1-y0)/n₁ - M S⁺_tc/(N n₁),

which is negative when the effect is constant within clusters and varies across them (clusters of
at least two units; for singleton clusters the gap is zero).

## Main definitions

* `armVarExp`: the expected cr-arm sample variance `a S(y) - b S⁺(y)`.
* `sigmaHat`: the paper's variance estimator (2); `sigmaHatRepaired`: a conservative repair.

## Main results

* `var_delta_eq`: the exact variance of `Δ` (Theorem 1, corrected).
* `expect_sigmaHat`, `expect_sigmaHat_sub_var`: the expectation of `σ̂²` and its exact gap to
  `var(Δ)` (Theorem 2).
* `expect_sigmaHat_eq_var_of_constant`: equality for a constant effect (Theorem 2, second claim).
* `expect_sigmaHatRepaired_ge_var`: the repaired estimator is conservative.
* `var_delta_fisher`: the variance under Fisher's null (Theorem 3, corrected).

## References

* [pougetabadie2019]
-/

@[expose] public section

open scoped BigOperators
open Finset ExperimentLib.Statistics.DesignBased

namespace ExperimentLib.PougetAbadieEtAl

variable {C : Type*} [Fintype C] [DecidableEq C] {k : ℕ}

/-- The [expected sample variance of `y` over the cr arm](goal),
`n₁(N-1)/((n₁-1)N) · S(y) - m₂/(N(n₁-1)) · S⁺(y)` (`subsetAvg_popVar_clusterUnits`). -/
noncomputable def armVarExp (k m1 : ℕ) (y : C × Fin k → ℝ) : ℝ :=
  ((m1 * k : ℝ) * ((Fintype.card C * k : ℝ) - 1) /
      (((m1 * k : ℝ) - 1) * (Fintype.card C * k : ℝ))) * popVar univ y -
    (((Fintype.card C : ℝ) - m1) / ((Fintype.card C * k : ℝ) * ((m1 * k : ℝ) - 1))) *
      popVar univ (clusterTotal y)

theorem expect_popVar_cr {m1 n1t m2t : ℕ} (h : Sizes C k m1 n1t m2t) (y : C × Fin k → ℝ) :
    subsetAvg univ m1 (fun ω => popVar (crUnits k ω) y) = armVarExp k m1 y :=
  subsetAvg_popVar_clusterUnits h.m1_le h.M_two h.n1_two y

theorem expect_popVar_cbr {m1 n1t m2t : ℕ} (h : Sizes C k m1 n1t m2t) (f : C → ℝ) :
    subsetAvg univ m1 (fun ω => popVar (cbrClusters ω) f) = popVar univ f := by
  unfold cbrClusters
  rw [subsetAvg_compl h.card_univ_ge (fun B => popVar B f)]
  exact subsetAvg_popVar (by rw [card_univ]; have := h.m2_two; omega) (Nat.sub_le _ _) f

/-- The [variance of `Δ` given the arms `ω`](goal): Neyman's variance in each arm. -/
noncomputable def innerVar (k m1 n1t m2t : ℕ) (y1 y0 : C × Fin k → ℝ) (ω : Finset C) : ℝ :=
  popVar (crUnits k ω) y1 / n1t + popVar (crUnits k ω) y0 / ((m1 : ℝ) * k - n1t) -
    popVar (crUnits k ω) (fun i => y1 i - y0 i) / ((m1 : ℝ) * k) +
    ((k : ℝ) ^ 2)⁻¹ * (popVar (cbrClusters ω) (clusterTotal y1) / m2t +
      popVar (cbrClusters ω) (clusterTotal y0) / ((Fintype.card C : ℝ) - m1 - m2t) -
      popVar (cbrClusters ω) (tauPlus y1 y0) / ((Fintype.card C : ℝ) - m1))

theorem inner_var_delta {m1 n1t m2t : ℕ} (h : Sizes C k m1 n1t m2t) (y1 y0 : C × Fin k → ℝ)
    {ω : Finset C} (hω : ω ∈ powersetCard m1 (univ : Finset C)) :
    subsetAvg (crUnits k ω) n1t (fun A => subsetAvg (cbrClusters ω) m2t (fun B =>
      (delta n1t m2t y1 y0 ω A B - condMean k m1 y1 y0 ω) ^ 2)) =
      innerVar k m1 n1t m2t y1 y0 ω := by
  have hcr := card_crUnits (k := k) hω
  have hcbr := card_cbrClusters hω
  have hr : n1t ≤ (crUnits k ω).card := by rw [hcr]; exact h.n1t_lt.le
  have hq : m2t ≤ (cbrClusters ω).card := by rw [hcbr]; exact h.m2t_lt.le
  have hm : condMean k m1 y1 y0 ω = subsetAvg (crUnits k ω) n1t (tauCr n1t y1 y0 ω) +
      subsetAvg (cbrClusters ω) m2t (fun B => -tauCbr m2t y1 y0 ω B) := by
    rw [← inner_mean_delta h y1 y0 hω, ← nested_mean_add hr hq]
    unfold delta
    simp_rw [sub_eq_add_neg]
  rw [hm]
  have hv := subsetAvg_subsetAvg_var_add hr hq (tauCr n1t y1 y0 ω)
    (fun B => -tauCbr m2t y1 y0 ω B)
  unfold delta
  simp_rw [sub_eq_add_neg (tauCr n1t y1 y0 ω _) (tauCbr m2t y1 y0 ω _)]
  rw [hv, subsetVar_neg]
  unfold tauCr tauCbr
  rw [subsetVar_dimOn h.n1t_pos (by rw [hcr]; exact h.n1t_lt), subsetVar_const_mul,
    subsetVar_dimOn h.m2t_pos (by rw [hcbr]; exact h.m2t_lt), hcr, hcbr,
    Nat.cast_sub h.m1_le]
  unfold innerVar tauPlus
  push_cast
  ring

/-- The [mean square of the conditional mean of `Δ`](goal) is `M/(n₁n₂) S⁺_tc`. -/
theorem expect_condMean_sq {m1 n1t m2t : ℕ} (h : Sizes C k m1 n1t m2t) (y1 y0 : C × Fin k → ℝ) :
    subsetAvg univ m1 (fun ω => condMean k m1 y1 y0 ω ^ 2) =
      (Fintype.card C : ℝ) / (((m1 : ℝ) * k) * (((Fintype.card C : ℝ) - m1) * k)) *
        popVar univ (tauPlus y1 y0) := by
  have h0 : subsetAvg univ m1 (condMean k m1 y1 y0) = 0 := by
    rw [← hierE_delta h y1 y0]
    unfold hierE
    exact (subsetAvg_congr _ _ fun ω hω => inner_mean_delta h y1 y0 hω).symm
  have hv := subsetVar_eq h.card_univ_ge (condMean k m1 y1 y0)
  rw [h0] at hv
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at hv
  rw [← hv]
  have hM : (2 : ℝ) ≤ Fintype.card C := by exact_mod_cast h.M_two
  have hm : (1 : ℝ) ≤ m1 := by exact_mod_cast h.m1_pos
  have hmM : (m1 : ℝ) + 2 ≤ Fintype.card C := by exact_mod_cast h.m2_two
  have hk : (0 : ℝ) < k := by exact_mod_cast h.k_pos
  have h3 : (Fintype.card C : ℝ) ≠ 0 := by linarith
  set coef : ℝ := ((m1 : ℝ) * k)⁻¹ + (((Fintype.card C : ℝ) - m1) * k)⁻¹
  rw [subsetVar_congr (G := fun ω => coef * ∑ c ∈ ω, tauPlus y1 y0 c +
      -((∑ c, tauPlus y1 y0 c) / (((Fintype.card C : ℝ) - m1) * k))) (fun ω _ => by
      unfold condMean cbrClusters
      rw [sum_sdiff_eq_sub (subset_univ ω)]
      ring),
    subsetVar_add_const h.card_univ_ge, subsetVar_const_mul,
    subsetVar_sum_mem (by rw [card_univ]; exact h.M_two) h.card_univ_ge, card_univ]
  have h1 : (Fintype.card C : ℝ) - m1 ≠ 0 := by linarith
  have h2 : (m1 : ℝ) ≠ 0 := by linarith
  have h4 : (k : ℝ) ≠ 0 := hk.ne'
  simp only [coef]
  field_simp
  ring

/-- **Theorem 1, the exact variance.** Under no interference, with `M` clusters of `k` units
and [nondegenerate arms](hyp:h), [`var(Δ)` equals](goal)

    E_W S_{cr}(y1)/n₁t + E_W S_{cr}(y0)/n₁c - E_W S_{cr}(y1 - y0)/n₁
      + k⁻² (S⁺(y1)/m₂t + S⁺(y0)/m₂c - S⁺_tc/m₂) + M/(n₁n₂) S⁺_tc,

with `E_W S_{cr}(y) = armVarExp k m₁ y`. -/
theorem var_delta_eq {m1 n1t m2t : ℕ} (h : Sizes C k m1 n1t m2t) (y1 y0 : C × Fin k → ℝ) :
    hierVar k m1 n1t m2t (delta n1t m2t y1 y0) =
      armVarExp k m1 y1 / n1t + armVarExp k m1 y0 / ((m1 : ℝ) * k - n1t) -
        armVarExp k m1 (fun i => y1 i - y0 i) / ((m1 : ℝ) * k) +
      ((k : ℝ) ^ 2)⁻¹ * (popVar univ (clusterTotal y1) / m2t +
        popVar univ (clusterTotal y0) / ((Fintype.card C : ℝ) - m1 - m2t) -
        popVar univ (tauPlus y1 y0) / ((Fintype.card C : ℝ) - m1)) +
      (Fintype.card C : ℝ) / (((m1 : ℝ) * k) * (((Fintype.card C : ℝ) - m1) * k)) *
        popVar univ (tauPlus y1 y0) := by
  rw [hierVar_eq_total h, subsetAvg_congr _ _
    (G := fun ω => innerVar k m1 n1t m2t y1 y0 ω + condMean k m1 y1 y0 ω ^ 2) (fun ω hω => by
      rw [inner_mean_delta h y1 y0 hω, hierE_delta h, sub_zero, inner_var_delta h y1 y0 hω]),
    subsetAvg_add, expect_condMean_sq h]
  unfold innerVar
  simp only [subsetAvg_add, subsetAvg_sub, subsetAvg_div_const, subsetAvg_const_mul,
    expect_popVar_cr h, expect_popVar_cbr h]

/-! ### The variance estimator (Theorem 2) -/

/-- The paper's [variance estimator (2)](goal):
`σ̂² = Ŝ_{cr,t}/n_{cr,t} + Ŝ_{cr,c}/n_{cr,c} + (m_cbr/n_cbr)² (Ŝ⁺_{cbr,t}/m_{cbr,t} +
Ŝ⁺_{cbr,c}/m_{cbr,c})`, with sample variances (divisor `size - 1`) of the observed outcomes in
each bucket; `m_cbr/n_cbr = 1/k`. -/
noncomputable def sigmaHat (n1t m2t : ℕ) (y1 y0 : C × Fin k → ℝ) (ω : Finset C)
    (A : Finset (C × Fin k)) (B : Finset C) : ℝ :=
  popVar A y1 / n1t + popVar (crUnits k ω \ A) y0 / (((crUnits k ω).card : ℝ) - n1t) +
    ((k : ℝ) ^ 2)⁻¹ * (popVar B (clusterTotal y1) / m2t +
      popVar (cbrClusters ω \ B) (clusterTotal y0) / (((cbrClusters ω).card : ℝ) - m2t))

/-- [Sample sizes at least two in every bucket](goal), so that every sample variance in `σ̂²`
has a positive divisor. -/
structure SizesTwo (C : Type*) [Fintype C] (k m1 n1t m2t : ℕ) : Prop extends
    Sizes C k m1 n1t m2t where
  n1t_two : 2 ≤ n1t
  n1c_two : n1t + 2 ≤ m1 * k
  m2t_two : 2 ≤ m2t
  m2c_two : m2t + 2 ≤ Fintype.card C - m1

/-- The [expectation of `σ̂²`](goal):
`E_W S_{cr}(y1)/n₁t + E_W S_{cr}(y0)/n₁c + k⁻² (S⁺(y1)/m₂t + S⁺(y0)/m₂c)`. -/
theorem expect_sigmaHat {m1 n1t m2t : ℕ} (h : SizesTwo C k m1 n1t m2t)
    (y1 y0 : C × Fin k → ℝ) :
    hierE k m1 n1t m2t (sigmaHat n1t m2t y1 y0) =
      armVarExp k m1 y1 / n1t + armVarExp k m1 y0 / ((m1 : ℝ) * k - n1t) +
      ((k : ℝ) ^ 2)⁻¹ * (popVar univ (clusterTotal y1) / m2t +
        popVar univ (clusterTotal y0) / ((Fintype.card C : ℝ) - m1 - m2t)) := by
  unfold hierE
  rw [subsetAvg_congr _ _ (G := fun ω =>
      popVar (crUnits k ω) y1 / n1t + popVar (crUnits k ω) y0 / ((m1 : ℝ) * k - n1t) +
      ((k : ℝ) ^ 2)⁻¹ * (popVar (cbrClusters ω) (clusterTotal y1) / m2t +
        popVar (cbrClusters ω) (clusterTotal y0) / ((Fintype.card C : ℝ) - m1 - m2t)))
    (fun ω hω => by
      have hcr := card_crUnits (k := k) hω
      have hcbr := card_cbrClusters hω
      have hr : n1t ≤ (crUnits k ω).card := by rw [hcr]; exact h.n1t_lt.le
      have hq : m2t ≤ (cbrClusters ω).card := by rw [hcbr]; exact h.m2t_lt.le
      unfold sigmaHat
      have hB : ∀ A, subsetAvg (cbrClusters ω) m2t (fun B =>
          popVar A y1 / n1t + popVar (crUnits k ω \ A) y0 / (((crUnits k ω).card : ℝ) - n1t) +
          ((k : ℝ) ^ 2)⁻¹ * (popVar B (clusterTotal y1) / m2t +
            popVar (cbrClusters ω \ B) (clusterTotal y0) /
              (((cbrClusters ω).card : ℝ) - m2t))) =
          popVar A y1 / n1t + popVar (crUnits k ω \ A) y0 / (((crUnits k ω).card : ℝ) - n1t) +
          ((k : ℝ) ^ 2)⁻¹ * (popVar (cbrClusters ω) (clusterTotal y1) / m2t +
            popVar (cbrClusters ω) (clusterTotal y0) / ((Fintype.card C : ℝ) - m1 - m2t)) := by
        intro A
        rw [subsetAvg_add, subsetAvg_const hq, subsetAvg_const_mul, subsetAvg_add,
          subsetAvg_div_const, subsetAvg_div_const, subsetAvg_popVar h.m2t_two hq,
          subsetAvg_compl hq (fun B => popVar B (clusterTotal y0)),
          subsetAvg_popVar (by rw [hcbr]; have := h.m2c_two; omega) (Nat.sub_le _ _), hcbr,
          Nat.cast_sub h.m1_le]
      simp_rw [hB]
      rw [subsetAvg_add, subsetAvg_const hr, subsetAvg_add, subsetAvg_div_const,
        subsetAvg_div_const, subsetAvg_popVar h.n1t_two hr,
        subsetAvg_compl hr (fun A => popVar A y0),
        subsetAvg_popVar (by rw [hcr]; have := h.n1c_two; omega) (Nat.sub_le _ _), hcr]
      push_cast
      ring)]
  simp only [subsetAvg_add, subsetAvg_div_const, subsetAvg_const_mul,
    expect_popVar_cr h.toSizes, expect_popVar_cbr h.toSizes]

/-- **Theorem 2, the exact gap.** Under no interference, [`E(σ̂²) - var(Δ) =
E_W S_{cr}(y1 - y0)/n₁ - M S⁺_tc/(N n₁)`](goal). The paper's proof treats the coefficient of
`S⁺_tc` as negative; the second term shows it is not. -/
theorem expect_sigmaHat_sub_var {m1 n1t m2t : ℕ} (h : SizesTwo C k m1 n1t m2t)
    (y1 y0 : C × Fin k → ℝ) :
    hierE k m1 n1t m2t (sigmaHat n1t m2t y1 y0) - hierVar k m1 n1t m2t (delta n1t m2t y1 y0) =
      armVarExp k m1 (fun i => y1 i - y0 i) / ((m1 : ℝ) * k) -
        (Fintype.card C : ℝ) / ((Fintype.card C : ℝ) * k * ((m1 : ℝ) * k)) *
          popVar univ (tauPlus y1 y0) := by
  rw [expect_sigmaHat h, var_delta_eq h.toSizes]
  have hmM : (m1 : ℝ) + 2 ≤ Fintype.card C := by exact_mod_cast h.m2_two
  have hm : (1 : ℝ) ≤ m1 := by exact_mod_cast h.m1_pos
  have hk : (0 : ℝ) < k := by exact_mod_cast h.toSizes.k_pos
  have h1 : (Fintype.card C : ℝ) - m1 ≠ 0 := by linarith
  have h2 : (m1 : ℝ) ≠ 0 := by linarith
  have h3 : (Fintype.card C : ℝ) ≠ 0 := by linarith
  field_simp
  ring

/-- **Theorem 2, second claim.** For a [constant effect `y1 = y0 + τ`](hyp:hc),
[`E(σ̂²) = var(Δ)`](goal). -/
theorem expect_sigmaHat_eq_var_of_constant {m1 n1t m2t : ℕ} (h : SizesTwo C k m1 n1t m2t)
    (y0 : C × Fin k → ℝ) (τ : ℝ) :
    hierE k m1 n1t m2t (sigmaHat n1t m2t (fun i => y0 i + τ) y0) =
      hierVar k m1 n1t m2t (delta n1t m2t (fun i => y0 i + τ) y0) := by
  rw [← sub_eq_zero, expect_sigmaHat_sub_var h]
  have e1 : (fun i : C × Fin k => y0 i + τ - y0 i) = fun _ => τ := funext fun i => by ring
  have e2 : tauPlus (fun i : C × Fin k => y0 i + τ) y0 = fun _ => (k : ℝ) * τ := by
    funext c; unfold tauPlus clusterTotal
    rw [← sum_sub_distrib]; simp
  have e3 : clusterTotal (fun _ : C × Fin k => τ) = fun _ => (k : ℝ) * τ := by
    funext c; unfold clusterTotal; simp
  unfold armVarExp
  rw [e1, e2, e3, popVar_const, popVar_const]
  ring

/-- A [repaired variance estimator](goal):
`σ̃² = σ̂² + 2M/(N n₁) (Ŝ⁺_{cbr,t} + Ŝ⁺_{cbr,c})`, using `S⁺_tc ≤ 2(S⁺_t + S⁺_c)`. -/
noncomputable def sigmaHatRepaired (m1 n1t m2t : ℕ) (y1 y0 : C × Fin k → ℝ) (ω : Finset C)
    (A : Finset (C × Fin k)) (B : Finset C) : ℝ :=
  sigmaHat n1t m2t y1 y0 ω A B +
    2 * (Fintype.card C : ℝ) / ((Fintype.card C : ℝ) * k * ((m1 : ℝ) * k)) *
      (popVar B (clusterTotal y1) + popVar (cbrClusters ω \ B) (clusterTotal y0))

/-- **Theorem 2, repaired.** Under no interference, [the repaired estimator is conservative in
expectation](goal): `E(σ̃²) ≥ var(Δ)`. -/
theorem expect_sigmaHatRepaired_ge_var {m1 n1t m2t : ℕ} (h : SizesTwo C k m1 n1t m2t)
    (y1 y0 : C × Fin k → ℝ) :
    hierVar k m1 n1t m2t (delta n1t m2t y1 y0) ≤
      hierE k m1 n1t m2t (sigmaHatRepaired m1 n1t m2t y1 y0) := by
  have hadd : hierE k m1 n1t m2t (sigmaHatRepaired m1 n1t m2t y1 y0) =
      hierE k m1 n1t m2t (sigmaHat n1t m2t y1 y0) +
        2 * (Fintype.card C : ℝ) / ((Fintype.card C : ℝ) * k * ((m1 : ℝ) * k)) *
          (popVar univ (clusterTotal y1) + popVar univ (clusterTotal y0)) := by
    have hextra : subsetAvg univ m1 (fun ω => subsetAvg (crUnits k ω) n1t (fun _ =>
        subsetAvg (cbrClusters ω) m2t (fun B =>
          popVar B (clusterTotal y1) + popVar (cbrClusters ω \ B) (clusterTotal y0)))) =
        popVar univ (clusterTotal y1) + popVar univ (clusterTotal y0) := by
      rw [subsetAvg_congr _ _ (G := fun ω =>
          popVar (cbrClusters ω) (clusterTotal y1) + popVar (cbrClusters ω) (clusterTotal y0))
        (fun ω hω => by
          have hcr := card_crUnits (k := k) hω
          have hcbr := card_cbrClusters hω
          have hr : n1t ≤ (crUnits k ω).card := by rw [hcr]; exact h.n1t_lt.le
          have hq : m2t ≤ (cbrClusters ω).card := by rw [hcbr]; exact h.m2t_lt.le
          rw [subsetAvg_add, subsetAvg_popVar h.m2t_two hq,
            subsetAvg_compl hq (fun B => popVar B (clusterTotal y0)),
            subsetAvg_popVar (by rw [hcbr]; have := h.m2c_two; omega) (Nat.sub_le _ _),
            subsetAvg_const hr])]
      rw [subsetAvg_add, expect_popVar_cbr h.toSizes, expect_popVar_cbr h.toSizes]
    rw [← hextra]
    unfold hierE sigmaHatRepaired
    rw [← subsetAvg_const_mul, ← subsetAvg_add]
    refine subsetAvg_congr _ _ fun ω hω => ?_
    have hcr := card_crUnits (k := k) hω
    have hcbr := card_cbrClusters hω
    have hr : n1t ≤ (crUnits k ω).card := by rw [hcr]; exact h.n1t_lt.le
    rw [← subsetAvg_const_mul, ← subsetAvg_add]
    refine subsetAvg_congr _ _ fun A _ => ?_
    rw [← subsetAvg_const_mul, ← subsetAvg_add]
  rw [hadd]
  have hgap := expect_sigmaHat_sub_var h y1 y0
  have hcr0 : 0 ≤ armVarExp k m1 (fun i => y1 i - y0 i) := by
    rw [← expect_popVar_cr h.toSizes]
    exact subsetAvg_nonneg fun ω hω => popVar_nonneg _ (by
      rw [card_crUnits hω]; have := h.toSizes.n1_two; omega)
  have hsub : popVar univ (tauPlus y1 y0) ≤
      2 * popVar univ (clusterTotal y1) + 2 * popVar univ (clusterTotal y0) :=
    popVar_sub_le (by rw [card_univ]; have := h.toSizes.M_two; omega) _ _
  have hm : (1 : ℝ) ≤ m1 := by exact_mod_cast h.m1_pos
  have hk : (0 : ℝ) < k := by exact_mod_cast h.toSizes.k_pos
  have hM : (0 : ℝ) < Fintype.card C := by
    have : (2 : ℝ) ≤ Fintype.card C := by exact_mod_cast h.toSizes.M_two
    linarith
  have hc : 0 < (Fintype.card C : ℝ) / ((Fintype.card C : ℝ) * k * ((m1 : ℝ) * k)) := by
    positivity
  have hn : 0 < (m1 : ℝ) * k := by positivity
  have hd : 0 ≤ armVarExp k m1 (fun i => y1 i - y0 i) / ((m1 : ℝ) * k) := div_nonneg hcr0 hn.le
  rw [mul_div_assoc] at *
  nlinarith [mul_le_mul_of_nonneg_left hsub hc.le]

/-! ### Fisher's null (Theorem 3) -/

/-- **Theorem 3, corrected.** Under Fisher's null `y1 = y0 = y`, [`var(Δ) =
n₁/(n₁t n₁c) · E_W S_{cr}(y) + k⁻² m₂/(m₂t m₂c) · S⁺(y)`](goal). -/
theorem var_delta_fisher {m1 n1t m2t : ℕ} (h : Sizes C k m1 n1t m2t) (y : C × Fin k → ℝ) :
    hierVar k m1 n1t m2t (delta n1t m2t y y) =
      (m1 : ℝ) * k / (n1t * ((m1 : ℝ) * k - n1t)) * armVarExp k m1 y +
        ((k : ℝ) ^ 2)⁻¹ * (((Fintype.card C : ℝ) - m1) /
          (m2t * ((Fintype.card C : ℝ) - m1 - m2t))) * popVar univ (clusterTotal y) := by
  rw [var_delta_eq h]
  have e1 : (fun i : C × Fin k => y i - y i) = fun _ => 0 := funext fun i => sub_self _
  have e2 : tauPlus y y = fun _ => 0 := funext fun c => sub_self _
  have e3 : clusterTotal (fun _ : C × Fin k => (0 : ℝ)) = fun _ => 0 := by
    funext c; unfold clusterTotal; simp
  have hz : armVarExp k m1 (fun i : C × Fin k => y i - y i) = 0 := by
    unfold armVarExp; rw [e1, e3, popVar_const, popVar_const]; ring
  rw [hz, e2, popVar_const]
  have hn1t : (0 : ℝ) < n1t := by exact_mod_cast h.n1t_pos
  have hn1c : (n1t : ℝ) < m1 * k := by exact_mod_cast h.n1t_lt
  have hm2t : (0 : ℝ) < m2t := by exact_mod_cast h.m2t_pos
  have hm2c : (m2t : ℝ) < Fintype.card C - m1 := by
    have := h.m2t_lt
    rw [← Nat.cast_sub h.m1_le]; exact_mod_cast this
  have h1 : (m1 : ℝ) * k - n1t ≠ 0 := by linarith
  have h2 : (Fintype.card C : ℝ) - m1 - m2t ≠ 0 := by linarith
  have hk : (k : ℝ) ≠ 0 := by have := h.k_pos; positivity
  field_simp
  ring

end ExperimentLib.PougetAbadieEtAl
