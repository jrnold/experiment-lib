module

public import ExperimentLib.Papers.PougetAbadieEtAl.Linear
public import ExperimentLib.Papers.PougetAbadieEtAl.Variance
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Counterexamples to Theorems 1 to 4 of Pouget-Abadie et al. (2019)

Exact instances, evaluated from the closed forms in `Variance.lean` and `Linear.lean`.

* **Theorem 1.** With `M = 4` clusters of `k` units, `m₁ = 2`, `n₁t = k`, `m₂t = 1` and outcomes
  `1` on clusters 2 and 3 (Fisher's null), the remainder `var(Δ) - σ²_cr - σ²_cbr -
  M S⁺_tc/(n₁n₂)` is `-4(k-1)/(3(2k-1)(4k-1))`, while the claimed order
  `M²σ²_cr/(n₁N²)` is `1/(k³(4k-1))`; no constant bounds the ratio (`thm1_remainder_unbounded`).
* **Theorem 2.** With `M = 6`, `k = 2`, `m₁ = 2`, `n₁t = 2`, `m₂t = 2`, `Y(0) = 0` and
  `Y(1) = 1` on clusters 3 to 5: `var(Δ) = 7/20` but `E(σ̂²) = 1/4` (`thm2_counterexample`).
* **Theorem 3.** With `M = 4`, `k = 2`, `m₁ = 2`, `n₁t = 2`, `m₂t = 1` and outcomes `1` on
  clusters 2 and 3: `var(Δ) = 8/9`, the printed formula gives `62/21`
  (`thm3_counterexample`).
* **Theorem 4.** With clusters of two units, each the other's only neighbour, `ρ_C = 1` and
  `E(Δ) = -γ/(2m₁-1) - γ` for all arm sizes, at least `2|γ|` away from the printed `γρ_C = γ`
  (`expect_deltaLin_partner`, `thm4_counterexample`).

## References

* [pougetabadie2019]
-/

@[expose] public section

open scoped BigOperators
open Finset ExperimentLib.Statistics.DesignBased

namespace ExperimentLib.PougetAbadieEtAl

variable {C : Type*} [Fintype C] [DecidableEq C] {k : ℕ}

omit [Fintype C] [DecidableEq C] in
theorem clusterTotal_const (c : ℝ) :
    clusterTotal (k := k) (C := C) (fun _ => c) = fun _ => k * c := by
  funext x; simp [clusterTotal]

omit [Fintype C] [DecidableEq C] in
theorem clusterTotal_fst (f : C → ℝ) :
    clusterTotal (k := k) (fun i => f i.1) = fun c => k * f c := by
  funext x; simp [clusterTotal]

/-! ### Theorem 1: the remainder -/

/-- The paper's [`σ²_cr`, Lemma 1's variance with the cr arm's sizes](goal) and
whole-population variances. -/
noncomputable def sigmaCr2 (k m1 n1t : ℕ) (y1 y0 : C × Fin k → ℝ) : ℝ :=
  popVar univ y1 / n1t + popVar univ y0 / ((m1 : ℝ) * k - n1t) -
    popVar univ (fun i => y1 i - y0 i) / ((m1 : ℝ) * k)

/-- The paper's [`σ²_cbr`, Lemma 2's variance with the cbr arm's sizes](goal). -/
noncomputable def sigmaCbr2 (k m1 m2t : ℕ) (y1 y0 : C × Fin k → ℝ) : ℝ :=
  ((k : ℝ) ^ 2)⁻¹ * (popVar univ (clusterTotal y1) / m2t +
    popVar univ (clusterTotal y0) / ((Fintype.card C : ℝ) - m1 - m2t) -
    popVar univ (tauPlus y1 y0) / ((Fintype.card C : ℝ) - m1))

/-- The [remainder in Theorem 1](goal): `var(Δ) - σ²_cr - σ²_cbr - M S⁺_tc/(n₁n₂)`. -/
noncomputable def thm1Remainder (k m1 n1t m2t : ℕ) (y1 y0 : C × Fin k → ℝ) : ℝ :=
  hierVar k m1 n1t m2t (delta n1t m2t y1 y0) -
    (sigmaCr2 k m1 n1t y1 y0 + sigmaCbr2 k m1 m2t y1 y0 +
      (Fintype.card C : ℝ) / (((m1 : ℝ) * k) * (((Fintype.card C : ℝ) - m1) * k)) *
        popVar univ (tauPlus y1 y0))

/-- The [order Theorem 1 claims for the remainder](goal), `M² σ²_cr/(n₁ N²)`. -/
noncomputable def thm1Order (k m1 n1t : ℕ) (y1 y0 : C × Fin k → ℝ) : ℝ :=
  (Fintype.card C : ℝ) ^ 2 / (((m1 : ℝ) * k) * ((Fintype.card C : ℝ) * k) ^ 2) *
    sigmaCr2 k m1 n1t y1 y0

/-- The [Theorem 1 family](goal): four clusters of `k` units, outcome `1` on clusters 2 and 3. -/
noncomputable def famY (k : ℕ) : Fin 4 × Fin k → ℝ := fun i => (![0, 0, 1, 1] : Fin 4 → ℝ) i.1

theorem famY_sizes {k : ℕ} (hk : 1 ≤ k) : Sizes (Fin 4) k 2 k 1 where
  m1_pos := by norm_num
  m2_two := by simp
  n1t_pos := hk
  n1t_lt := by omega
  m2t_pos := by norm_num
  m2t_lt := by simp

theorem popVar_famY {k : ℕ} (hk : 1 ≤ k) : popVar univ (famY k) = k / (4 * k - 1) := by
  simp only [famY, popVar, popMean, card_univ, Fintype.card_prod, Fintype.card_fin, sum_const,
    nsmul_eq_mul, Fin.sum_univ_four, Fintype.sum_prod_type]
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h : (4 : ℝ) * k - 1 ≠ 0 := by linarith
  simp
  field_simp
  ring

theorem popVar_clusterTotal_famY (k : ℕ) :
    popVar univ (clusterTotal (famY k)) = (k : ℝ) ^ 2 / 3 := by
  unfold famY; rw [clusterTotal_fst]
  simp only [popVar, popMean, card_univ, Fintype.card_fin, Fin.sum_univ_four]
  simp
  ring

/-- **Theorem 1's family, exactly.** [The remainder is `-4(k-1)/(3(2k-1)(4k-1))` and the
claimed order is `1/(k³(4k-1))`](goal), for every [`k ≥ 1`](hyp:hk). -/
theorem thm1_family {k : ℕ} (hk : 1 ≤ k) :
    thm1Remainder k 2 k 1 (famY k) (famY k) =
        -(4 * ((k : ℝ) - 1)) / (3 * (2 * k - 1) * (4 * k - 1)) ∧
      thm1Order k 2 k (famY k) (famY k) = 1 / ((k : ℝ) ^ 3 * (4 * k - 1)) := by
  have hS := famY_sizes hk
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have e1 : (fun i => famY k i - famY k i) = fun _ => (0 : ℝ) := funext fun _ => sub_self _
  have e2 : tauPlus (famY k) (famY k) = fun _ => 0 := funext fun _ => sub_self _
  have z1 : popVar (univ : Finset (Fin 4 × Fin k)) (fun _ => (0 : ℝ)) = 0 := popVar_const _
  have z2 : popVar (univ : Finset (Fin 4)) (fun _ => (0 : ℝ)) = 0 := popVar_const _
  have h1 : (4 : ℝ) * k - 1 ≠ 0 := by linarith
  have h2 : (2 : ℝ) * k - 1 ≠ 0 := by linarith
  have h3 : (k : ℝ) ≠ 0 := by linarith
  have h6 : (k : ℝ) * 4 - 1 ≠ 0 := by linarith
  constructor
  · unfold thm1Remainder sigmaCr2 sigmaCbr2
    rw [var_delta_fisher hS, e1, e2, z1, z2]
    unfold armVarExp
    rw [popVar_famY hk, popVar_clusterTotal_famY]
    simp only [Fintype.card_fin]
    push_cast
    have h4 : (2 : ℝ) * k - k ≠ 0 := by linarith
    have h5 : -1 + (k : ℝ) * 4 ≠ 0 := by linarith
    have h6 : (k : ℝ) * 4 - 1 ≠ 0 := by linarith
    field_simp
    ring
  · unfold thm1Order sigmaCr2
    rw [e1, z1, popVar_famY hk]
    simp only [Fintype.card_fin]
    push_cast
    have h4 : (2 : ℝ) * k - k ≠ 0 := by linarith
    field_simp
    ring

/-- **Theorem 1's `O` claim fails.** [For every constant `K` there is a cluster size `k` at which
the remainder exceeds `K` times the claimed order `M²σ²_cr/(n₁N²)`](goal). -/
theorem thm1_remainder_unbounded (K : ℝ) :
    ∃ k : ℕ, 1 ≤ k ∧ K * thm1Order k 2 k (famY k) (famY k) <
      |thm1Remainder k 2 k 1 (famY k) (famY k)| := by
  obtain ⟨n, hn⟩ := exists_nat_gt K
  refine ⟨n + 2, by omega, ?_⟩
  obtain ⟨hR, hO⟩ := thm1_family (k := n + 2) (by omega)
  rw [hR, hO]
  set x : ℝ := ((n + 2 : ℕ) : ℝ)
  have hx : (2 : ℝ) ≤ x := by simp only [x]; push_cast; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have hKx : K < x - 2 := by simp only [x]; push_cast; linarith
  have hd1 : 0 < 3 * (2 * x - 1) * (4 * x - 1) := by
    have : 0 < 2 * x - 1 := by linarith
    have : 0 < 4 * x - 1 := by linarith
    positivity
  have hd2 : 0 < x ^ 3 * (4 * x - 1) := by
    have : 0 < 4 * x - 1 := by linarith
    have : 0 < x := by linarith
    positivity
  rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hd1.le), neg_div, neg_neg,
    mul_one_div, div_lt_div_iff₀ hd2 hd1]
  have hp : 3 * (x - 2) * (2 * x - 1) ≤ 4 * (x - 1) * x ^ 3 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ x - 2) (by linarith : (0 : ℝ) ≤ x - 2),
      mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ x - 2) (by linarith : (0 : ℝ) ≤ x))
        (by linarith : (0 : ℝ) ≤ x), sq_nonneg x]
  have h4 : 0 < 4 * x - 1 := by linarith
  have h2 : 0 < 2 * x - 1 := by linarith
  nlinarith [mul_lt_mul_of_pos_right hKx (by positivity : (0 : ℝ) < 3 * (2 * x - 1) * (4 * x - 1)),
    mul_le_mul_of_nonneg_right hp h4.le]

/-! ### Theorem 2 -/

/-- [Treated outcomes of the Theorem 2 counterexample](goal): `1` on clusters 3 to 5. -/
noncomputable def thm2Y1 : Fin 6 × Fin 2 → ℝ := fun i => (![0, 0, 0, 1, 1, 1] : Fin 6 → ℝ) i.1

/-- [Control outcomes of the Theorem 2 counterexample](goal): `0`. -/
noncomputable def thm2Y0 : Fin 6 × Fin 2 → ℝ := fun _ => 0

theorem thm2_sizes : SizesTwo (Fin 6) 2 2 2 2 where
  m1_pos := by norm_num
  m2_two := by simp
  n1t_pos := by norm_num
  n1t_lt := by norm_num
  m2t_pos := by norm_num
  m2t_lt := by simp
  n1t_two := le_rfl
  n1c_two := by norm_num
  m2t_two := le_rfl
  m2c_two := by simp

/-- **Theorem 2 is false.** With `M = 6`, `k = 2`, `m₁ = 2`, `n₁t = 2`, `m₂t = 2`, `Y(0) = 0`
and `Y(1) = 1` on clusters 3 to 5, [`var(Δ) = 7/20` while `E(σ̂²) = 1/4`](goal). -/
theorem thm2_counterexample :
    hierVar 2 2 2 2 (delta 2 2 thm2Y1 thm2Y0) = 7 / 20 ∧
      hierE 2 2 2 2 (sigmaHat 2 2 thm2Y1 thm2Y0) = 1 / 4 := by
  have hS := thm2_sizes
  have h1 : popVar univ thm2Y1 = 3 / 11 := by
    simp only [thm2Y1, popVar, popMean, Fintype.sum_prod_type, card_univ, Fintype.card_prod,
      Fintype.card_fin, Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num
  have h2 : popVar univ (clusterTotal thm2Y1) = 6 / 5 := by
    unfold thm2Y1; rw [clusterTotal_fst]
    simp only [popVar, popMean, card_univ, Fintype.card_fin, Fin.sum_univ_succ,
      Fin.sum_univ_zero]
    norm_num
  have h3 : popVar univ thm2Y0 = 0 := popVar_const 0
  have h4 : popVar univ (clusterTotal thm2Y0) = 0 := by
    unfold thm2Y0; rw [clusterTotal_const, mul_zero]; exact popVar_const 0
  have h5 : tauPlus thm2Y1 thm2Y0 = clusterTotal thm2Y1 := by
    funext c; simp [tauPlus, thm2Y0, clusterTotal]
  have h6 : (fun i => thm2Y1 i - thm2Y0 i) = thm2Y1 := by funext i; simp [thm2Y0]
  constructor
  · rw [var_delta_eq hS.toSizes, h6, h5]
    unfold armVarExp
    rw [h1, h2, h3, h4]
    simp only [Fintype.card_fin]
    norm_num
  · rw [expect_sigmaHat hS]
    unfold armVarExp
    rw [h1, h2, h3, h4]
    simp only [Fintype.card_fin]
    norm_num

/-! ### Theorem 3 -/

/-- The [variance printed in Theorem 3](goal): `n₁/(n₁-1) · M/(M-1) · n₁/(n₁t n₁c) · S +
{1 - m₂/(N(n₁-1))} m₂/(m₂t m₂c) · S⁺`. -/
noncomputable def printedFisherVar (k m1 n1t m2t : ℕ) (y : C × Fin k → ℝ) : ℝ :=
  ((m1 : ℝ) * k) / ((m1 : ℝ) * k - 1) * ((Fintype.card C : ℝ) / ((Fintype.card C : ℝ) - 1)) *
      (((m1 : ℝ) * k) / (n1t * ((m1 : ℝ) * k - n1t))) * popVar univ y +
    (1 - ((Fintype.card C : ℝ) - m1) / (((Fintype.card C : ℝ) * k) * ((m1 : ℝ) * k - 1))) *
      (((Fintype.card C : ℝ) - m1) / (m2t * ((Fintype.card C : ℝ) - m1 - m2t))) *
      popVar univ (clusterTotal y)

/-- [Outcomes of the Theorem 3 counterexample](goal): `1` on clusters 2 and 3 of four. -/
noncomputable def thm3Y : Fin 4 × Fin 2 → ℝ := famY 2

/-- **Theorem 3's formula is wrong.** With `M = 4`, `k = 2`, `m₁ = 2`, `n₁t = 2`, `m₂t = 1` and
outcomes `1` on clusters 2 and 3, under Fisher's null [`var(Δ) = 8/9` while the printed formula
gives `62/21`](goal). -/
theorem thm3_counterexample :
    hierVar 2 2 2 1 (delta 2 1 thm3Y thm3Y) = 8 / 9 ∧ printedFisherVar 2 2 2 1 thm3Y = 62 / 21 := by
  have hS := famY_sizes (k := 2) (by norm_num)
  have h1 : popVar univ thm3Y = 2 / 7 := by rw [thm3Y, popVar_famY (by norm_num)]; norm_num
  have h2 : popVar univ (clusterTotal thm3Y) = 4 / 3 := by
    rw [thm3Y, popVar_clusterTotal_famY]; norm_num
  constructor
  · rw [var_delta_fisher hS]
    unfold armVarExp
    rw [h1, h2]
    simp only [Fintype.card_fin]
    norm_num
  · unfold printedFisherVar
    rw [h1, h2]
    simp only [Fintype.card_fin]
    norm_num

/-! ### Theorem 4 -/

/-- The [partner graph](goal): clusters of two units, each unit's only neighbour being the other
unit of its cluster. -/
def partnerNb (i : C × Fin 2) : Finset (C × Fin 2) := {(i.1, i.2.rev)}

/-- [The partner graph's neighbourhood weights are interference weights](goal). -/
theorem partner_weights : InterferenceWeights (nbWeight (partnerNb (C := C))) :=
  nbWeight_spec _ (fun _ => singleton_nonempty _) fun i hi => by
    have h : i.2 = i.2.rev := congrArg Prod.snd (mem_singleton.mp hi)
    revert h
    generalize i.2 = a
    revert a
    decide

/-- In the partner graph every neighbour is in the unit's own cluster: [`ρ_C = 1`](goal), for a
[nonempty set of clusters](hyp:hC). -/
theorem rhoC_partner (hC : 0 < Fintype.card C) :
    rhoC (nbWeight (partnerNb (C := C))) (Prod.fst : C × Fin 2 → C) = 1 := by
  rw [rhoC_nbWeight]
  have h : ∀ i : C × Fin 2, (((partnerNb i).filter fun j => j.1 = i.1).card : ℝ) /
      ((partnerNb i).card : ℝ) = 1 := fun i => by simp [partnerNb, filter_singleton]
  rw [sum_congr rfl fun i _ => h i, sum_const, nsmul_eq_mul, mul_one, card_univ]
  have : (0 : ℝ) < Fintype.card (C × Fin 2) := by
    rw [Fintype.card_prod, Fintype.card_fin]; exact_mod_cast Nat.mul_pos hC two_pos
  exact div_self this.ne'

/-- **Theorem 4 in the partner graph.** With [nondegenerate arms](hyp:h),
[`E(Δ) = -γ/(2m₁-1) - γ`](goal), while the printed value is `γρ_C = γ`. -/
theorem expect_deltaLin_partner {m1 n1t m2t : ℕ} (h : Sizes C 2 m1 n1t m2t)
    (a0 : C × Fin 2 → ℝ) (β γ : ℝ) :
    hierE 2 m1 n1t m2t (deltaLin n1t m2t a0 β γ (nbWeight partnerNb)) =
      -γ / (2 * (m1 : ℝ) - 1) - γ := by
  have hM : (2 : ℝ) ≤ Fintype.card C := by exact_mod_cast h.M_two
  have h1 : (Fintype.card C : ℝ) - 1 ≠ 0 := by linarith
  rw [expect_deltaLin h partner_weights, rhoC_partner (by have := h.M_two; omega)]
  have e : γ * ((Fintype.card C : ℝ) * 1 - 1) / ((Fintype.card C : ℝ) - 1) = γ := by
    rw [mul_one, mul_div_assoc, div_self h1, mul_one]
  rw [e, sub_self, zero_mul, zero_div, add_zero, mul_one, Nat.cast_ofNat, mul_comm (m1 : ℝ)]

/-- **Theorem 4's printed sign is wrong.** [However large the arms are required to be, there is a
hierarchical design with clusters of two units on the partner graph, where `ρ_C = 1`, with
`E(Δ) = -γ/(2m₁-1) - γ`, at least `2|γ|` away from the printed `γρ_C`](goal). -/
theorem thm4_counterexample (R : ℕ) :
    ∃ M m1 n1t m2t : ℕ, R ≤ m1 ∧ R ≤ M - m1 ∧ Sizes (Fin M) 2 m1 n1t m2t ∧
      InterferenceWeights (nbWeight (partnerNb (C := Fin M))) ∧
      rhoC (nbWeight (partnerNb (C := Fin M))) Prod.fst = 1 ∧
      ∀ (a0 : Fin M × Fin 2 → ℝ) (β γ : ℝ),
        hierE 2 m1 n1t m2t (deltaLin n1t m2t a0 β γ (nbWeight partnerNb)) =
            -γ / (2 * (m1 : ℝ) - 1) - γ ∧
          2 * |γ| ≤ |hierE 2 m1 n1t m2t (deltaLin n1t m2t a0 β γ (nbWeight partnerNb)) -
            γ * rhoC (nbWeight (partnerNb (C := Fin M))) Prod.fst| := by
  have hS : Sizes (Fin (2 * R + 3)) 2 (R + 1) 1 1 :=
    { m1_pos := by omega
      m2_two := by rw [Fintype.card_fin]; omega
      n1t_pos := one_pos
      n1t_lt := by omega
      m2t_pos := one_pos
      m2t_lt := by rw [Fintype.card_fin]; omega }
  have hρ := rhoC_partner (C := Fin (2 * R + 3)) (by rw [Fintype.card_fin]; omega)
  refine ⟨2 * R + 3, R + 1, 1, 1, by omega, by omega, hS, partner_weights, hρ, fun a0 β γ => ?_⟩
  have hE := expect_deltaLin_partner hS a0 β γ
  refine ⟨hE, ?_⟩
  rw [hE, hρ]
  set d : ℝ := 2 * ((R + 1 : ℕ) : ℝ) - 1
  have hd : 0 < d := by simp only [d]; push_cast; linarith [(R.cast_nonneg : (0 : ℝ) ≤ R)]
  have e : -γ / d - γ - γ * 1 = -(γ * (2 + 1 / d)) := by ring
  rw [e, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 + 1 / d), mul_comm 2]
  exact mul_le_mul_of_nonneg_left (by linarith [one_div_pos.mpr hd]) (abs_nonneg γ)

end ExperimentLib.PougetAbadieEtAl
