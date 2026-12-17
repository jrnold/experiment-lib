/-
JRN-670: non-vacuity witnesses for the asymptotic results of arXiv:2505.20780v2 (Theorems 2(ii),
3 and 4).

The population: every ordered pair interacts with outcome `1` under every assignment
(`allOnes`), probabilities `1/2`. Every counterfactual degree is `n − 1`
(`nbrD_allOnes`), the pair products vanish, and `Var(τ̂_HT) = 16 (n − 1)²/n` exactly
(`var_allOnes`). This is the dense case the paper discusses after Theorem 4: `d_∞ = n − 1`, and
Assumption 4 holds because `d_∞³/(n² σ³) = 1/(64 √n)`.

* `witness_allOnes_sqDeg`: `max_b d₂(b) = (n − 1)² > 0` and outcomes bounded by `1`, so the tail
  bound of Theorem 3 (and of Theorem 2(ii)) applies with `c = 1/2`.
* `witness_pairHTb_clt`: with `n + 2` units, every hypothesis of `pairHTb_clt_of_cube_rate` holds,
  and so `(τ̂_HT − τ)/sd(τ̂_HT) ⇒ N(0, 1)`.
-/
module

public import ExperimentLib.Papers.LiMiao.LiMiaoRate
public import ExperimentLib.Papers.LiMiao.LiMiaoCLT

@[expose] public section

open scoped BigOperators
open Finset Filter Topology
open Causalean.Experimentation.DesignBased

namespace ExperimentLib
namespace Witness
namespace Dyadic

open ExperimentLib.Dyadic

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- [Outcome `1` on every ordered pair under every assignment](goal). -/
def allOnes : PairOut U := fun _ _ _ _ => 1

open scoped Classical in
lemma nbrD_allOnes (i : U) (b : Bool) : nbrD (allOnes : PairOut U) i b = Fintype.card U - 1 := by
  unfold nbrD allOnes
  rw [Finset.filter_true_of_mem (fun j _ => Or.inl one_ne_zero), Finset.card_erase_of_mem
    (Finset.mem_univ _), Finset.card_univ]

omit [Fintype U] [DecidableEq U] in
lemma half_pos' : ∀ _ : U, (0 : ℝ) < 1 / 2 := fun _ => by norm_num
omit [Fintype U] [DecidableEq U] in
lemma half_lt_one' : ∀ _ : U, (1 / 2 : ℝ) < 1 := fun _ => by norm_num

/-- [`Var(τ̂_HT) = 16 (n − 1)²/n`](goal) for `allOnes` at probability `1/2`. -/
theorem var_allOnes [Nonempty U] :
    (bd (fun _ : U => (1 / 2 : ℝ)) half_pos' half_lt_one').Var
        (pairHTb (fun _ => 1 / 2) (allOnes : PairOut U))
      = 16 * ((Fintype.card U : ℝ) - 1) ^ 2 / Fintype.card U := by
  rw [var_pairHTb_hoeffding]
  have hn : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h1 : 1 ≤ Fintype.card U := Fintype.card_pos
  have hm : ∀ i j : U, mainCoef (fun _ => 1 / 2) allOnes i j = 2 := fun i j => by
    unfold mainCoef pairS allOnes; norm_num
  have hp : ∀ i j : U, prodCoef (fun _ => 1 / 2) allOnes i j = 0 := fun i j => by
    unfold prodCoef pairS allOnes; norm_num
  simp only [hm, hp, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, nsmul_eq_mul, zero_pow two_ne_zero, zero_div, mul_zero, add_zero]
  push_cast [h1]
  field_simp
  ring

/-- **Witness for Theorems 2(ii) and 3.** With [at least two units](hyp:h2), `allOnes` has
[outcomes bounded by `1` and `max_b d₂(b) = (n − 1)² > 0`](goal), so `Pr_pairHTb_dev_ge_le_sqDeg`
applies at `c = 1/2`. -/
theorem witness_allOnes_sqDeg (h2 : 2 ≤ Fintype.card U) :
    (∀ i j : U, ∀ b, |(allOnes : PairOut U) i j b b| ≤ 1)
      ∧ max (sqDeg (allOnes : PairOut U) true) (sqDeg (allOnes : PairOut U) false)
          = ((Fintype.card U : ℝ) - 1) ^ 2
      ∧ 0 < max (sqDeg (allOnes : PairOut U) true) (sqDeg (allOnes : PairOut U) false) := by
  have hn : (Fintype.card U : ℝ) ≠ 0 := by positivity
  have hsq : ∀ b, sqDeg (allOnes : PairOut U) b = ((Fintype.card U : ℝ) - 1) ^ 2 := fun b => by
    unfold sqDeg
    simp only [nbrD_allOnes, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    push_cast [show 1 ≤ Fintype.card U by omega]
    field_simp
  have h2' : (2 : ℝ) ≤ Fintype.card U := by exact_mod_cast h2
  refine ⟨fun i j b => by simp [allOnes], by rw [hsq, hsq, max_self], ?_⟩
  rw [hsq, hsq, max_self]
  nlinarith

/-- **Witness for Theorem 4.** For `allOnes` on `n + 2` units at probability `1/2`, every
hypothesis of `pairHTb_clt_of_cube_rate` holds (`c = 1/2`, `K = 1`, `d_∞ = n + 1`, `Var > 0`,
`d_∞³/(n² σ³) = 1/(64 √n) → 0`), so [the CDF of `(τ̂_HT − τ)/sd(τ̂_HT)` converges to
`Φ`](goal). -/
theorem witness_pairHTb_clt :
    ∀ x : ℝ, Tendsto (fun n => (bd (fun _ : Fin (n + 2) => (1 / 2 : ℝ)) half_pos'
        half_lt_one').Pr (fun z =>
        (pairHTb (fun _ => 1 / 2) (allOnes : PairOut (Fin (n + 2))) z
        - tauP (allOnes : PairOut (Fin (n + 2))))
          / Real.sqrt ((bd (fun _ : Fin (n + 2) => (1 / 2 : ℝ)) half_pos' half_lt_one').Var
              (pairHTb (fun _ => 1 / 2) (allOnes : PairOut (Fin (n + 2))))) ≤ x))
      atTop (𝓝 (ProbabilityTheory.stdNormalCDF x)) := by
  have hV : ∀ n, (bd (fun _ : Fin (n + 2) => (1 / 2 : ℝ)) half_pos' half_lt_one').Var
      (pairHTb (fun _ => 1 / 2) (allOnes : PairOut (Fin (n + 2))))
        = 16 * ((n : ℝ) + 1) ^ 2 / ((n : ℝ) + 2) := fun n => by
    rw [var_allOnes, Fintype.card_fin]; push_cast; ring
  refine pairHTb_clt_of_cube_rate (U := fun n => Fin (n + 2)) (fun n _ => 1 / 2)
    (fun n => half_pos') (fun n => half_lt_one') (1 / 2) (by norm_num) (fun _ _ => le_refl _)
    (fun _ _ => by norm_num) (fun n => allOnes) 1 (fun n i j b => by simp [allOnes])
    (fun n => n + 1) (fun n i b => by rw [nbrD_allOnes, Fintype.card_fin]; omega)
    (fun n => by rw [hV]; positivity) ?_
  -- `x = d³/(N² sd³)` with `x² = 1/(4096 N)`
  set x : ℕ → ℝ := fun n => (((n + 1 : ℕ) : ℝ)) ^ 3 / ((Fintype.card (Fin (n + 2)) : ℝ) ^ 2
      * Real.sqrt ((bd (fun _ : Fin (n + 2) => (1 / 2 : ℝ)) half_pos' half_lt_one').Var
          (pairHTb (fun _ => 1 / 2) (allOnes : PairOut (Fin (n + 2))))) ^ 3)
  have hx0 : ∀ n, 0 ≤ x n := fun n => by positivity
  refine Causalean.Mathlib.Probability.SteinMethod.tendsto_zero_of_pow_tendsto_zero (p := 2)
    (by norm_num) hx0 ?_
  have hlim : Tendsto (fun n : ℕ => 1 / (4096 * ((n : ℝ) + 2))) atTop (𝓝 0) := by
    have : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
      tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
    simpa [one_div, mul_inv, mul_comm] using (tendsto_inv_atTop_zero.comp this).const_mul
      (4096 : ℝ)⁻¹
  refine hlim.congr fun n => ?_
  have hVn := hV n
  have hpos : 0 < 16 * ((n : ℝ) + 1) ^ 2 / ((n : ℝ) + 2) := by positivity
  simp only [x, Fintype.card_fin]
  rw [hVn]
  set V := 16 * ((n : ℝ) + 1) ^ 2 / ((n : ℝ) + 2)
  have hs6 : Real.sqrt V ^ 6 = V ^ 3 := by
    rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, Real.sq_sqrt hpos.le]
  have hsq : (((n + 1 : ℕ) : ℝ) ^ 3 / (((n + 2 : ℕ) : ℝ) ^ 2 * Real.sqrt V ^ 3)) ^ 2
      = ((n : ℝ) + 1) ^ 6 / (((n : ℝ) + 2) ^ 4 * V ^ 3) := by
    rw [div_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
    norm_num
    rw [hs6]
  rw [hsq]
  simp only [V]
  have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  field_simp
  ring

end Dyadic
end Witness
end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.Witness.Dyadic

@[deprecated (since := "2026-12-13")] alias witness_theorem3 := witness_allOnes_sqDeg
@[deprecated (since := "2026-12-13")] alias witness_theorem4 := witness_pairHTb_clt

end ExperimentLib.Witness.Dyadic
