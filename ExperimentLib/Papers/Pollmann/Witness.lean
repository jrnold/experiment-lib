/-
Vacuity check (M37): the hypotheses of Pollmann's Theorem 1(i)
(`tendstoInProb_tauHat_sub_tauTilde`), of the CLT of Theorem 1(v) under Assumption 3(a)
(`tauTilde_clt`) and of Theorem 4 (`tendstoInProb_typeMean_sq_err`) have a model. See
`docs/notes/pollmann-proof-check.md`.

The model has `2(n + 1)` candidate locations, each with one individual living at it
(`wᵢ(s) = 1(i = s)`), fair coins (`π_s = 1/2`, so `c = 1/2`), no treatment effect and baseline
outcomes `bᵢ = ±1` summing to zero. Then `n̄ = 1/2`, `μ_t = μ_c = τ_marg = 0`,
`τ̃ = (4/|𝕊|) ∑_s b_s 1(s ∈ S)` and `Var τ̃ = 4/|𝕊|`, so `√|𝕊| σ = 2`. Each individual reads only
its own location, so the dependency degree is `m = 1`.

* `nBar_witness`, `var_tauTilde_witness`: the population facts, for any finite population with
  `∑ b = 0` and `b² = 1`.
* `tauHat_sub_tauTilde_witness`, `tauTilde_clt_witness`: the two theorems along this sequence.
* `typeMean_sq_err_witness`: Theorem 4 with a single location type.
* `typeMean_rate_and_zero_witness`: Theorem 4 with a second type that is never treated.
-/
module

public import ExperimentLib.Papers.Pollmann.PollmannCLT
@[expose] public section

open scoped BigOperators
open Finset Filter Topology
open Causalean.Experimentation.DesignBased

namespace ExperimentLib.Witness.Pollmann

open ExperimentLib.Spatial ExperimentLib.Pollmann

section Population

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- [One individual per location](goal): `wᵢ(s) = 1(i = s)`. -/
def wW : U → U → ℝ := fun i s => if i = s then 1 else 0

/-- [Outcomes with no treatment effect](goal): `Yᵢ(S) = bᵢ`, for [baselines](hyp:b). -/
def yW (b : U → ℝ) : U → (U → Bool) → ℝ := fun i _ => b i

/-- [Distance](goal) `0` from an individual to its own location and `1` to every other one. -/
def distW : U → U → ℝ := fun s i => if s = i then 0 else 1

omit [Fintype U] [DecidableEq U] in
lemma half_nonneg : ∀ _ : U, (0 : ℝ) ≤ 1 / 2 := fun _ => by norm_num
omit [Fintype U] [DecidableEq U] in
lemma half_lt_one : ∀ _ : U, (1 / 2 : ℝ) < 1 := fun _ => by norm_num

/-- The [fair-coin design](goal) on the locations. -/
noncomputable abbrev fairD : FiniteDesign (U → Bool) :=
    bern (fun _ : U => (1 / 2 : ℝ)) half_nonneg half_lt_one

lemma candOdds_fair (s : U) : candOdds (fairD (U := U)) s = 1 := by
  simp only [candOdds, candProb_bernoulli]; norm_num

lemma sum_wW (s : U) : ∑ i, wW i s = 1 := by simp [wW]

lemma attDen_fair : attDen (fairD (U := U)) wW = Fintype.card U / 2 := by
  simp only [attDen, candProb_bernoulli, sum_wW, mul_one, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  ring

/-- [`n̄ = 1/2`](goal) in [a nonempty population](hyp:U). -/
lemma nBar_witness [Nonempty U] : nBar (fairD (U := U)) wW = 1 / 2 := by
  have h : (0 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
  rw [nBar, attDen_fair]; field_simp

variable (b : U → ℝ) (hb0 : ∑ u, b u = 0)
include hb0

lemma E_ind_b : (fairD (U := U)).E (fun z => ∑ s, if z s = true then b s else 0) = 0 := by
  rw [FiniteDesign.E_sum]
  simp only [E_ite_const, candProb_bernoulli]
  rw [← Finset.mul_sum, hb0, mul_zero]

lemma muT_witness : muT (fairD (U := U)) wW (yW b) = 0 := by
  rw [muT]
  have : (fairD (U := U)).E (treatedSum wW (yW b)) = 0 := by
    rw [← E_ind_b b hb0]
    exact (fairD (U := U)).E_congr fun z => Finset.sum_congr rfl fun s _ => by
      split_ifs <;> simp [wW, yW]
  rw [this, zero_div]

lemma muC_witness : muC (fairD (U := U)) wW (yW b) = 0 := by
  rw [muC]
  have : (fairD (U := U)).E (removedSum wW (yW b)) = 0 := by
    rw [← E_ind_b b hb0]
    exact (fairD (U := U)).E_congr fun z => Finset.sum_congr rfl fun s _ => by
      split_ifs <;> simp [wW, yW]
  rw [this, zero_div]

omit hb0 in
lemma tauMarg_witness : tauMarg (fairD (U := U)) wW (yW b) = 0 := by
  simp [tauMarg, locEffect, yW]

lemma tauTilde_witness [Nonempty U] (z : U → Bool) :
    tauTilde (fairD (U := U)) wW (yW b) z
      = -(2 / Fintype.card U * ∑ s, b s) + ∑ s, (4 / Fintype.card U * b s) * treatInd s z := by
  have hin : ∀ s, ∑ i, wW i s * yW b i z = b s := fun s => by simp [wW, yW]
  have hT : treatedSum wW (yW b) z = ∑ s, b s * treatInd s z := by
    unfold treatedSum treatInd
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hin]; split_ifs <;> simp
  have hC : controlSum (fairD (U := U)) wW (yW b) z = ∑ s, b s * (1 - treatInd s z) := by
    unfold controlSum treatInd
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hin, candOdds_fair]; split_ifs <;> simp
  rw [tauTilde_eq, tauMarg_witness, muT_witness b hb0, muC_witness b hb0, nBar_witness, hT, hC]
  simp only [zero_mul, sub_zero, zero_add]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

/-- [`Var τ̃ = 4/|𝕊|`](goal) when [`∑ b = 0`](hyp:hb0) and [`b_s² = 1`](hyp:hb1). -/
lemma var_tauTilde_witness [Nonempty U] (hb1 : ∀ s, b s ^ 2 = 1) :
    (fairD (U := U)).Var (tauTilde (fairD (U := U)) wW (yW b)) = 4 / Fintype.card U := by
  have h : (0 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
  rw [(fairD (U := U)).Var_congr (tauTilde_witness b hb0), var_const_add,
    var_lin_treatInd]
  simp only [mul_pow, hb1, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

end Population

/-! ### The sequence -/

/-- The [population of size `2(n + 1)`](goal). -/
abbrev WU (n : ℕ) := Fin (n + 1) × Bool

/-- The [baselines `±1`](goal). -/
def bW (n : ℕ) : WU n → ℝ := fun u => if u.2 then 1 else -1

lemma sum_bW (n : ℕ) : ∑ u, bW n u = 0 := by
  simp [bW, Fintype.sum_prod_type]

lemma sq_bW (n : ℕ) (u : WU n) : bW n u ^ 2 = 1 := by
  unfold bW; split_ifs <;> norm_num

lemma card_WU (n : ℕ) : (Fintype.card (WU n) : ℝ) = 2 * ((n : ℝ) + 1) := by
  simp [WU, Fintype.card_prod]; ring

lemma tendsto_card_WU : Tendsto (fun n => (Fintype.card (WU n) : ℝ)) atTop atTop := by
  simp only [card_WU]
  exact Tendsto.const_mul_atTop (by norm_num)
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)

lemma half_pos' : ∀ (n : ℕ) (_ : WU n), (0 : ℝ) < 1 / 2 := fun _ _ => by norm_num
lemma half_le' : ∀ (n : ℕ) (_ : WU n), (1 / 2 : ℝ) ≤ 1 - 1 / 2 := fun _ _ => by norm_num

lemma bernSeq_eq (n : ℕ) :
    bernSeq (fun n (_ : WU n) => (1 / 2 : ℝ)) (by norm_num : (0 : ℝ) < 1 / 2) half_pos' half_le' n
      = fairD (U := WU n) := rfl

/-- **Theorem 1(i) is not vacuous**: along this sequence, `τ̂ − τ̃ → 0` in probability. -/
theorem tauHat_sub_tauTilde_witness :
    FiniteDesign.TendstoInProb
      (bernSeq (fun n (_ : WU n) => (1 / 2 : ℝ)) (by norm_num : (0 : ℝ) < 1 / 2) half_pos' half_le')
      (fun n z => tauHat (bernSeq (fun n (_ : WU n) => (1 / 2 : ℝ)) (by norm_num) half_pos'
          half_le' n) wW (yW (bW n)) z
        - tauTilde (bernSeq (fun n (_ : WU n) => (1 / 2 : ℝ)) (by norm_num) half_pos'
          half_le' n) wW (yW (bW n)) z) (fun _ => 0) := by
  refine tendstoInProb_tauHat_sub_tauTilde (C := WU) (I := WU) (fun n _ => 1 / 2)
      (by norm_num) half_pos'
    half_le' (fun _ => wW) (fun n i s => by unfold wW; split_ifs <;> norm_num) 1
    (fun n s => by rw [sum_wW]) (fun n => yW (bW n)) 1 (by norm_num)
    (fun n i z => by unfold yW bW; split_ifs <;> norm_num) (1 / 2) (by norm_num)
    (fun n => by rw [bernSeq_eq, nBar_witness]) tendsto_card_WU

/-- [Each individual reads only its own location](goal). -/
lemma readSet_witness (n : ℕ) (i : WU n) : readSet wW distW 0 i = {i} := by
  ext s
  rw [readSet, Finset.mem_filter, Finset.mem_singleton]
  by_cases hs : s = i
  · subst hs; simp [distW]
  · simp [wW, distW, hs, Ne.symm hs]

/-- **Theorem 1(v) is not vacuous**: along this sequence, `(τ̃ − τ_marg)/σ ⇒ N(0, 1)`. -/
theorem tauTilde_clt_witness (x : ℝ) :
    Tendsto (fun n => (fairD (U := WU n)).Pr (fun z =>
        (tauTilde (fairD (U := WU n)) wW (yW (bW n)) z - tauMarg (fairD (U := WU n)) wW (yW (bW n)))
          / Real.sqrt ((fairD (U := WU n)).Var (tauTilde (fairD (U := WU n)) wW (yW (bW n)))) ≤ x))
      atTop (𝓝 (ProbabilityTheory.stdNormalCDF x)) := by
  refine tauTilde_clt (C := WU) (I := WU) (fun n _ => 1 / 2) (by norm_num) half_pos'
    half_le' (fun _ => wW) (fun n i s => by unfold wW; split_ifs <;> norm_num) 1 (by norm_num)
    (fun n i => by simp [wW]) (fun n => yW (bW n)) 1 (by norm_num)
    (fun n i z => by unfold yW bW; split_ifs <;> norm_num) (fun _ => distW) 0
    (fun n i z s _ _ => rfl) (1 / 2) (by norm_num)
    (fun n => by rw [bernSeq_eq, nBar_witness]) (fun _ => 1) (fun _ => le_rfl) ?_ 1
    (fun n => by simp) ?_ 2 (by norm_num) ?_ x
  · intro n i
    simp only [readSet_witness, Finset.disjoint_singleton]
    rw [show (univ.filter fun j : WU n => i = j ∨ ¬ i ≠ j) = {i} by
      ext j; simp [eq_comm]]
    simp
  · simp only [Nat.cast_one, one_pow]
    refine (tendsto_card_WU.inv_tendsto_atTop).congr fun n => ?_
    simp [one_div]
  · intro n
    rw [bernSeq_eq, var_tauTilde_witness (bW n) (sum_bW n) (sq_bW n), ← Real.sqrt_mul
      (Nat.cast_nonneg _)]
    have h : (0 : ℝ) < Fintype.card (WU n) := by exact_mod_cast Fintype.card_pos
    rw [mul_div_cancel₀ _ h.ne', show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- **Theorem 4 is not vacuous**: one type of location with `π = 1/2` and `|𝕊| = 2(n + 1)`. -/
theorem typeMean_sq_err_witness :
    FiniteDesign.TendstoInProb
      (fun n => bern (fun _ : WU n => (1 / 2 : ℝ)) half_nonneg half_lt_one)
      (fun n z => Real.sqrt (Fintype.card (WU n)) / Fintype.card (WU n)
        * ∑ s, (typeMean (fun _ : WU n => ()) z s - 1 / 2) ^ 2) (fun _ => 0) := by
  refine tendstoInProb_typeMean_sq_err (C := WU) (fun n (_ : WU n) => ()) (fun n _ => 1 / 2)
      (fun _ _ => by
    norm_num) (fun _ _ => by norm_num) (fun _ _ _ _ => rfl) ?_
  have hc : ∀ n, ((univ.image (fun _ : WU n => ())).card : ℝ) = 1 := fun n => by
    rw [Finset.image_const Finset.univ_nonempty]; simp
  simp only [hc]
  exact tendsto_const_nhds.div_atTop
    (Real.tendsto_sqrt_atTop.comp tendsto_card_WU)

/-- **Theorem 4 with locations outside the candidate set is not vacuous**: `4(n + 1)` known
locations of two types, one with `π = 1/2` and one with `π = 0`. -/
theorem typeMean_rate_and_zero_witness :
    (∀ n, ∃ s : WU n × Bool, ¬ (0 : ℝ) < if s.2 then 1 / 2 else 0)
      ∧ FiniteDesign.TendstoInProb
        (fun n => bern (fun s : WU n × Bool => if s.2 then (1 / 2 : ℝ) else 0)
          (fun s => by split_ifs <;> norm_num) (fun s => by split_ifs <;> norm_num))
        (fun n z => Real.sqrt ((univ.filter fun s : WU n × Bool =>
              (0 : ℝ) < if s.2 then 1 / 2 else 0).card)
            / (univ.filter fun s : WU n × Bool => (0 : ℝ) < if s.2 then 1 / 2 else 0).card
          * ∑ s ∈ univ.filter (fun s : WU n × Bool => (0 : ℝ) < if s.2 then 1 / 2 else 0),
              (typeMean (fun s : WU n × Bool => s.2) z s - if s.2 then 1 / 2 else 0) ^ 2)
        (fun _ => 0) := by
  refine ⟨fun n => ⟨((0, true), false), by simp⟩,
    (typeMean_rate_and_zero (C := fun n => WU n × Bool) (T := fun _ => Bool) (fun n s => s.2)
      (fun n s => if s.2 then (1 / 2 : ℝ) else 0) (fun n s => by split_ifs <;> norm_num)
      (fun n s => by split_ifs <;> norm_num) (fun n s t h => by simp only [h]) ?_).1⟩
  have hS : ∀ n, (univ.filter fun s : WU n × Bool => (0 : ℝ) < if s.2 then 1 / 2 else 0)
      = univ ×ˢ {true} := fun n => by
    ext ⟨u, a⟩; cases a <;> simp
  have hcard : ∀ n, (((univ.filter fun s : WU n × Bool =>
      (0 : ℝ) < if s.2 then 1 / 2 else 0)).card : ℝ) = Fintype.card (WU n) := fun n => by
    rw [hS, Finset.card_product]; simp
  simp only [hcard]
  refine squeeze_zero (fun n => by positivity) (fun n => ?_)
    ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop
      (Real.tendsto_sqrt_atTop.comp tendsto_card_WU))
  refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  exact_mod_cast (Finset.card_le_univ _).trans (by simp)

end ExperimentLib.Witness.Pollmann

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.Witness.Pollmann

@[deprecated (since := "2026-12-13")] alias pollmann_thm1_i_witness := tauHat_sub_tauTilde_witness
@[deprecated (since := "2026-12-13")] alias pollmann_thm1_v_witness := tauTilde_clt_witness
@[deprecated (since := "2026-12-13")] alias pollmann_thm4_witness := typeMean_sq_err_witness

end ExperimentLib.Witness.Pollmann
