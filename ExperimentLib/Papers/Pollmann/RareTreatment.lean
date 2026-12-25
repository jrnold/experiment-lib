module

public import ExperimentLib.Papers.Pollmann.Witness

/-!
# Rare treatment: Theorem 1(i) and 1(v) need a lower bound on `n̄(d)`

Pollmann (arXiv:2011.00373v3) assumes that the treatment probabilities are bounded away from one,
but nowhere that they, or the average expected number treated `n̄(d)`, are bounded away from zero.
Without such a bound Theorem 1(i) and Theorem 1(v) fail. Take `K` locations with one individual
each, weights `wᵢ(s) = 1(i = s)`, no treatment effect, baselines `±1` summing to zero, and
`π_s = 2/K`, so that two locations are treated on average however large `K` is. Then `n̄ = 2/K`
and `Var τ̃ = 1/(2(1 − 2/K))`.

* When exactly one location is realized, `|τ̂ − τ̃| ≥ 1/4`, and this has probability tending to
  `2e⁻²`, so `τ̂ − τ̃` does not vanish.
* When none is realized, `τ̃ = τ_marg`, and this has probability tending to `e⁻²`, so `τ̃` has an
  atom in the limit and no normal limit.

## Main results

* `tauHat_sub_tauTilde_counterexample`: Theorem 1(i) without the bound on `n̄`.
* `tauTilde_clt_counterexample`: Theorem 1(v) without the bound on `n̄`.
-/

@[expose] public section

open scoped BigOperators
open Finset Filter Topology
open Causalean.Experimentation.DesignBased

namespace ExperimentLib.Pollmann.RareTreatment

open ExperimentLib.Spatial ExperimentLib.Witness.Pollmann

section Population

variable {U : Type*} [Fintype U] [DecidableEq U] (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p < 1)

/-- [Independent assignment](goal) with [the same probability](hyp:p) at every location. -/
noncomputable abbrev constD : FiniteDesign (U → Bool) :=
  bern (fun _ : U => p) (fun _ => hp0) (fun _ => hp1)

lemma constD_p (z : U → Bool) :
    (constD p hp0 hp1).p z = ∏ s, if z s = true then p else 1 - p := by
  change ∏ s, (coinDesign p hp0 hp1.le).p (z s) = _
  refine Finset.prod_congr rfl fun s _ => ?_
  cases z s <;> simp [coinDesign]

lemma constD_p_noLoc : (constD (U := U) p hp0 hp1).p noLoc = (1 - p) ^ Fintype.card U := by
  rw [constD_p]; simp [noLoc]

lemma constD_p_singleLoc (s : U) :
    (constD p hp0 hp1).p (singleLoc s) = p * (1 - p) ^ (Fintype.card U - 1) := by
  rw [constD_p, ← Finset.mul_prod_erase univ _ (Finset.mem_univ s),
    Finset.prod_congr rfl (g := fun _ => 1 - p) (fun t ht => by
      rw [singleLoc_of_ne (Finset.ne_of_mem_erase ht)]; simp)]
  simp [Finset.card_erase_of_mem]

lemma candOdds_const (s : U) : candOdds (constD p hp0 hp1) s = p / (1 - p) := by
  simp only [candOdds, candProb_bernoulli]

lemma attDen_const : attDen (constD (U := U) p hp0 hp1) wW = Fintype.card U * p := by
  simp only [attDen, candProb_bernoulli, sum_wW, mul_one, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]

variable (b : U → ℝ)

lemma treatedSum_const (z : U → Bool) : treatedSum wW (yW b) z = ∑ s, b s * treatInd s z := by
  unfold treatedSum treatInd
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs <;> simp [wW, yW]

lemma treatedWeight_const (z : U → Bool) :
    treatedWeight (wW (U := U)) z = ∑ s, treatInd s z := by
  unfold treatedWeight treatInd
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [sum_wW]

lemma controlSum_const (z : U → Bool) : controlSum (constD p hp0 hp1) wW (yW b) z
    = p / (1 - p) * (∑ s, b s - ∑ s, b s * treatInd s z) := by
  unfold controlSum treatInd
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [candOdds_const]
  split_ifs <;> simp [wW, yW]

lemma controlWeight_const (z : U → Bool) : controlWeight (constD p hp0 hp1) (wW (U := U)) z
    = p / (1 - p) * (Fintype.card U - ∑ s, treatInd s z) := by
  unfold controlWeight treatInd
  rw [show (Fintype.card U : ℝ) = ∑ _s : U, (1 : ℝ) by simp, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [candOdds_const, sum_wW]
  split_ifs <;> simp

lemma tauMarg_const : tauMarg (constD p hp0 hp1) wW (yW b) = 0 := by
  simp [tauMarg, locEffect, yW]

variable (hb0 : ∑ u, b u = 0)
include hb0

lemma E_ind_const :
    (constD p hp0 hp1).E (fun z => ∑ s, if z s = true then b s else 0) = 0 := by
  rw [FiniteDesign.E_sum]
  simp only [E_ite_const, candProb_bernoulli]
  rw [← Finset.mul_sum, hb0, mul_zero]

lemma muT_const : muT (constD p hp0 hp1) wW (yW b) = 0 := by
  have : (constD p hp0 hp1).E (treatedSum wW (yW b)) = 0 := by
    rw [← E_ind_const p hp0 hp1 b hb0]
    exact (constD p hp0 hp1).E_congr fun z => Finset.sum_congr rfl fun s _ => by
      split_ifs <;> simp [wW, yW]
  rw [muT, this, zero_div]

lemma muC_const : muC (constD p hp0 hp1) wW (yW b) = 0 := by
  have : (constD p hp0 hp1).E (removedSum wW (yW b)) = 0 := by
    rw [← E_ind_const p hp0 hp1 b hb0]
    exact (constD p hp0 hp1).E_congr fun z => Finset.sum_congr rfl fun s _ => by
      split_ifs <;> simp [wW, yW]
  rw [muC, this, zero_div]

/-- [`τ̃ = (∑_s b_s 1(s ∈ S))/(K p (1 − p))`](goal) for [baselines summing to zero](hyp:hb0). -/
lemma tauTilde_const [Nonempty U] (z : U → Bool) : tauTilde (constD p hp0 hp1) wW (yW b) z
    = ∑ s, ((Fintype.card U * p * (1 - p))⁻¹ * b s) * treatInd s z := by
  have h : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h1 : 1 - p ≠ 0 := by linarith
  rw [tauTilde_eq, tauMarg_const, muT_const p hp0 hp1 b hb0, muC_const p hp0 hp1 b hb0,
    controlSum_const, treatedSum_const, hb0, nBar, attDen_const]
  simp only [mul_assoc _ (b _) _, ← Finset.mul_sum]
  field_simp
  ring

/-- [`Var τ̃ = 1/(K p (1 − p))`](goal) for [baselines `±1`](hyp:hb1). -/
lemma var_tauTilde_const [Nonempty U] (hp : 0 < p) (hb1 : ∀ s, b s ^ 2 = 1) :
    (constD p hp0 hp1).Var (tauTilde (constD p hp0 hp1) wW (yW b))
      = (Fintype.card U * p * (1 - p))⁻¹ := by
  have h : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h1 : 1 - p ≠ 0 := by linarith
  rw [(constD p hp0 hp1).Var_congr (tauTilde_const p hp0 hp1 b hb0), var_lin_treatInd]
  simp only [mul_pow, hb1, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

lemma tauTilde_noLoc [Nonempty U] : tauTilde (constD p hp0 hp1) wW (yW b) noLoc = 0 := by
  rw [tauTilde_const p hp0 hp1 b hb0]
  simp [treatInd, noLoc]

omit hb0 in
lemma sum_treatInd_singleLoc (f : U → ℝ) (s : U) :
    ∑ t, f t * treatInd t (singleLoc s) = f s := by
  simp [treatInd, singleLoc]

/-- With one realized location `s`, [`τ̂ − τ̃ = b_s (K/(K − 1) − 1/(K p (1 − p)))`](goal). -/
lemma gap_singleLoc (hp : 0 < p) (hK : 2 ≤ Fintype.card U) (s : U) :
    tauHat (constD p hp0 hp1) wW (yW b) (singleLoc s)
        - tauTilde (constD p hp0 hp1) wW (yW b) (singleLoc s)
      = b s * (Fintype.card U / (Fintype.card U - 1)
          - (Fintype.card U * p * (1 - p))⁻¹) := by
  have : Nonempty U := ⟨s⟩
  have hK' : (2 : ℝ) ≤ Fintype.card U := by exact_mod_cast hK
  have h1 : 1 - p ≠ 0 := by linarith
  have h2 : (Fintype.card U : ℝ) - 1 ≠ 0 := by linarith
  have hW : ∑ t, treatInd t (singleLoc s) = 1 := by
    simpa using sum_treatInd_singleLoc (fun _ : U => (1 : ℝ)) s
  rw [tauTilde_const p hp0 hp1 b hb0, sum_treatInd_singleLoc, tauHat, treatedSum_const,
    treatedWeight_const, controlSum_const, controlWeight_const, sum_treatInd_singleLoc, hW, hb0]
  have h3 := hp.ne'
  field_simp
  ring

end Population

section Mass

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (D : FiniteDesign Ω)

/-- [An event has at least the total mass](goal) of [distinct points](hyp:hf) [in
it](hyp:hA). -/
lemma sum_p_le_Pr {ι : Type*} [Fintype ι] (f : ι → Ω) (hf : Function.Injective f)
    (A : Ω → Prop) [DecidablePred A] (hA : ∀ i, A (f i)) : ∑ i, D.p (f i) ≤ D.Pr A := by
  unfold FiniteDesign.Pr FiniteDesign.E FiniteDesign.ind
  calc ∑ i, D.p (f i) = ∑ z ∈ univ.image f, D.p z :=
        (Finset.sum_image fun _ _ _ _ h => hf h).symm
    _ = ∑ z ∈ univ.image f, D.p z * (if A z then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun z hz => by
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
          simp [hA i]
    _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun z =>
        mul_nonneg (D.p_nonneg z) (by split_ifs <;> norm_num)

/-- [Adding a point to an event adds its mass](goal): `Pr B + p(z₀) ≤ Pr A` for [`B ⊆
A`](hyp:hBA), [`z₀ ∈ A`](hyp:hA), and [`z₀ ∉ B`](hyp:hB). -/
lemma Pr_add_p_le (A B : Ω → Prop) [DecidablePred A] [DecidablePred B] (hBA : ∀ z, B z → A z)
    (z0 : Ω) (hA : A z0) (hB : ¬ B z0) : D.Pr B + D.p z0 ≤ D.Pr A := by
  unfold FiniteDesign.Pr FiniteDesign.E FiniteDesign.ind
  rw [show D.p z0 = ∑ z, if z = z0 then D.p z else 0 by simp, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z _ => ?_
  have h0 := D.p_nonneg z
  by_cases hz : z = z0
  · subst hz; simp [hA, hB]
  · by_cases hBz : B z
    · simp [hz, hBz, hBA z hBz]
    · by_cases hAz : A z <;> simp [hz, hBz, hAz, h0]

end Mass

/-! ### The sequence -/

/-- The [number of locations](goal) in population `n`, `K = 2(n + 2) ≥ 4`. -/
noncomputable abbrev rareK (n : ℕ) : ℝ := (Fintype.card (WU (n + 1)) : ℝ)

lemma rareK_eq (n : ℕ) : rareK n = 2 * ((n : ℝ) + 2) := by
  rw [rareK, card_WU]; push_cast; ring

lemma four_le_rareK (n : ℕ) : 4 ≤ rareK n := by
  rw [rareK_eq]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

lemma rareP_pos (n : ℕ) (_ : WU (n + 1)) : 0 < 2 / rareK n := by
  have := four_le_rareK n; positivity

lemma rareP_le (n : ℕ) (_ : WU (n + 1)) : 2 / rareK n ≤ 1 - 1 / 2 := by
  have := four_le_rareK n
  rw [div_le_iff₀ (by linarith)]; linarith

/-- The [design with two locations treated on average](goal): `π_s = 2/K`. -/
noncomputable abbrev rareD (n : ℕ) : FiniteDesign (WU (n + 1) → Bool) :=
  bernSeq (C := fun n => WU (n + 1)) (fun n _ => 2 / rareK n) (by norm_num : (0 : ℝ) < 1 / 2)
    rareP_pos rareP_le n

/-- The [outcomes](goal): no treatment effect and baselines `±1` summing to zero. -/
abbrev rareY (n : ℕ) : WU (n + 1) → (WU (n + 1) → Bool) → ℝ := yW (bW (n + 1))

lemma rareP_nonneg (n : ℕ) : 0 ≤ 2 / rareK n := by
  have := four_le_rareK n; positivity

lemma rareP_lt_one (n : ℕ) : 2 / rareK n < 1 := by
  have := four_le_rareK n
  rw [div_lt_one (by linarith)]; linarith

lemma rareD_eq (n : ℕ) : rareD n = constD (2 / rareK n) (rareP_nonneg n) (rareP_lt_one n) := rfl

lemma tendsto_rareK : Tendsto rareK atTop atTop :=
  tendsto_card_WU.comp (tendsto_add_atTop_nat 1)

/-- [`(1 − 2/K)^K → e⁻²`](goal), the limit probability that no location is realized. -/
lemma tendsto_pow_rare : Tendsto (fun n => (1 - 2 / rareK n) ^ Fintype.card (WU (n + 1))) atTop
    (𝓝 (Real.exp (-2))) := by
  have hN : Tendsto (fun n => Fintype.card (WU (n + 1))) atTop atTop :=
    tendsto_natCast_atTop_iff.mp tendsto_rareK
  refine ((Real.tendsto_one_add_div_pow_exp (-2)).comp hN).congr fun n => ?_
  simp only [Function.comp]
  congr 1
  ring

lemma var_rare (n : ℕ) : (rareD n).Var (tauTilde (rareD n) wW (rareY n))
    = (2 * (1 - 2 / rareK n))⁻¹ := by
  have h := four_le_rareK n
  rw [rareD_eq, var_tauTilde_const _ _ _ _ (sum_bW (n + 1)) (rareP_pos n (0, true))
    (sq_bW (n + 1)), show (Fintype.card (WU (n + 1)) : ℝ) * (2 / rareK n) = 2 from
      mul_div_cancel₀ _ (by linarith)]

/-- [`|𝕀| Var τ̃ ≥ 1`](goal): Assumption 8(c) holds along the sequence. -/
lemma one_le_card_mul_var (n : ℕ) :
    1 ≤ rareK n * (rareD n).Var (tauTilde (rareD n) wW (rareY n)) := by
  have h := four_le_rareK n
  have h1 : 0 < 1 - 2 / rareK n := by linarith [rareP_lt_one n]
  have h2 := rareP_nonneg n
  rw [var_rare, ← div_eq_mul_inv, le_div_iff₀ (by linarith)]
  linarith

/-- The gap is [at least `1/4`](goal) when exactly one location is realized. -/
lemma quarter_le_gap (n : ℕ) (s : WU (n + 1)) :
    1 / 4 ≤ |tauHat (rareD n) wW (rareY n) (singleLoc s)
      - tauTilde (rareD n) wW (rareY n) (singleLoc s) - 0| := by
  have h := four_le_rareK n
  have hc : 2 ≤ Fintype.card (WU (n + 1)) := by
    have : (2 : ℝ) ≤ Fintype.card (WU (n + 1)) := by linarith
    exact_mod_cast this
  have hb : |bW (n + 1) s| = 1 := by unfold bW; split_ifs <;> norm_num
  rw [sub_zero, rareD_eq, gap_singleLoc _ _ _ _ (sum_bW (n + 1)) (rareP_pos n s) hc, abs_mul, hb,
    one_mul]
  refine le_trans ?_ (le_abs_self _)
  change 1 / 4 ≤ rareK n / (rareK n - 1) - (rareK n * (2 / rareK n) * (1 - 2 / rareK n))⁻¹
  generalize rareK n = K at h
  have e : (K * (2 / K) * (1 - 2 / K))⁻¹ = K / (2 * (K - 2)) := by
    have : K ≠ 0 := by linarith
    have : K - 2 ≠ 0 := by linarith
    field_simp
  rw [e, div_sub_div _ _ (by linarith) (by linarith), div_le_div_iff₀ (by norm_num) (by
    apply mul_pos <;> linarith)]
  nlinarith

/-- **Theorem 1(i) fails without a lower bound on `n̄(d)`.** For the sequence with `K = 2(n + 2)`
locations, one individual at each, `π_s = 2/K`, no treatment effect, and baselines `±1`:
[the probabilities lie in `(0, 1/2]`, the number of locations grows, the weights are in `[0, 1]`
and sum to one at each location, outcomes are bounded by one, no location has any effect at any
distance, and `|𝕀| Var τ̃ ≥ 1`, yet `τ̂ − τ̃` does not converge to zero in probability](goal). -/
theorem tauHat_sub_tauTilde_counterexample :
    (∀ n, 0 < 2 / rareK n ∧ 2 / rareK n ≤ 1 / 2)
      ∧ Tendsto rareK atTop atTop
      ∧ (∀ n (i s : WU (n + 1)), 0 ≤ wW i s ∧ wW i s ≤ 1)
      ∧ (∀ n (s : WU (n + 1)), ∑ i, wW i s = 1)
      ∧ (∀ n i z, |rareY n i z| ≤ 1)
      ∧ (∀ n (dist : WU (n + 1) → WU (n + 1) → ℝ) (d0 : ℝ), NoEffectBeyond dist d0 (rareY n))
      ∧ (∀ n, 1 ≤ rareK n * (rareD n).Var (tauTilde (rareD n) wW (rareY n)))
      ∧ ¬ FiniteDesign.TendstoInProb rareD
          (fun n z => tauHat (rareD n) wW (rareY n) z - tauTilde (rareD n) wW (rareY n) z)
          (fun _ => 0) := by
  refine ⟨fun n => ⟨rareP_pos n (0, true), (rareP_le n (0, true)).trans (by norm_num)⟩,
    tendsto_rareK, fun n i s => by unfold wW; split_ifs <;> norm_num, fun n s => sum_wW s,
    fun n i z => by unfold rareY yW bW; split_ifs <;> norm_num, fun n dist d0 i z s _ _ => rfl,
    one_le_card_mul_var, fun h => ?_⟩
  have hle : ∀ n, 2 * (1 - 2 / rareK n) ^ Fintype.card (WU (n + 1))
      ≤ (rareD n).Pr (fun z => 1 / 4 ≤ |tauHat (rareD n) wW (rareY n) z
        - tauTilde (rareD n) wW (rareY n) z - 0|) := fun n => by
    refine le_trans ?_ (sum_p_le_Pr (rareD n) singleLoc (fun s t hst => ?_) _
      (quarter_le_gap n))
    · have h4 := four_le_rareK n
      have hp := rareP_nonneg n
      have hq : 0 ≤ 1 - 2 / rareK n := by linarith [rareP_lt_one n]
      simp only [rareD_eq, constD_p_singleLoc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← mul_assoc, show (Fintype.card (WU (n + 1)) : ℝ) * (2 / rareK n) = 2 from
        mul_div_cancel₀ _ (by linarith)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq (by linarith) (Nat.sub_le _ _))
        (by norm_num)
    · have := congrFun hst s
      simpa [singleLoc] using this
  have := le_of_tendsto_of_tendsto' (tendsto_pow_rare.const_mul 2) (h (1 / 4) (by norm_num)) hle
  linarith [Real.exp_pos (-2)]

/-- **Theorem 1(v) fails without a lower bound on `n̄(d)`.** Along the sequence of
`tauHat_sub_tauTilde_counterexample`, [with the same regularity facts, `(τ̃ − τ_marg)/σ` does not
converge in distribution to `N(0, 1)`](goal): no location is realized with probability tending to
`e⁻²`, and then `τ̃ = τ_marg`. -/
theorem tauTilde_clt_counterexample :
    (∀ n, 0 < 2 / rareK n ∧ 2 / rareK n ≤ 1 / 2)
      ∧ Tendsto rareK atTop atTop
      ∧ (∀ n (i s : WU (n + 1)), 0 ≤ wW i s ∧ wW i s ≤ 1)
      ∧ (∀ n (s : WU (n + 1)), ∑ i, wW i s = 1)
      ∧ (∀ n i z, |rareY n i z| ≤ 1)
      ∧ (∀ n (dist : WU (n + 1) → WU (n + 1) → ℝ) (d0 : ℝ), NoEffectBeyond dist d0 (rareY n))
      ∧ (∀ n, 1 ≤ rareK n * (rareD n).Var (tauTilde (rareD n) wW (rareY n)))
      ∧ ¬ ∀ x : ℝ, Tendsto (fun n => (rareD n).Pr (fun z =>
          (tauTilde (rareD n) wW (rareY n) z - tauMarg (rareD n) wW (rareY n))
            / Real.sqrt ((rareD n).Var (tauTilde (rareD n) wW (rareY n))) ≤ x))
          atTop (𝓝 (ProbabilityTheory.stdNormalCDF x)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := tauHat_sub_tauTilde_counterexample
  refine ⟨h1, h2, h3, h4, h5, h6, h7, fun h => ?_⟩
  have key : ∀ x < 0, Real.exp (-2) ≤ ProbabilityTheory.stdNormalCDF 0
      - ProbabilityTheory.stdNormalCDF x := fun x hx => by
    refine le_of_tendsto_of_tendsto' tendsto_pow_rare ((h 0).sub (h x)) fun n => ?_
    have h0 : (tauTilde (rareD n) wW (rareY n) noLoc - tauMarg (rareD n) wW (rareY n))
        / Real.sqrt ((rareD n).Var (tauTilde (rareD n) wW (rareY n))) = 0 := by
      rw [rareD_eq, tauTilde_noLoc _ _ _ _ (sum_bW (n + 1)), tauMarg_const, sub_zero, zero_div]
    rw [le_sub_iff_add_le', ← constD_p_noLoc (U := WU (n + 1)) _ (rareP_nonneg n)
      (rareP_lt_one n), ← rareD_eq]
    exact Pr_add_p_le (rareD n) _ _ (fun z hz => le_trans hz hx.le) noLoc h0.le
      (by rw [h0]; exact not_le.mpr hx)
  have hlim : Tendsto (fun x => ProbabilityTheory.stdNormalCDF 0
      - ProbabilityTheory.stdNormalCDF x) (𝓝[<] (0 : ℝ)) (𝓝 0) := by
    have := (ProbabilityTheory.continuous_stdNormalCDF.tendsto 0).const_sub
      (ProbabilityTheory.stdNormalCDF 0)
    rw [sub_self] at this
    exact this.mono_left nhdsWithin_le_nhds
  have := ge_of_tendsto hlim (eventually_nhdsWithin_of_forall key)
  linarith [Real.exp_pos (-2)]

end ExperimentLib.Pollmann.RareTreatment
