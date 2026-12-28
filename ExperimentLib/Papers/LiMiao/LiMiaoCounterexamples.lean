module

public import ExperimentLib.Papers.LiMiao.LiMiaoVarianceBound
public import ExperimentLib.Papers.LiMiao.WitnessAsymptotic
public import ExperimentLib.Papers.LiMiao.WitnessMatching

/-!
# Li, Deng, Wang & Miao: the printed limits of Section 4 fail

Counterexamples to three limit statements of arXiv:2505.20780v2, Section 4. Each population meets
every assumption of the paper, including Assumption 5, and each limit comes from the paper's own
central limit theorem (Theorem 4, `pairHTb_clt_of_cube_rate`). See
`docs/notes/dyadic-proof-check.md`, sections 8.4 and 8.5.

* **Complete graph**, outcome `1` on every ordered pair, `p = 1/2`. With `T` the standardized
  `τ̂_HT`, on every assignment `σ̂² − σ² = 16 (3n − 5)(T² − 1)/n` (`varHat_allOnes_sub_var`) and
  `σ̂²(n − 1) − σ² = 8 ((4n − 5) T² − (3n − 4))/n` (`varHatAdj_allOnes_sub_var`).
  So `Pr(σ̂² ≥ σ²) → 2 (1 − Φ(1)) ≈ 0.317`, although every pair effect is `0 ≥ 0`
  (`varHat_nonneg_conservative_counterexample`, Section 4), and
  `Pr(σ̂²(n − 1) ≥ σ²) → 2 (1 − Φ(√3/2)) ≈ 0.386`
  (`varHatAdj_conservative_counterexample`, Theorem 6).
* **Perfect matching** on `2 (k + 1)²` units, outcome `1` on every matched pair under treatment and
  `−1` on `k + 1` of the pairs under control, `p = 1/2`. Then `σ̂² = (8/n) τ̂_HT`
  (`varHat_sparseY`), and at the printed scale `max_b n/d₂(b) = n (k + 1)` the error does not tend
  to `0` in probability (`varHat_printed_scale_counterexample`, Theorem 5).
-/

@[expose] public section

open scoped BigOperators
open Finset Filter Topology
open Causalean.Experimentation.DesignBased
open ProbabilityTheory (stdNormalCDF)

namespace ExperimentLib
namespace Dyadic

/-! ### Two-sided tails from a central limit theorem -/

/-- `Pr(T ≤ −s or T > s) = F(−s) + 1 − F(s)` for `s > 0`. -/
lemma Pr_two_sided {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω) (T : Ω → ℝ) {s : ℝ} (hs : 0 < s) :
    D.Pr (fun ω => T ω ≤ -s ∨ ¬ T ω ≤ s)
      = D.Pr (fun ω => T ω ≤ -s) + (1 - D.Pr (fun ω => T ω ≤ s)) := by
  have h1 : (1 : ℝ) = D.E (fun _ => 1) := (D.E_const 1).symm
  unfold FiniteDesign.Pr
  rw [h1]
  rw [← FiniteDesign.E_sub, ← FiniteDesign.E_add]
  refine D.E_congr fun ω => ?_
  unfold FiniteDesign.ind
  by_cases h : T ω ≤ -s
  · have h' : T ω ≤ s := by linarith
    simp [h, h']
  · by_cases h' : T ω ≤ s <;> simp [h, h']

/-- **Squared tails.** If [the CDFs of `Tₙ` converge pointwise to `Φ`](hyp:hT) and
[`rₙ → a²`](hyp:hr) with [`a > 0`](hyp:ha), then [`Pr(Tₙ² ≥ rₙ) → 2 (1 − Φ(a))`](goal). -/
theorem tendsto_Pr_le_sq {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)] (D : ∀ n, FiniteDesign (Ω n))
    (T : ∀ n, Ω n → ℝ)
    (hT : ∀ x : ℝ, Tendsto (fun n => (D n).Pr (fun ω => T n ω ≤ x)) atTop (𝓝 (stdNormalCDF x)))
    {r : ℕ → ℝ} {a : ℝ} (ha : 0 < a) (hr : Tendsto r atTop (𝓝 (a ^ 2))) :
    Tendsto (fun n => (D n).Pr (fun ω => r n ≤ T n ω ^ 2)) atTop
      (𝓝 (2 * (1 - stdNormalCDF a))) := by
  have hG : ∀ s, 0 < s → Tendsto (fun n => (D n).Pr (fun ω => T n ω ≤ -s ∨ ¬ T n ω ≤ s)) atTop
      (𝓝 (2 * (1 - stdNormalCDF s))) := fun s hs => by
    have h := (hT (-s)).add ((tendsto_const_nhds (x := (1 : ℝ))).sub (hT s))
    rw [ProbabilityTheory.stdNormalCDF_neg] at h
    have e : 1 - stdNormalCDF s + (1 - stdNormalCDF s) = 2 * (1 - stdNormalCDF s) := by ring
    rw [e] at h
    exact h.congr fun n => (Pr_two_sided (D n) (T n) hs).symm
  have hcont : Tendsto (fun s => 2 * (1 - stdNormalCDF s)) (𝓝 a) (𝓝 (2 * (1 - stdNormalCDF a))) :=
    ((continuous_const.sub ProbabilityTheory.continuous_stdNormalCDF).const_mul 2).tendsto a
  refine tendsto_order.2 ⟨fun l hl => ?_, fun u hu => ?_⟩
  · -- lower bound, from a point above `a`
    obtain ⟨s, hs1, hs2⟩ := (((hcont.eventually (lt_mem_nhds hl)).filter_mono
      nhdsWithin_le_nhds).and self_mem_nhdsWithin : ∀ᶠ s in 𝓝[>] a, _).exists
    have hs2 : a < s := hs2
    have hs0 : 0 < s := ha.trans hs2
    have hrs : ∀ᶠ n in atTop, r n < s ^ 2 :=
      hr.eventually (gt_mem_nhds (pow_lt_pow_left₀ hs2 ha.le two_ne_zero))
    filter_upwards [(hG s hs0).eventually (lt_mem_nhds hs1), hrs] with n h1 h2
    refine h1.trans_le (FiniteDesign.Pr_mono _ _ _ fun ω hω => ?_)
    rcases hω with h | h
    · nlinarith
    · push Not at h; nlinarith
  · -- upper bound, from a point below `a`
    have hev : ∀ᶠ s in 𝓝[<] a, (2 * (1 - stdNormalCDF s) < u ∧ s < a) ∧ 0 < s :=
      (((hcont.eventually (gt_mem_nhds hu)).filter_mono nhdsWithin_le_nhds).and
        self_mem_nhdsWithin).and ((lt_mem_nhds ha).filter_mono nhdsWithin_le_nhds)
    obtain ⟨s, ⟨hs1, hs2⟩, hs0⟩ := hev.exists
    have hrs : ∀ᶠ n in atTop, s ^ 2 < r n :=
      hr.eventually (lt_mem_nhds (pow_lt_pow_left₀ hs2 hs0.le two_ne_zero))
    filter_upwards [(hG s hs0).eventually (gt_mem_nhds hs1), hrs] with n h1 h2
    refine (FiniteDesign.Pr_mono _ _ _ fun ω hω => ?_).trans_lt h1
    by_contra hcon
    push Not at hcon
    have h3 : T n ω ^ 2 ≤ s ^ 2 := sq_le_sq' hcon.1.le hcon.2
    linarith

lemma two_mul_one_sub_cdf_lt_one {a : ℝ} (ha : 0 < a) : 2 * (1 - stdNormalCDF a) < 1 := by
  have := ProbabilityTheory.strictMono_stdNormalCDF ha
  rw [ProbabilityTheory.stdNormalCDF_zero] at this
  linarith

end Dyadic

namespace Witness
namespace Dyadic

open ExperimentLib.Dyadic

/-! ### The complete graph -/

section Complete

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- `∑_{j≠i} x_j = t − x_i`. -/
lemma sum_erase_eq_total (x : U → ℝ) (i : U) : ∑ j ∈ univ.erase i, x j = ∑ j, x j - x i := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; ring

/-- A star form with constant coefficients, at assignment indicators. -/
lemma starForm_const (a m β : ℝ) (x : U → ℝ) (hx : ∀ i, x i ^ 2 = x i) :
    starForm (fun _ => a) (fun _ _ => m) (fun _ _ => β) x
      = a * m ^ 2 * ((∑ i, x i) * (∑ i, x i - 1) ^ 2) + β * ((∑ i, x i) * (∑ i, x i - 1)) := by
  set t := ∑ i, x i
  have h : ∀ i, x i * starTerm (fun _ => a) (fun _ _ => m) (fun _ _ => β) x i
      = x i * (a * m ^ 2 * (t - 1) ^ 2 + β * (t - 1)) := fun i => by
    unfold starTerm
    rw [← Finset.sum_mul, ← Finset.sum_mul, sum_erase_eq_total]
    linear_combination (a * m ^ 2 * (x i - 2 * t + 1) - β) * hx i
  unfold starForm
  rw [Finset.sum_congr rfl fun i _ => h i, ← Finset.sum_mul]
  ring

/-- The number treated. -/
noncomputable def nTreat (z : U → Bool) : ℝ := ∑ i, treatInd i z

omit [DecidableEq U] in
lemma sum_ctrl (z : U → Bool) : ∑ i, (1 - treatInd i z) = (Fintype.card U : ℝ) - nTreat z := by
  unfold nTreat; rw [Finset.sum_sub_distrib]; simp

omit [Fintype U] [DecidableEq U] in
lemma pairS_allOnes (i j : U) (b : Bool) : pairS allOnes i j b = 2 := by
  unfold pairS allOnes; norm_num

lemma tauP_allOnes : tauP (allOnes : PairOut U) = 0 := by
  simp [tauP, pairMean, pairTau, allOnes]

/-- [`τ̂_HT = 4 (n − 1)(2t − n)/n`](goal) with `t` treated. -/
lemma pairHTb_allOnes (z : U → Bool) :
    pairHTb (fun _ => 1 / 2) allOnes z = 4 * ((Fintype.card U : ℝ) - 1)
      * (2 * nTreat z - Fintype.card U) / Fintype.card U := by
  have h : ∀ x : U → ℝ, (∀ i, x i ^ 2 = x i) →
      ∑ i, ∑ j ∈ univ.erase i, x i * x j = (∑ i, x i) * (∑ i, x i - 1) := fun x hx => by
    have h1 : ∀ i, ∑ j ∈ univ.erase i, x i * x j = x i * (∑ i, x i - 1) := fun i => by
      rw [← Finset.mul_sum, sum_erase_eq_total]
      linear_combination -hx i
    rw [Finset.sum_congr rfl fun i _ => h1 i, ← Finset.sum_mul]
  have hT := h (fun i => treatInd i z) fun i => treatInd_sq i z
  have hC := h (fun i => 1 - treatInd i z) fun i => ctrlInd_sq i z
  rw [sum_ctrl] at hC
  have e : pairHTb (fun _ => 1 / 2) allOnes z = 1 / (Fintype.card U : ℝ)
      * (4 * (∑ i, ∑ j ∈ univ.erase i, treatInd i z * treatInd j z)
        - 4 * ∑ i, ∑ j ∈ univ.erase i, (1 - treatInd i z) * (1 - treatInd j z)) := by
    unfold pairHTb pairHT pairMean
    congr 1
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    unfold bothT bothC allOnes
    ring
  rw [e, hT, hC]
  change 1 / (Fintype.card U : ℝ) * (4 * (nTreat z * (nTreat z - 1)) - _) = _
  ring

/-- The standardized pair estimator on the complete graph. -/
noncomputable def stdT (z : U → Bool) : ℝ :=
  (pairHTb (fun _ => 1 / 2) (allOnes : PairOut U) z - tauP (allOnes : PairOut U))
    / Real.sqrt ((bd (fun _ : U => (1 / 2 : ℝ)) half_pos' half_lt_one').Var
        (pairHTb (fun _ => 1 / 2) (allOnes : PairOut U)))

/-- [`T² = (2t − n)²/n`](goal). -/
lemma stdT_sq (h2 : 2 ≤ Fintype.card U) (z : U → Bool) :
    stdT z ^ 2 = (2 * nTreat z - Fintype.card U) ^ 2 / Fintype.card U := by
  have : Nonempty U := Fintype.card_pos_iff.mp (by omega)
  have hn : (2 : ℝ) ≤ Fintype.card U := by exact_mod_cast h2
  have hn0 : (Fintype.card U : ℝ) ≠ 0 := by positivity
  have hn1 : (Fintype.card U : ℝ) - 1 ≠ 0 := by linarith
  unfold stdT
  rw [div_pow, Real.sq_sqrt (FiniteDesign.Var_nonneg _ _), var_allOnes, pairHTb_allOnes,
    tauP_allOnes]
  field_simp
  ring

/-- **`σ̂²` on the complete graph**: [`σ̂² − σ² = 16 (3n − 5)(T² − 1)/n`](goal) on every
assignment. -/
theorem varHat_allOnes_sub_var (h2 : 2 ≤ Fintype.card U) (z : U → Bool) :
    varHat (fun _ => 1 / 2) allOnes z
        - (bd (fun _ : U => (1 / 2 : ℝ)) half_pos' half_lt_one').Var
          (pairHTb (fun _ => 1 / 2) (allOnes : PairOut U))
      = 16 * (3 * (Fintype.card U : ℝ) - 5) * (stdT z ^ 2 - 1) / Fintype.card U := by
  have : Nonempty U := Fintype.card_pos_iff.mp (by omega)
  have hn0 : (Fintype.card U : ℝ) ≠ 0 := by positivity
  rw [stdT_sq h2, var_allOnes, varHat_eq_gen]
  unfold varHatGen
  simp only [pairS_allOnes]
  rw [starForm_const _ _ _ _ fun i => treatInd_sq i z,
    starForm_const _ _ _ _ fun i => ctrlInd_sq i z, sum_ctrl]
  change 1 / (Fintype.card U : ℝ) ^ 2 * (_ * (nTreat z * (nTreat z - 1) ^ 2)
    + _ * (nTreat z * (nTreat z - 1)) + _) - _ = _
  field_simp
  ring

/-- **`σ̂²(n − 1)` on the complete graph**:
[`σ̂²(n − 1) − σ² = 8 ((4n − 5) T² − (3n − 4))/n`](goal) on every assignment. -/
theorem varHatAdj_allOnes_sub_var (h2 : 2 ≤ Fintype.card U) (z : U → Bool) :
    varHatAdj (fun _ => 1 / 2) ((Fintype.card U : ℝ) - 1) allOnes z
        - (bd (fun _ : U => (1 / 2 : ℝ)) half_pos' half_lt_one').Var
          (pairHTb (fun _ => 1 / 2) (allOnes : PairOut U))
      = 8 * ((4 * (Fintype.card U : ℝ) - 5) * stdT z ^ 2 - (3 * (Fintype.card U : ℝ) - 4))
        / Fintype.card U := by
  have : Nonempty U := Fintype.card_pos_iff.mp (by omega)
  have hn0 : (Fintype.card U : ℝ) ≠ 0 := by positivity
  rw [stdT_sq h2, var_allOnes, varHatAdj_eq_gen]
  unfold varHatGen
  simp only [pairS_allOnes]
  rw [starForm_const _ _ _ _ fun i => treatInd_sq i z,
    starForm_const _ _ _ _ fun i => ctrlInd_sq i z, sum_ctrl]
  change 1 / (Fintype.card U : ℝ) ^ 2 * (_ * (nTreat z * (nTreat z - 1) ^ 2)
    + _ * (nTreat z * (nTreat z - 1)) + _) - _ = _
  field_simp
  ring

lemma maxDeg_allOnes [Nonempty U] (b : Bool) :
    maxDeg (allOnes : PairOut U) b = Fintype.card U - 1 := by
  unfold maxDeg
  simp only [nbrD_allOnes]
  exact Finset.sup_const univ_nonempty _

lemma sqDeg_allOnes [Nonempty U] (b : Bool) :
    sqDeg (allOnes : PairOut U) b = ((Fintype.card U : ℝ) - 1) ^ 2 := by
  have hn : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold sqDeg
  simp only [nbrD_allOnes, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  push_cast [show 1 ≤ Fintype.card U from Fintype.card_pos]
  field_simp

end Complete

/-- [Assumption 5 on the complete graph](goal): its left side is `n^{-1/2}`. -/
lemma tendsto_varBalance_allOnes :
    Tendsto (fun n => varBalance (allOnes : PairOut (Fin (n + 2)))) atTop (𝓝 0) := by
  have h : ∀ n : ℕ, varBalance (allOnes : PairOut (Fin (n + 2)))
      = (Real.sqrt ((n : ℝ) + 2))⁻¹ := fun n => by
    have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    unfold varBalance
    simp only [maxDeg_allOnes, sqDeg_allOnes, Fintype.card_fin]
    have e : (((n + 2 : ℕ) : ℝ) - 1) = (n : ℝ) + 1 := by push_cast; ring
    have e2 : ((n + 2 - 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by
      rw [show n + 2 - 1 = n + 1 by omega]; push_cast; ring
    rw [e, e2, Real.sqrt_sq h1.le, max_self, div_self h1.ne', one_div]
    push_cast
    rfl
  simp only [h]
  exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
    (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop))

/-- **Section 4: nonnegative effects do not make `σ̂²` asymptotically conservative.** On the
complete graph with [`n + 2` units](goal), outcome `1` on every ordered pair, and `p = 1/2`:
outcomes are bounded by `1`, every pair effect is nonnegative (it is `0`), and Assumption 5 holds,
but `Pr(σ̂² ≥ σ²) → 2 (1 − Φ(1)) < 1`. -/
theorem varHat_nonneg_conservative_counterexample :
    (∀ (n : ℕ) (i j : Fin (n + 2)) (b : Bool), |(allOnes : PairOut (Fin (n + 2))) i j b b| ≤ 1)
    ∧ (∀ (n : ℕ) (i j : Fin (n + 2)), 0 ≤ pairTau (allOnes : PairOut (Fin (n + 2))) i j)
    ∧ Tendsto (fun n => varBalance (allOnes : PairOut (Fin (n + 2)))) atTop (𝓝 0)
    ∧ Tendsto (fun n => (bd (fun _ : Fin (n + 2) => (1 / 2 : ℝ)) half_pos' half_lt_one').Pr
        (fun z => (bd (fun _ : Fin (n + 2) => (1 / 2 : ℝ)) half_pos' half_lt_one').Var
            (pairHTb (fun _ => 1 / 2) (allOnes : PairOut (Fin (n + 2))))
          ≤ varHat (fun _ => 1 / 2) (allOnes : PairOut (Fin (n + 2))) z))
        atTop (𝓝 (2 * (1 - stdNormalCDF 1)))
    ∧ 2 * (1 - stdNormalCDF 1) < 1 := by
  refine ⟨fun n i j b => by simp [allOnes], fun n i j => by simp [pairTau, allOnes],
    tendsto_varBalance_allOnes, ?_, two_mul_one_sub_cdf_lt_one one_pos⟩
  have h := tendsto_Pr_le_sq
    (fun n => bd (fun _ : Fin (n + 2) => (1 / 2 : ℝ)) half_pos' half_lt_one')
    (fun n z => stdT z) witness_pairHTb_clt (r := fun _ => 1) one_pos (by simp)
  refine h.congr fun n => FiniteDesign.Pr_congr _ _ _ fun z => ?_
  have h2 : 2 ≤ Fintype.card (Fin (n + 2)) := by rw [Fintype.card_fin]; omega
  have hd := varHat_allOnes_sub_var h2 z
  have hn : (2 : ℝ) ≤ Fintype.card (Fin (n + 2)) := by exact_mod_cast h2
  have hpos : 0 < 16 * (3 * (Fintype.card (Fin (n + 2)) : ℝ) - 5) / Fintype.card (Fin (n + 2)) :=
    div_pos (by linarith) (by linarith)
  have hd' : varHat (fun _ => 1 / 2) allOnes z
      - (bd (fun _ : Fin (n + 2) => (1 / 2 : ℝ)) half_pos' half_lt_one').Var
          (pairHTb (fun _ => 1 / 2) (allOnes : PairOut (Fin (n + 2))))
      = 16 * (3 * (Fintype.card (Fin (n + 2)) : ℝ) - 5) / Fintype.card (Fin (n + 2))
        * (stdT z ^ 2 - 1) := by rw [hd]; ring
  constructor
  · intro hz
    have := mul_nonneg hpos.le (sub_nonneg.mpr hz)
    linarith
  · intro hz
    by_contra hcon
    push Not at hcon
    have := mul_neg_of_pos_of_neg hpos (sub_neg.mpr hcon)
    linarith

/-- **Theorem 6 as printed is false.** On the complete graph with [`n + 2` units](goal), outcome `1`
on every ordered pair, and `p = 1/2`: outcomes are bounded by `1`, `Δ = n + 1` is every unit's
degree in both arms, and Assumption 5 holds, but
`Pr(σ̂²(Δ) ≥ σ²) → 2 (1 − Φ(√3/2)) < 1`. -/
theorem varHatAdj_conservative_counterexample :
    (∀ (n : ℕ) (i j : Fin (n + 2)) (b : Bool), |(allOnes : PairOut (Fin (n + 2))) i j b b| ≤ 1)
    ∧ (∀ (n : ℕ) (i : Fin (n + 2)) (b : Bool), nbrD (allOnes : PairOut (Fin (n + 2))) i b = n + 1)
    ∧ Tendsto (fun n => varBalance (allOnes : PairOut (Fin (n + 2)))) atTop (𝓝 0)
    ∧ Tendsto (fun n : ℕ => (bd (fun _ : Fin (n + 2) => (1 / 2 : ℝ)) half_pos' half_lt_one').Pr
        (fun z => (bd (fun _ : Fin (n + 2) => (1 / 2 : ℝ)) half_pos' half_lt_one').Var
            (pairHTb (fun _ => 1 / 2) (allOnes : PairOut (Fin (n + 2))))
          ≤ varHatAdj (fun _ => 1 / 2) ((n : ℝ) + 1) (allOnes : PairOut (Fin (n + 2))) z))
        atTop (𝓝 (2 * (1 - stdNormalCDF (Real.sqrt 3 / 2))))
    ∧ 2 * (1 - stdNormalCDF (Real.sqrt 3 / 2)) < 1 := by
  have ha : 0 < Real.sqrt 3 / 2 := by positivity
  refine ⟨fun n i j b => by simp [allOnes],
    fun n i b => by rw [nbrD_allOnes, Fintype.card_fin]; omega,
    tendsto_varBalance_allOnes, ?_, two_mul_one_sub_cdf_lt_one ha⟩
  have hr : Tendsto (fun n : ℕ => (3 * ((n : ℝ) + 2) - 4) / (4 * ((n : ℝ) + 2) - 5)) atTop
      (𝓝 ((Real.sqrt 3 / 2) ^ 2)) := by
    have e : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 - 0 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [e]
    have h0 : Tendsto (fun n : ℕ => (4 * (4 * (n : ℝ) + 3))⁻¹) atTop (𝓝 0) := by
      refine tendsto_inv_atTop_zero.comp (Tendsto.const_mul_atTop (by norm_num) ?_)
      exact tendsto_atTop_add_const_right _ 3
        (Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop)
    refine ((tendsto_const_nhds (x := (3 / 4 : ℝ))).sub h0).congr fun n => ?_
    have h1 : (4 * (n : ℝ) + 3) ≠ 0 := by positivity
    have h2 : 4 * ((n : ℝ) + 2) - 5 = 4 * (n : ℝ) + 3 := by ring
    rw [h2]
    field_simp
    ring
  have h := tendsto_Pr_le_sq
    (fun n => bd (fun _ : Fin (n + 2) => (1 / 2 : ℝ)) half_pos' half_lt_one')
    (fun n z => stdT z) witness_pairHTb_clt ha hr
  refine h.congr fun n => FiniteDesign.Pr_congr _ _ _ fun z => ?_
  have h2 : 2 ≤ Fintype.card (Fin (n + 2)) := by rw [Fintype.card_fin]; omega
  have hd := varHatAdj_allOnes_sub_var h2 z
  have hcard : (Fintype.card (Fin (n + 2)) : ℝ) = (n : ℝ) + 2 := by
    rw [Fintype.card_fin]; push_cast; ring
  rw [hcard, show (n : ℝ) + 2 - 1 = (n : ℝ) + 1 by ring] at hd
  have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have h4 : 0 < 4 * ((n : ℝ) + 2) - 5 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  rw [div_le_iff₀ h4]
  set V := (bd (fun _ : Fin (n + 2) => (1 / 2 : ℝ)) half_pos' half_lt_one').Var
      (pairHTb (fun _ => 1 / 2) (allOnes : PairOut (Fin (n + 2))))
  rw [eq_div_iff hn.ne'] at hd
  constructor
  · intro hz
    by_contra hcon
    push Not at hcon
    have := mul_neg_of_neg_of_pos (sub_neg.mpr hcon) hn
    linarith
  · intro hz
    have := mul_nonneg (sub_nonneg.mpr hz) hn.le
    linarith

/-! ### A matching with few control outcomes -/

section Sparse

variable {M : ℕ} (m : ℕ)

/-- [Matched pairs only](goal): outcome `1` when the sender is treated; in control, `−1` on the
first `m` pairs and `0` on the others. -/
noncomputable def sparseY : PairOut (Fin M × Bool) := fun i j a _ =>
  if j = partner i then (if a then 1 else if i.1.val < m then -1 else 0) else 0

lemma pairS_sparseY (i j : Fin M × Bool) (b : Bool) :
    pairS (sparseY m) i j b = if j = partner i then
      (if b then 2 else if i.1.val < m then -2 else 0) else 0 := by
  unfold pairS sparseY
  by_cases h : j = partner i
  · have h' := (eq_partner_comm i j).mp h
    have h1 : j.1 = i.1 := by rw [h]; rfl
    rw [if_pos h, if_pos h', if_pos h, h1]
    cases b
    · by_cases hm : i.1.val < m <;> simp [hm]; norm_num
    · norm_num
  · rw [if_neg h, if_neg (fun h' => h ((eq_partner_comm i j).mpr h')), if_neg h, add_zero]

/-- A sum over partners has one term. -/
lemma sum_erase_partner (i : Fin M × Bool) (f : Fin M × Bool → ℝ)
    (hf : ∀ j, j ≠ partner i → f j = 0) : ∑ j ∈ univ.erase i, f j = f (partner i) :=
  Finset.sum_eq_single_of_mem _ (Finset.mem_erase.mpr ⟨partner_ne i, Finset.mem_univ _⟩)
    fun j _ hj => hf j hj

/-- **On this matching `σ̂² = (8/n) τ̂_HT`** on [every assignment](goal). -/
theorem varHat_sparseY (z : Fin M × Bool → Bool) :
    varHat (fun _ => 1 / 2) (sparseY m) z
      = 8 / (Fintype.card (Fin M × Bool) : ℝ) * pairHTb (fun _ => 1 / 2) (sparseY m) z := by
  have hobs0 : ∀ i j : Fin M × Bool, j ≠ partner i → obsS (sparseY m) i j z = 0 :=
    fun i j h => by
      unfold obsS sparseY
      rw [if_neg h, if_neg (fun h' => h ((eq_partner_comm i j).mpr h')), add_zero]
  unfold varHat pairHTb pairHT pairMean
  have h1 : ∀ i : Fin M × Bool, ∑ j ∈ univ.erase i,
      (1 / 2 * (bothT i j z / ((1 / 2 : ℝ) * (1 / 2)) ^ 2
          + bothC i j z / ((1 - 1 / 2) * (1 - 1 / 2)) ^ 2) * obsS (sparseY m) i j z ^ 2
        + ∑ k ∈ (univ.erase i).erase j,
          (triT i j k z / (1 / 2 * (1 / 2) * (1 / 2 * (1 / 2)))
            + triC i j k z / ((1 - 1 / 2) * (1 - 1 / 2) * ((1 - 1 / 2) * (1 - 1 / 2))))
          * (obsS (sparseY m) i j z * obsS (sparseY m) i k z))
      = 8 * ∑ j ∈ univ.erase i, (bothT i j z / ((1 / 2 : ℝ) * (1 / 2))
          - bothC i j z / ((1 - 1 / 2) * (1 - 1 / 2))) * sparseY m i j (z i) (z j) := fun i => by
    rw [sum_erase_partner i _ fun j hj => by
        rw [hobs0 i j hj]
        simp,
      sum_erase_partner i _ fun j hj => by
        unfold sparseY; rw [if_neg hj, mul_zero]]
    rw [Finset.sum_eq_zero fun k hk => by
      rw [hobs0 i k (Finset.ne_of_mem_erase hk), mul_zero, mul_zero], add_zero]
    have hp : i = partner (partner i) := (eq_partner_comm i (partner i)).mp rfl
    have hv : (partner i).1 = i.1 := rfl
    unfold obsS sparseY
    rw [if_pos rfl, if_pos hp, hv]
    unfold bothT bothC treatInd
    by_cases hm : i.1.val < m <;> cases z i <;> cases z (partner i) <;> simp [hm] <;> norm_num
  rw [Finset.sum_congr rfl fun i _ => h1 i, ← Finset.mul_sum]
  ring

/-- [`Var(τ̂_HT) ≥ 6/n`](goal) on this matching. -/
lemma var_sparseY_ge [NeZero M] :
    6 / (Fintype.card (Fin M × Bool) : ℝ)
      ≤ (bd (fun _ : Fin M × Bool => (1 / 2 : ℝ)) half_pos'' half_lt_one'').Var
        (pairHTb (fun _ => 1 / 2) (sparseY m)) := by
  have hn : (0 : ℝ) < Fintype.card (Fin M × Bool) := by exact_mod_cast Fintype.card_pos
  rw [var_pairHTb_hoeffding, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hterm : ∀ i : Fin M × Bool, (6 : ℝ) ≤
      (∑ j ∈ univ.erase i, mainCoef (fun _ => 1 / 2) (sparseY m) i j) ^ 2
          / ((1 / 2 : ℝ) * (1 - 1 / 2))
        + 1 / 2 * ∑ j ∈ univ.erase i, prodCoef (fun _ => 1 / 2) (sparseY m) i j ^ 2
          / ((1 / 2 : ℝ) * (1 - 1 / 2) * (1 / 2 * (1 - 1 / 2))) := fun i => by
    rw [sum_erase_partner i _ fun j hj => by
        unfold mainCoef; rw [pairS_sparseY, pairS_sparseY, if_neg hj, if_neg hj]; ring,
      sum_erase_partner i _ fun j hj => by
        unfold prodCoef; rw [pairS_sparseY, pairS_sparseY, if_neg hj, if_neg hj]; ring]
    unfold mainCoef prodCoef
    rw [pairS_sparseY, pairS_sparseY, if_pos rfl, if_pos rfl]
    by_cases hm : i.1.val < m <;> simp [hm] <;> norm_num
  have hs := Finset.sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin M × Bool))) => hterm i
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  calc 6 / (Fintype.card (Fin M × Bool) : ℝ)
      = 1 / (Fintype.card (Fin M × Bool) : ℝ) ^ 2 * ((Fintype.card (Fin M × Bool) : ℝ) * 6) := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)

lemma nbrD_sparseY (i : Fin M × Bool) (b : Bool) :
    nbrD (sparseY m) i b = if b then 1 else if i.1.val < m then 1 else 0 := by
  classical
  have h : (nbrD (sparseY m) i b : ℝ) = if b then 1 else if i.1.val < m then 1 else 0 := by
    rw [← sum_adjI, sum_erase_partner i _ fun j hj => by
      unfold adjI sparseY
      rw [if_neg hj, if_neg (fun h' => hj ((eq_partner_comm i j).mpr h'))]; simp]
    have hp : i = partner (partner i) := (eq_partner_comm i (partner i)).mp rfl
    have hv : (partner i).1 = i.1 := rfl
    unfold adjI sparseY
    rw [if_pos rfl, if_pos hp, hv]
    by_cases hm : i.1.val < m <;> cases b <;> simp [hm]
  have h' : (nbrD (sparseY m) i b : ℝ)
      = ((if b then 1 else if i.1.val < m then 1 else 0 : ℕ) : ℝ) := by
    rw [h]; push_cast; rfl
  exact_mod_cast h'

lemma nbrD_sparseY_le (i : Fin M × Bool) (b : Bool) : nbrD (sparseY m) i b ≤ 1 := by
  rw [nbrD_sparseY]; split_ifs <;> omega

lemma sqDeg_sparseY_true [NeZero M] : sqDeg (sparseY (M := M) m) true = 1 := by
  have hn : (Fintype.card (Fin M × Bool) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold sqDeg
  simp only [nbrD_sparseY, if_true, Nat.cast_one, one_pow, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]
  field_simp

lemma sqDeg_sparseY_false [NeZero M] (hm : m ≤ M) :
    sqDeg (sparseY (M := M) m) false = (m : ℝ) / M := by
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hs : ∑ k : Fin M, (if k.val < m then (1 : ℝ) else 0) = m := by
    rw [Fin.sum_univ_eq_sum_range (fun k => if k < m then (1 : ℝ) else 0) M, ← Finset.sum_filter]
    have : (Finset.range M).filter (fun k => k < m) = Finset.range m := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [this]; simp
  have hsq : ∀ i : Fin M × Bool, ((nbrD (sparseY m) i false : ℕ) : ℝ) ^ 2
      = if i.1.val < m then 1 else 0 := fun i => by
    rw [nbrD_sparseY]; by_cases h : i.1.val < m <;> simp [h]
  unfold sqDeg
  simp only [hsq, Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_add_distrib, hs]
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  push_cast
  field_simp
  ring

lemma sparseY_le (i j : Fin M × Bool) (b : Bool) : |sparseY m i j b b| ≤ 1 := by
  unfold sparseY; split_ifs <;> simp

end Sparse

/-- The [population of the Theorem 5 counterexample](goal): `(k + 1)²` matched pairs, `k + 1` of
them with a control outcome. -/
noncomputable def sparseSeq (k : ℕ) : PairOut (Fin ((k + 1) ^ 2) × Bool) := sparseY (k + 1)

instance (k : ℕ) : NeZero ((k + 1) ^ 2) := ⟨by positivity⟩

lemma card_sparse (k : ℕ) :
    (Fintype.card (Fin ((k + 1) ^ 2) × Bool) : ℝ) = 2 * ((k : ℝ) + 1) ^ 2 := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; push_cast; ring

lemma sqDeg_sparseSeq (k : ℕ) :
    sqDeg (sparseSeq k) true = 1 ∧ sqDeg (sparseSeq k) false = 1 / ((k : ℝ) + 1) := by
  refine ⟨sqDeg_sparseY_true _, ?_⟩
  unfold sparseSeq
  rw [sqDeg_sparseY_false _ (by nlinarith)]
  push_cast
  field_simp

/-- [Assumption 5 holds](goal): its left side is at most `(k + 1)^{-1/2}`. -/
lemma tendsto_varBalance_sparseSeq :
    Tendsto (fun k => varBalance (sparseSeq k)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun k : ℕ => (Real.sqrt ((k : ℝ) + 1))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
  refine squeeze_zero (fun k => ?_) (fun k => ?_) hlim
  · unfold varBalance; positivity
  · have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) k; linarith
    have hk0 : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    set s := Real.sqrt ((k : ℝ) + 1) with hs
    have hs2 : s * s = (k : ℝ) + 1 := Real.mul_self_sqrt hk0.le
    have hs1 : 1 ≤ s := by rw [hs]; exact Real.one_le_sqrt.mpr hk
    have hd : ∀ b, (maxDeg (sparseSeq k) b : ℝ) ≤ 1 := fun b => by
      exact_mod_cast Finset.sup_le fun i _ => nbrD_sparseY_le (k + 1) i b
    unfold varBalance
    rw [(sqDeg_sparseSeq k).1, (sqDeg_sparseSeq k).2, card_sparse, Real.sqrt_one, div_one,
      Real.sqrt_div zero_le_one, Real.sqrt_one, ← hs]
    have hmax : max (maxDeg (sparseSeq k) true : ℝ) ((maxDeg (sparseSeq k) false : ℝ) / (1 / s))
        ≤ s := by
      refine max_le ((hd true).trans hs1) ?_
      rw [div_div_eq_mul_div, div_one]
      calc _ ≤ 1 * s := mul_le_mul_of_nonneg_right (hd false) (by linarith)
        _ = s := one_mul s
    have hden : s * s ≤ Real.sqrt (2 * ((k : ℝ) + 1) ^ 2) := by
      rw [hs2]
      exact Real.le_sqrt_of_sq_le (by nlinarith)
    calc _ ≤ s / (s * s) := div_le_div₀ (by linarith) hmax (by positivity) hden
      _ = s⁻¹ := by field_simp

/-- The central limit theorem on this matching (Theorem 4 with `d_∞ = 1`). -/
lemma sparseSeq_clt : ∀ x : ℝ, Tendsto (fun k => (bd (fun _ : Fin ((k + 1) ^ 2) × Bool =>
      (1 / 2 : ℝ)) half_pos'' half_lt_one'').Pr (fun z =>
        (pairHTb (fun _ => 1 / 2) (sparseSeq k) z - tauP (sparseSeq k))
          / Real.sqrt ((bd (fun _ : Fin ((k + 1) ^ 2) × Bool => (1 / 2 : ℝ)) half_pos''
              half_lt_one'').Var (pairHTb (fun _ => 1 / 2) (sparseSeq k))) ≤ x))
      atTop (𝓝 (stdNormalCDF x)) := by
  have hV : ∀ k : ℕ, (1 / ((k : ℝ) + 1)) ^ 2 ≤ (bd (fun _ : Fin ((k + 1) ^ 2) × Bool =>
      (1 / 2 : ℝ)) half_pos'' half_lt_one'').Var (pairHTb (fun _ => 1 / 2) (sparseSeq k)) :=
    fun k => by
      refine le_trans ?_ (var_sparseY_ge (k + 1))
      rw [card_sparse, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg ((k : ℝ) + 1)]
  refine pairHTb_clt_of_cube_rate (U := fun k => Fin ((k + 1) ^ 2) × Bool) (fun k _ => 1 / 2)
    (fun k => half_pos'') (fun k => half_lt_one'') (1 / 2) (by norm_num) (fun _ _ => le_refl _)
    (fun _ _ => by norm_num) sparseSeq 1 (fun k i j b => sparseY_le (k + 1) i j b)
    (fun _ => 1) (fun k i b => nbrD_sparseY_le (k + 1) i b)
    (fun k => lt_of_lt_of_le (by positivity) (hV k)) ?_
  have hlim : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  refine squeeze_zero (fun k => by positivity) (fun k => ?_) hlim
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hs := Real.le_sqrt_of_sq_le (hV k)
  have hs3 := pow_le_pow_left₀ (by positivity) hs 3
  rw [card_sparse]
  calc _ ≤ ((1 : ℕ) : ℝ) ^ 3 / ((2 * ((k : ℝ) + 1) ^ 2) ^ 2 * (1 / ((k : ℝ) + 1)) ^ 3) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left hs3 (by positivity))
    _ = 1 / 4 * ((k : ℝ) + 1)⁻¹ := by field_simp; norm_num
    _ ≤ ((k : ℝ) + 1)⁻¹ := by
        have : 0 ≤ ((k : ℝ) + 1)⁻¹ := by positivity
        linarith

/-- **Theorem 5 as printed is false.** On `(k + 1)²` matched pairs with `p = 1/2`, outcome `1` under
treatment and `−1` on `k + 1` of the pairs under control, [outcomes are bounded by `1` and
Assumption 5 holds, but `max_b (n/d₂(b)) (σ̂² − σ² − bias)` does not tend to `0` in
probability](goal): for no `ε > 0` does `Pr(|·| ≥ ε)` tend to `0`. -/
theorem varHat_printed_scale_counterexample :
    (∀ k i j b, |sparseSeq k i j b b| ≤ 1)
    ∧ Tendsto (fun k => varBalance (sparseSeq k)) atTop (𝓝 0)
    ∧ ∀ ε : ℝ, 0 < ε → ¬ Tendsto (fun k => (bd (fun _ : Fin ((k + 1) ^ 2) × Bool => (1 / 2 : ℝ))
        half_pos'' half_lt_one'').Pr (fun z => ε ≤
          |max ((Fintype.card (Fin ((k + 1) ^ 2) × Bool) : ℝ) / sqDeg (sparseSeq k) true)
              ((Fintype.card (Fin ((k + 1) ^ 2) × Bool) : ℝ) / sqDeg (sparseSeq k) false)
            * (varHat (fun _ => 1 / 2) (sparseSeq k) z
              - (bd (fun _ : Fin ((k + 1) ^ 2) × Bool => (1 / 2 : ℝ)) half_pos''
                  half_lt_one'').Var (pairHTb (fun _ => 1 / 2) (sparseSeq k))
              - biasVarHat (sparseSeq k))|)) atTop (𝓝 0) := by
  refine ⟨fun k i j b => sparseY_le (k + 1) i j b, tendsto_varBalance_sparseSeq,
    fun ε hε hlim => ?_⟩
  have hle := le_of_tendsto_of_tendsto' (sparseSeq_clt (-ε)) hlim fun k =>
    FiniteDesign.Pr_mono _ _ _ fun z hz => ?_
  · exact absurd (ProbabilityTheory.stdNormalCDF_pos (-ε)) (not_lt.mpr hle)
  have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) k; linarith
  have hk0 : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  set D := bd (fun _ : Fin ((k + 1) ^ 2) × Bool => (1 / 2 : ℝ)) half_pos'' half_lt_one''
  set W := pairHTb (fun _ => 1 / 2) (sparseSeq k) z - tauP (sparseSeq k) with hW
  set sd := Real.sqrt (D.Var (pairHTb (fun _ => 1 / 2) (sparseSeq k)))
  set n := (Fintype.card (Fin ((k + 1) ^ 2) × Bool) : ℝ) with hndef
  have hn : 0 < n := by rw [hndef, card_sparse]; positivity
  -- the error is `(8/n) (τ̂ − τ)`
  have herr : varHat (fun _ => 1 / 2) (sparseSeq k) z
      - D.Var (pairHTb (fun _ => 1 / 2) (sparseSeq k)) - biasVarHat (sparseSeq k) = 8 / n * W := by
    have hb := bias_varHat (fun _ => 1 / 2) half_pos'' half_lt_one'' (sparseSeq k)
    have hE : D.E (varHat (fun _ => 1 / 2) (sparseSeq k)) = 8 / n * tauP (sparseSeq k) := by
      rw [← E_pairHT_bernoulli (fun _ => 1 / 2) half_pos'' half_lt_one'' (sparseSeq k),
        ← FiniteDesign.E_const_mul]
      exact D.E_congr fun z => varHat_sparseY (k + 1) z
    have hz' : varHat (fun _ => 1 / 2) (sparseSeq k) z
        = 8 / n * pairHTb (fun _ => 1 / 2) (sparseSeq k) z := varHat_sparseY (k + 1) z
    have hb' : D.E (varHat (fun _ => 1 / 2) (sparseSeq k))
        - D.Var (pairHTb (fun _ => 1 / 2) (sparseSeq k)) = biasVarHat (sparseSeq k) := hb
    rw [hW, mul_sub, ← hE, ← hz']
    linarith
  have hscale : max (n / sqDeg (sparseSeq k) true) (n / sqDeg (sparseSeq k) false)
      = n * ((k : ℝ) + 1) := by
    rw [(sqDeg_sparseSeq k).1, (sqDeg_sparseSeq k).2, div_one, div_div_eq_mul_div, div_one]
    exact max_eq_right (by nlinarith)
  have hsd : 1 / ((k : ℝ) + 1) ≤ sd := by
    refine Real.le_sqrt_of_sq_le (le_trans ?_ (var_sparseY_ge (k + 1)))
    rw [card_sparse, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg ((k : ℝ) + 1)]
  have hsd0 : 0 < sd := lt_of_lt_of_le (by positivity) hsd
  rw [herr, hscale, show n * ((k : ℝ) + 1) * (8 / n * W) = 8 * ((k : ℝ) + 1) * W by field_simp]
  have hW1 : W ≤ -ε * sd := (div_le_iff₀ hsd0).mp hz
  have h1 : 1 ≤ ((k : ℝ) + 1) * sd := by
    have := mul_le_mul_of_nonneg_left hsd hk0.le
    rwa [mul_one_div_cancel hk0.ne'] at this
  rw [← abs_neg]
  refine le_trans ?_ (le_abs_self _)
  have h2 := mul_le_mul_of_nonneg_left hW1 hk0.le
  have h3 := mul_le_mul_of_nonneg_left h1 hε.le
  nlinarith

end Dyadic
end Witness
end ExperimentLib
