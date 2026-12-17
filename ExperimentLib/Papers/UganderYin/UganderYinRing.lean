/-
M41c: Ugander & Yin (2023), Theorem 5.1 (the curse of large clusters), the limits
(arXiv:2009.02297, §5; proof in the appendix). Builds on M41b's exact finite-`n` variance.

* `tendsto_var_htExp_oDesign`: independent `p = 1/2` arms, `k ≥ 3` fixed, `n = k(m + 2)`,
  `m → ∞`: `Var τ̂ → (2a + τ)²/k + b² k (1 − cos(2π/k))/π²`. From
  `var_htExp_oDesign_eq` and `(P² + Q²)/m² → k² (1 − cos(2π/k))/(2π²)`
  (`tendsto_PQ`), via the closed forms of `∑_{j<m} cos(jh)`, `∑ sin(jh)` and
  `m sin(π/(k m)) → π/k` (`Real.sinc`).
* `Dc`: complete randomization, uniform over the arm vectors with exactly `k/2` treated arcs
  (`k` even). `E_Dc_perm` (exchangeability), `E_wv_Dc`, `E_wv_mul_Dc`
  (`E[wᶜ wᵈ] = −1/(4(k − 1))` off the diagonal). `ocDesign` mixes it with the uniform
  rotation. `ocDesign_expProb`: every unit has exposure probability
  `πc k m = 1/2 − k/(2(k − 1) m)`; `htExp_ocDesign`, `ocDesign_unbiased`.
* `Var_mainPart`: the part of the estimator linear in the arms has variance exactly
  `b² k² (P² + Q²)/(2(k − 1) Dn²)`, `Dn = k m πc`; the `a` terms cancel because the arcs'
  drift totals sum to zero (`sum_Sd_arcs`). The rest (the constant and `2τ ∑ wᶜ wᶜ⁺¹`) has
  variance at most `τ² k²/(4 Dn²)` (`Var_restPart_le`), and `Var_add_near`
  (`|Var(f + g) − Var f| ≤ t Var f + (1 + 1/t) Var g`) combines the two without fourth
  moments: `abs_var_htExp_ocDesign_sub_le` (finite `n`).
* `tendsto_var_htExp_ocDesign`: even `k ≥ 4` fixed, `m → ∞`:
  `Var τ̂ → b² k² (1 − cos(2π/k))/(π² (k − 1))`.
* Witnesses `tendsto_var_htExp_oDesign_four` (`(2a + τ)²/4 + 4b²/π²`),
  `tendsto_var_htExp_ocDesign_four` (`16 b²/(3π²)`), `four_arc_limits_pos`.

The theorem's limits are correct. In the appendix proof, the printed covariances
`Cov(μ̂(1), μ̂(0))` have the wrong sign (and, for complete randomization, a factor 2): with the
printed values `Var μ̂(1) + Var μ̂(0) − 2 Cov` gives `τ²/k` and a negative number, not the
stated limits. The values consistent with the printed variances and the stated limits are
`Cov → −[a(a + τ)/k + b² k (1 − cos(2π/k))/(4π²)]` and
`Cov → −b² k² (1 − cos(2π/k))/(4π² (k − 1))` (not formalized here).
-/
module

public import ExperimentLib.Statistics.DesignBased.Variance
public import ExperimentLib.Papers.UganderYin.UganderYinAsymptotic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

@[expose] public section

open scoped BigOperators Topology
open Finset Filter
open Causalean.Experimentation.DesignBased
open ExperimentLib.Statistics.DesignBased (uniformDesign E_uniformDesign)

namespace ExperimentLib

namespace UYCycle

/-! ### Limits of the arc totals -/

/-- `M sin(π/(k M)) → π/k`. -/
lemma tendsto_mul_sin (k : ℕ) (hk : 0 < k) :
    Tendsto (fun M : ℕ => (M : ℝ) * Real.sin (Real.pi / ((k * M : ℕ) : ℝ))) atTop
      (𝓝 (Real.pi / k)) := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have h0 : Tendsto (fun M : ℕ => (Real.pi / k) / (M : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have hs : Tendsto (fun M : ℕ => Real.sinc ((Real.pi / k) / (M : ℝ))) atTop (𝓝 1) := by
    have := (Real.continuous_sinc.tendsto 0).comp h0
    rwa [Real.sinc_zero] at this
  have := hs.const_mul (Real.pi / k)
  rw [mul_one] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with M hM
  have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  have hx : (Real.pi / k) / (M : ℝ) ≠ 0 := div_ne_zero (div_ne_zero Real.pi_ne_zero hk0) hM0
  simp only [Real.sinc_of_ne_zero hx]
  rw [show Real.pi / ((k * M : ℕ) : ℝ) = (Real.pi / k) / (M : ℝ) by push_cast; field_simp]
  field_simp

lemma abs_PcE_le (n m : ℕ) : |PcE n m| ≤ 2 := by
  unfold PcE
  rw [abs_div, abs_two, div_le_iff₀ two_pos]
  have := Real.abs_cos_le_one (ang n 0); have := Real.abs_cos_le_one (ang n (m - 1))
  have := Real.abs_cos_le_one (ang n m); have := Real.abs_cos_le_one (ang n (-1))
  have := abs_add_le (-Real.cos (ang n 0) - Real.cos (ang n (m - 1)) + Real.cos (ang n m))
    (Real.cos (ang n (-1)))
  have := abs_add_le (-Real.cos (ang n 0) - Real.cos (ang n (m - 1))) (Real.cos (ang n m))
  have := abs_sub (-Real.cos (ang n 0)) (Real.cos (ang n (m - 1)))
  have := abs_neg (Real.cos (ang n 0))
  linarith

lemma abs_QcE_le (n m : ℕ) : |QcE n m| ≤ 2 := by
  unfold QcE
  rw [abs_div, abs_two, div_le_iff₀ two_pos]
  have := Real.abs_sin_le_one (ang n 0); have := Real.abs_sin_le_one (ang n (m - 1))
  have := Real.abs_sin_le_one (ang n m); have := Real.abs_sin_le_one (ang n (-1))
  have := abs_add_le (-Real.sin (ang n 0) - Real.sin (ang n (m - 1)) + Real.sin (ang n m))
    (Real.sin (ang n (-1)))
  have := abs_add_le (-Real.sin (ang n 0) - Real.sin (ang n (m - 1))) (Real.sin (ang n m))
  have := abs_sub (-Real.sin (ang n 0)) (Real.sin (ang n (m - 1)))
  have := abs_neg (Real.sin (ang n 0))
  linarith

lemma tendsto_bdd_div {f : ℕ → ℝ} (hf : ∀ M, |f M| ≤ 2) :
    Tendsto (fun M : ℕ => f M / (M : ℝ)) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat 2)
  filter_upwards [eventually_ge_atTop 1] with M hM
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (hf M) hM0.le

lemma ang_eq_two_mul (n : ℕ) (j : ℝ) : ang n j = 2 * j * (Real.pi / n) := by
  unfold ang; ring

/-- The closed form of the arc cosine sum, as a function of `h = π/(k M)`. -/
lemma sum_cos_arc (k M : ℕ) (hk : 0 < k) (hM : 0 < M) :
    2 * Real.sin (Real.pi / ((k * M : ℕ) : ℝ)) * ∑ j ∈ range M, Real.cos (ang (k * M) j)
      = Real.sin (2 * Real.pi / k - Real.pi / ((k * M : ℕ) : ℝ))
        + Real.sin (Real.pi / ((k * M : ℕ) : ℝ)) := by
  have h := two_sin_mul_sum_cos (Real.pi / ((k * M : ℕ) : ℝ)) M
  simp only [← ang_eq_two_mul] at h
  rw [h]
  congr 2
  have : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  push_cast; field_simp

lemma sum_sin_arc (k M : ℕ) (hk : 0 < k) (hM : 0 < M) :
    2 * Real.sin (Real.pi / ((k * M : ℕ) : ℝ)) * ∑ j ∈ range M, Real.sin (ang (k * M) j)
      = Real.cos (Real.pi / ((k * M : ℕ) : ℝ))
        - Real.cos (2 * Real.pi / k - Real.pi / ((k * M : ℕ) : ℝ)) := by
  have h := two_sin_mul_sum_sin (Real.pi / ((k * M : ℕ) : ℝ)) M
  simp only [← ang_eq_two_mul] at h
  rw [h]
  congr 2
  have : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  push_cast; field_simp

lemma tendsto_h (k : ℕ) :
    Tendsto (fun M : ℕ => Real.pi / ((k * M : ℕ) : ℝ)) atTop (𝓝 0) := by
  have := tendsto_const_div_atTop_nhds_zero_nat (Real.pi / k)
  refine this.congr fun M => ?_
  push_cast
  rw [div_div]

/-- **The normalized cosine coefficient.** `P/M → sin(2π/k)/(2π/k)`. -/
lemma tendsto_Pc (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun M : ℕ => Pc (k * M) M / M) atTop
      (𝓝 (Real.sin (2 * Real.pi / k) / (2 * (Real.pi / k)))) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hA : Tendsto (fun M : ℕ => Real.sin (2 * Real.pi / k - Real.pi / ((k * M : ℕ) : ℝ))
      + Real.sin (Real.pi / ((k * M : ℕ) : ℝ))) atTop (𝓝 (Real.sin (2 * Real.pi / k))) := by
    have h1 := ((Real.continuous_sin.tendsto _).comp
      ((tendsto_h k).const_sub (2 * Real.pi / k)))
    have h2 := (Real.continuous_sin.tendsto _).comp (tendsto_h k)
    have := h1.add h2
    simpa [Function.comp, Real.sin_zero] using this
  have hB := (tendsto_mul_sin k (by omega)).const_mul 2
  have hpk : 2 * (Real.pi / k) ≠ 0 := by positivity
  have := (hA.div hB hpk).add (tendsto_bdd_div (f := fun M => PcE (k * M) M)
    fun M => abs_PcE_le _ _)
  rw [add_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with M hM
  have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  have hs : Real.sin (Real.pi / ((k * M : ℕ) : ℝ)) ≠ 0 := by
    have := sin_pi_mul_div_pos (n := k * M) (ℓ := 1) one_pos (by nlinarith)
    rw [Nat.cast_one, mul_one] at this
    exact this.ne'
  have e := sum_cos_arc k M (by omega) (by omega)
  unfold Pc
  rw [add_div]
  congr 1
  simp only [Pi.div_apply]
  rw [← e]
  field_simp

/-- **The normalized sine coefficient.** `Q/M → (1 − cos(2π/k))/(2π/k)`. -/
lemma tendsto_Qc (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun M : ℕ => Qc (k * M) M / M) atTop
      (𝓝 ((1 - Real.cos (2 * Real.pi / k)) / (2 * (Real.pi / k)))) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hA : Tendsto (fun M : ℕ => Real.cos (Real.pi / ((k * M : ℕ) : ℝ))
      - Real.cos (2 * Real.pi / k - Real.pi / ((k * M : ℕ) : ℝ))) atTop
      (𝓝 (1 - Real.cos (2 * Real.pi / k))) := by
    have h1 := ((Real.continuous_cos.tendsto _).comp
      ((tendsto_h k).const_sub (2 * Real.pi / k)))
    have h2 := (Real.continuous_cos.tendsto _).comp (tendsto_h k)
    have := h2.sub h1
    simpa [Function.comp, Real.cos_zero] using this
  have hB := (tendsto_mul_sin k (by omega)).const_mul 2
  have hpk : 2 * (Real.pi / k) ≠ 0 := by positivity
  have := (hA.div hB hpk).add (tendsto_bdd_div (f := fun M => QcE (k * M) M)
    fun M => abs_QcE_le _ _)
  rw [add_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with M hM
  have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  have hs : Real.sin (Real.pi / ((k * M : ℕ) : ℝ)) ≠ 0 := by
    have := sin_pi_mul_div_pos (n := k * M) (ℓ := 1) one_pos (by nlinarith)
    rw [Nat.cast_one, mul_one] at this
    exact this.ne'
  have e := sum_sin_arc k M (by omega) (by omega)
  unfold Qc
  rw [add_div]
  congr 1
  simp only [Pi.div_apply]
  rw [← e]
  field_simp

/-- **The arc totals' energy.** `(P² + Q²)/M² → k² (1 − cos(2π/k))/(2π²)`. -/
lemma tendsto_PQ (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun M : ℕ => (Pc (k * M) M / M) ^ 2 + (Qc (k * M) M / M) ^ 2) atTop
      (𝓝 (k ^ 2 * (1 - Real.cos (2 * Real.pi / k)) / (2 * Real.pi ^ 2))) := by
  have := ((tendsto_Pc k hk).pow 2).add ((tendsto_Qc k hk).pow 2)
  convert this using 2
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have := Real.sin_sq_add_cos_sq (2 * Real.pi / k)
  field_simp
  linear_combination (-1 : ℝ) * this

/-! ### Independent randomization -/

lemma tendsto_var_indep_formula (k : ℕ) (hk : 3 ≤ k) (a b τ : ℝ) :
    Tendsto (fun M : ℕ => ((M : ℝ) ^ 2 * (2 * a + τ) ^ 2
        + 2 * b ^ 2 * (Pc (k * M) M ^ 2 + Qc (k * M) M ^ 2) + τ ^ 2) / (k * ((M : ℝ) - 1) ^ 2))
      atTop
        (𝓝 ((2 * a + τ) ^ 2 / k + b ^ 2 * k * (1 - Real.cos (2 * Real.pi / k)) / Real.pi ^ 2)) := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hinv : Tendsto (fun M : ℕ => 1 / (M : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 1
  have hnum := (((tendsto_PQ k (by omega)).const_mul (2 * b ^ 2)).const_add
    ((2 * a + τ) ^ 2)).add ((hinv.pow 2).const_mul (τ ^ 2))
  have hden := ((hinv.const_sub 1).pow 2).const_mul (k : ℝ)
  have key := hnum.div hden (by simp [hk0])
  have hL : ((2 * a + τ) ^ 2 + 2 * b ^ 2 * (k ^ 2 * (1 - Real.cos (2 * Real.pi / k))
        / (2 * Real.pi ^ 2)) + τ ^ 2 * 0 ^ 2) / (k * (1 - 0) ^ 2)
      = (2 * a + τ) ^ 2 / k + b ^ 2 * k * (1 - Real.cos (2 * Real.pi / k)) / Real.pi ^ 2 := by
    have := Real.pi_ne_zero
    field_simp
    ring
  rw [hL] at key
  refine key.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with M hM
  have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  have hM1 : (M : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  simp only [Pi.div_apply]
  field_simp

/-- **Theorem 5.1, independent randomization.** On the cycle with [`k ≥ 3` arcs](hyp:hk) of
`m + 2` units, the drift baseline `a + b sin(2π i/n)` and [effect `τ`](hyp:a,b,τ), under a
random oracle `k`-partition with independent `p = 1/2` arms, as `m → ∞` [the variance of the HT
estimator of the GATE tends to `(2a + τ)²/k + b² k (1 − cos(2π/k))/π²`](goal). -/
theorem tendsto_var_htExp_oDesign (k : ℕ) [NeZero k] (hk : 3 ≤ k) (a b τ : ℝ) :
    Tendsto (fun m : ℕ => (oDesign (k := k) (m := m + 2)).Var
        (htExp oDesign oAssign (fullExp (cycleG (k * (m + 2))) true)
          (fullExp (cycleG (k * (m + 2))) false)
          (limResp (cycleG (k * (m + 2))) (sinBase a b (k * (m + 2))) τ))) atTop
      (𝓝 ((2 * a + τ) ^ 2 / k + b ^ 2 * k * (1 - Real.cos (2 * Real.pi / k)) / Real.pi ^ 2)) := by
  have := (tendsto_var_indep_formula k hk a b τ).comp (tendsto_add_atTop_nat 2)
  refine this.congr fun m => ?_
  rw [var_htExp_oDesign_eq hk (by omega : 2 ≤ m + 2) a b τ]
  rfl

/-! ### Generic variance facts -/

section Generic

variable {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω)

lemma abs_two_mul_le {t : ℝ} (ht : 0 < t) (F G : ℝ) : |2 * F * G| ≤ t * F ^ 2 + G ^ 2 / t := by
  have e1 : t * F ^ 2 + G ^ 2 / t + 2 * F * G = (t * F + G) ^ 2 / t := by field_simp; ring
  have e2 : t * F ^ 2 + G ^ 2 / t - 2 * F * G = (t * F - G) ^ 2 / t := by field_simp; ring
  have h1 : 0 ≤ (t * F + G) ^ 2 / t := by positivity
  have h2 : 0 ≤ (t * F - G) ^ 2 / t := by positivity
  rw [abs_le]
  constructor <;> linarith

/-- **Perturbation of a variance.** For [any `t > 0`](hyp:ht) and [random variables `f`,
`g`](hyp:f,g), [`|Var(f + g) − Var f| ≤ t Var f + (1 + 1/t) Var g`](goal). -/
lemma Var_add_near (f g : Ω → ℝ) {t : ℝ} (ht : 0 < t) :
    |D.Var (fun z => f z + g z) - D.Var f| ≤ t * D.Var f + (1 + 1 / t) * D.Var g := by
  have hV : D.Var (fun z => f z + g z)
      = D.E (fun z => ((f z - D.E f) + (g z - D.E g)) ^ 2) := by
    unfold FiniteDesign.Var
    rw [FiniteDesign.E_add]
    exact D.E_congr fun z => by ring
  rw [hV, abs_le]
  unfold FiniteDesign.Var
  set F := fun z => f z - D.E f
  set G := fun z => g z - D.E g
  have hpt : ∀ z, |2 * F z * G z| ≤ t * F z ^ 2 + G z ^ 2 / t := fun z => abs_two_mul_le ht _ _
  constructor
  · have := FiniteDesign.E_mono D
      (X := fun z => F z ^ 2 + (-t * F z ^ 2 + (-(1 + 1 / t)) * G z ^ 2))
      (Y := fun z => (F z + G z) ^ 2) fun z => by
        have := (abs_le.mp (hpt z)).1
        have : 0 ≤ G z ^ 2 := sq_nonneg _
        have e1 : (F z + G z) ^ 2 = F z ^ 2 + 2 * F z * G z + G z ^ 2 := by ring
        have e2 : F z ^ 2 + (-t * F z ^ 2 + (-(1 + 1 / t)) * G z ^ 2)
            = F z ^ 2 - t * F z ^ 2 - G z ^ 2 - G z ^ 2 / t := by ring
        rw [e1, e2]
        linarith
    rw [FiniteDesign.E_add, FiniteDesign.E_add, FiniteDesign.E_const_mul,
      FiniteDesign.E_const_mul] at this
    linarith
  · have := FiniteDesign.E_mono D (X := fun z => (F z + G z) ^ 2)
      (Y := fun z => F z ^ 2 + (t * F z ^ 2 + (1 + 1 / t) * G z ^ 2)) fun z => by
        have := (abs_le.mp (hpt z)).2
        have e1 : (F z + G z) ^ 2 = F z ^ 2 + 2 * F z * G z + G z ^ 2 := by ring
        have e2 : F z ^ 2 + (t * F z ^ 2 + (1 + 1 / t) * G z ^ 2)
            = F z ^ 2 + t * F z ^ 2 + G z ^ 2 + G z ^ 2 / t := by ring
        rw [e1, e2]
        linarith
    rw [FiniteDesign.E_add, FiniteDesign.E_add, FiniteDesign.E_const_mul,
      FiniteDesign.E_const_mul] at this
    linarith

end Generic

/-! ### Complete randomization of the arcs -/

section Complete

variable {k : ℕ}

/-- The [number of treated clusters](goal) under [the arms `z`](hyp:z). -/
def nTreat (z : Fin k → Bool) : ℕ := (univ.filter fun c => z c = true).card

/-- The [number of balanced arm vectors](goal), with exactly `k/2` of the [`k`](hyp:k) clusters
treated. -/
def nBal (k : ℕ) : ℕ := (univ.filter fun z : Fin k → Bool => 2 * nTreat z = k).card

lemma nBal_pos (hk : Even k) : 0 < nBal k := by
  obtain ⟨l, hl⟩ := hk
  obtain ⟨t, -, ht⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Fin k))) (n := l)
    (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  refine Finset.card_pos.mpr ⟨fun c => decide (c ∈ t),
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  have : nTreat (fun c => decide (c ∈ t)) = l := by
    unfold nTreat
    simp only [decide_eq_true_eq]
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter, ht]
  rw [this]
  omega

/-- §5's [complete randomization](goal) of [an even number `k`](hyp:hk) of clusters at
`p = 1/2`: uniform over the arm vectors with exactly `k/2` treated clusters. (A uniformly random
pairing of the clusters with one fair coin per pair gives the same law.) -/
noncomputable def Dc (k : ℕ) (hk : Even k) : FiniteDesign (Fin k → Bool) where
  p z := if 2 * nTreat z = k then 1 / (nBal k : ℝ) else 0
  p_nonneg z := by split_ifs <;> positivity
  p_sum := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have : (nBal k : ℝ) ≠ 0 := by exact_mod_cast (nBal_pos hk).ne'
    unfold nBal at this ⊢
    field_simp

lemma Dc_p (hk : Even k) (z : Fin k → Bool) :
    (Dc k hk).p z = if 2 * nTreat z = k then 1 / (nBal k : ℝ) else 0 := rfl

lemma E_Dc_congr (hk : Even k) {f g : (Fin k → Bool) → ℝ}
    (h : ∀ z, 2 * nTreat z = k → f z = g z) : (Dc k hk).E f = (Dc k hk).E g := by
  unfold FiniteDesign.E
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Dc_p]
  split_ifs with hz
  · rw [h z hz]
  · simp

/-- Relabel the clusters by [a permutation](hyp:σ) ([the relabeling](goal)). -/
def permArms (σ : Equiv.Perm (Fin k)) : (Fin k → Bool) ≃ (Fin k → Bool) where
  toFun z := fun c => z (σ c)
  invFun z := fun c => z (σ.symm c)
  left_inv z := by funext c; simp
  right_inv z := by funext c; simp

lemma nTreat_perm (σ : Equiv.Perm (Fin k)) (z : Fin k → Bool) :
    nTreat (fun c => z (σ c)) = nTreat z := by
  unfold nTreat
  rw [Finset.card_filter, Finset.card_filter]
  exact Equiv.sum_comp σ (fun c => if z c = true then 1 else 0)

/-- **Exchangeability.** Complete randomization is invariant under [relabeling the clusters by
any permutation](hyp:σ): [`E[f(z ∘ σ)] = E[f(z)]`](goal) for [any `f`](hyp:f). -/
lemma E_Dc_perm (hk : Even k) (σ : Equiv.Perm (Fin k)) (f : (Fin k → Bool) → ℝ) :
    (Dc k hk).E (fun z => f (fun c => z (σ c))) = (Dc k hk).E f := by
  unfold FiniteDesign.E
  calc ∑ z, (Dc k hk).p z * f (fun c => z (σ c))
      = ∑ z, (Dc k hk).p (permArms σ z) * f (permArms σ z) :=
        Finset.sum_congr rfl fun z _ => by
          rw [Dc_p, Dc_p]
          change _ = (if 2 * nTreat (fun c => z (σ c)) = k then _ else _) * _
          rw [nTreat_perm]
          rfl
    _ = ∑ z, (Dc k hk).p z * f z := Equiv.sum_comp (permArms σ) (fun z => (Dc k hk).p z * f z)

lemma sum_wv_bal (z : Fin k → Bool) (hz : 2 * nTreat z = k) : ∑ c, wv c z = 0 := by
  have h1 : ∑ c, treatInd c z = (nTreat z : ℝ) := by
    unfold nTreat treatInd
    rw [Finset.card_filter]
    push_cast
    rfl
  have h2 : (2 : ℝ) * nTreat z = k := by exact_mod_cast hz
  unfold wv
  rw [Finset.sum_sub_distrib, h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  linarith

lemma abs_wv (c : Fin k) (z : Fin k → Bool) : |wv c z| = 1 / 2 := by
  unfold wv treatInd; split_ifs <;> norm_num

/-- Under complete randomization [each centered arm has mean zero](goal). -/
lemma E_wv_Dc (hk : Even k) (c : Fin k) : (Dc k hk).E (wv c) = 0 := by
  have hk0 : (k : ℝ) ≠ 0 := by
    have := c.pos; exact_mod_cast (show k ≠ 0 by omega)
  have hsym : ∀ d, (Dc k hk).E (wv d) = (Dc k hk).E (wv c) := fun d => by
    rw [← E_Dc_perm hk (Equiv.swap c d) (wv d)]
    refine (Dc k hk).E_congr fun z => ?_
    simp [wv, treatInd, Equiv.swap_apply_right]
  have hsum : ∑ d, (Dc k hk).E (wv d) = 0 := by
    rw [← FiniteDesign.E_sum, E_Dc_congr hk (g := fun _ => 0) fun z hz => sum_wv_bal z hz,
      FiniteDesign.E_const]
  simp only [hsym, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  exact (mul_eq_zero.mp hsum).resolve_left hk0

/-- **Second moments under complete randomization.** For [`k ≥ 2` clusters](hyp:hk2),
[`E[wᶜ wᵈ] = (k 1[c = d] − 1)/(4(k − 1))`](goal): `1/4` on the diagonal and `−1/(4(k − 1))`
off it. -/
lemma E_wv_mul_Dc (hk : Even k) (hk2 : 2 ≤ k) (c d : Fin k) :
    (Dc k hk).E (fun z => wv c z * wv d z)
      = ((k : ℝ) * (if c = d then 1 else 0) - 1) / (4 * ((k : ℝ) - 1)) := by
  have hk1 : (k : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    linarith
  by_cases hcd : c = d
  · subst hcd
    rw [FiniteDesign.E_congr _ (wv_sq c), FiniteDesign.E_const]
    simp only [↓reduceIte]
    field_simp
  · simp only [hcd, ↓reduceIte]
    set M := (Dc k hk).E (fun z => wv c z * wv d z)
    have hsym : ∀ e, e ≠ c → (Dc k hk).E (fun z => wv c z * wv e z) = M := fun e he => by
      rw [← E_Dc_perm hk (Equiv.swap d e) (fun z => wv c z * wv e z)]
      refine (Dc k hk).E_congr fun z => ?_
      simp [wv, treatInd, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne hcd (Ne.symm he)]
    have hall : ∀ e, (Dc k hk).E (fun z => wv c z * wv e z)
        = M + (if e = c then 1 / 4 - M else 0) := fun e => by
      by_cases he : e = c
      · subst he
        rw [FiniteDesign.E_congr _ (wv_sq e), FiniteDesign.E_const]
        simp only [↓reduceIte]; ring
      · rw [hsym e he]
        simp only [he, ↓reduceIte, add_zero]
    have hsum : ∑ e, (Dc k hk).E (fun z => wv c z * wv e z) = 0 := by
      rw [← FiniteDesign.E_sum, E_Dc_congr hk (g := fun _ => 0) fun z hz => by
        rw [← Finset.mul_sum, sum_wv_bal z hz, mul_zero], FiniteDesign.E_const]
    simp only [hall, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
    field_simp
    linarith

lemma E_tx_Dc (hk : Even k) (x : Bool) (c : Fin k) : (Dc k hk).E (tx x c) = 1 / 2 := by
  rw [show tx x c = fun z => 1 / 2 + sgnB x * wv c z from funext (tx_eq x c),
    FiniteDesign.E_add, FiniteDesign.E_const, FiniteDesign.E_const_mul, E_wv_Dc]
  ring

lemma E_tx_mul_Dc (hk : Even k) (hk2 : 2 ≤ k) (x : Bool) {c d : Fin k} (hcd : c ≠ d) :
    (Dc k hk).E (fun z => tx x c z * tx x d z) = ((k : ℝ) - 2) / (4 * ((k : ℝ) - 1)) := by
  have hk1 : (k : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    linarith
  simp only [tx_eq]
  have e : (fun z => (1 / 2 + sgnB x * wv c z) * (1 / 2 + sgnB x * wv d z))
      = fun z => 1 / 4 + (sgnB x / 2 * wv c z + (sgnB x / 2 * wv d z
        + sgnB x ^ 2 * (wv c z * wv d z))) := by funext z; ring
  rw [e, FiniteDesign.E_add, FiniteDesign.E_add, FiniteDesign.E_add, FiniteDesign.E_const,
    FiniteDesign.E_const_mul, FiniteDesign.E_const_mul, FiniteDesign.E_const_mul, E_wv_Dc,
    E_wv_Dc, E_wv_mul_Dc hk hk2]
  simp only [hcd, ↓reduceIte]
  have : sgnB x ^ 2 = 1 := by cases x <;> simp [sgnB]
  rw [this]
  field_simp
  ring

end Complete


/-! ### The RGCR design with complete randomization -/

section CompleteRing

variable {k m : ℕ}

lemma E_expPoly_Dc [NeZero k] [NeZero m] (hk : Even k) (hk3 : 3 ≤ k) (hm : 2 ≤ m) (x : Bool)
    (c : Fin k) (j : Fin m) :
    (Dc k hk).E (expPoly x c j)
      = 1 / 2 - (if j = j0 then (k : ℝ) / (4 * ((k : ℝ) - 1)) else 0)
        - (if j = j1 then (k : ℝ) / (4 * ((k : ℝ) - 1)) else 0) := by
  have hk1 : (k : ℝ) - 1 ≠ 0 := by
    have : (3 : ℝ) ≤ k := by exact_mod_cast hk3
    linarith
  have h1 := one_ne_zero_fin (k := k) (by omega)
  have hc1 : c ≠ c + 1 := ne_add_one (by omega) c
  have hc2 : c ≠ c - 1 := fun h => h1 (by simpa using congrArg (c - ·) h)
  have h01 := j0_ne_j1 hm
  unfold expPoly
  by_cases a0 : j = j0
  · simp only [a0, h01, ↓reduceIte, mul_one]
    rw [E_tx_mul_Dc hk (by omega) x hc2]
    field_simp
    ring
  · by_cases a1 : j = j1
    · simp only [a1, Ne.symm h01, ↓reduceIte, mul_one]
      rw [E_tx_mul_Dc hk (by omega) x hc1]
      field_simp
      ring
    · simp only [a0, a1, ↓reduceIte, mul_one]
      rw [E_tx_Dc]
      ring

/-- §5's [RGCR design with complete randomization](goal): a uniformly random rotation of the
oracle partition, then complete randomization of the `k` arcs at `p = 1/2`, for [an even number
of arcs](hyp:hk). -/
noncomputable def ocDesign [NeZero m] (hk : Even k) : FiniteDesign (Fin m × (Fin k → Bool)) :=
  mixDesign (uniformDesign (Fin m)) fun _ => Dc k hk

/-- The [exposure probability under complete randomization](goal),
`1/2 − k/(2(k − 1) m)`, for [`k` arcs of `m` units](hyp:k,m). -/
noncomputable def πc (k m : ℕ) : ℝ := 1 / 2 - ((k : ℝ) / (2 * ((k : ℝ) - 1))) / m

lemma πc_pos (hk4 : 4 ≤ k) (hm : 2 ≤ m) : 0 < πc k m := by
  unfold πc
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk4
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hk1 : (0 : ℝ) < k - 1 := by linarith
  rw [sub_pos, div_div, div_lt_iff₀ (by positivity)]
  nlinarith

/-- **Exposure probabilities under complete randomization.** On the cycle with [an even number
`k ≥ 4` of arcs of `m ≥ 2` units](hyp:hk,hk4,hm), [every unit is exposed to either arm with
probability `πc k m = 1/2 − k/(2(k − 1) m)`](goal): the end units of an arc need two adjacent
arcs in the same arm, probability `(k − 2)/(4(k − 1))`. -/
theorem ocDesign_expProb [NeZero k] [NeZero m] (hk : Even k) (hk4 : 4 ≤ k) (hm : 2 ≤ m)
    (x : Bool) (i : ZMod (k * m)) :
    expProb (ocDesign hk) oAssign (fullExp (cycleG (k * m)) x) i = πc k m := by
  unfold expProb
  rw [ocDesign, Pr_mixDesign, E_uniformDesign, Fintype.card_fin]
  have hu : ∀ r : Fin m, (Dc k hk).Pr (fun z => fullExp (cycleG (k * m)) x i (oAssign (r, z)))
      = 1 / 2 - (if offOf (i - rot r) = j0 then (k : ℝ) / (4 * ((k : ℝ) - 1)) else 0)
        - (if offOf (i - rot r) = j1 then (k : ℝ) / (4 * ((k : ℝ) - 1)) else 0) := by
    intro r
    have hi : pos (arcOf (i - rot r)) (offOf (i - rot r)) + rot r = i := by
      rw [pos_arcOf_offOf]; ring
    rw [← E_expPoly_Dc hk (by omega) hm x (arcOf (i - rot r)) (offOf (i - rot r))]
    refine FiniteDesign.E_congr _ fun z => ?_
    have := expInd_oAssign r (arcOf (i - rot r)) (offOf (i - rot r)) x z
    rw [hi] at this
    rw [← this]; rfl
  rw [Finset.sum_congr rfl fun r _ => hu r]
  simp only [Finset.sum_sub_distrib, sum_rot_ite, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have : (m : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne m)
  have hk1 : (k : ℝ) - 1 ≠ 0 := by
    have : (4 : ℝ) ≤ k := by exact_mod_cast hk4
    linarith
  unfold πc
  field_simp
  ring

/-- **The estimator under one rotation, complete randomization.** With [an even number `k ≥ 4`
of arcs of `m ≥ 2` units](hyp:hk,hk4,hm), the HT estimator is [`1/(k m πc)` times the
numerator](goal) at [rotation `r` and arms `z`](hyp:r,z). -/
theorem htExp_ocDesign [NeZero k] [NeZero m] (hk : Even k) (hk4 : 4 ≤ k) (hm : 2 ≤ m)
    (β : ZMod (k * m) → ℝ) (τ : ℝ) (r : Fin m) (z : Fin k → Bool) :
    htExp (ocDesign hk) oAssign (fullExp (cycleG (k * m)) true) (fullExp (cycleG (k * m)) false)
        (limResp (cycleG (k * m)) β τ) (r, z)
      = 1 / (k * m * πc k m) * htNumerator (Bof β r) τ z := by
  rw [htExp_eq_sum_htUnit (ocDesign hk) oAssign _ _ _ (limResp_spec _ β τ)]
  simp only [htUnit, ocDesign_expProb hk hk4 hm, limResp_const]
  rw [sum_units r]
  simp only [expInd_oAssign, ZMod.card]
  unfold htNumerator Bof
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
  have h0 : (m : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne m)
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne k)
  have hπ : πc k m ≠ 0 := (πc_pos hk4 hm).ne'
  simp only [↓reduceIte, Bool.false_eq_true]
  push_cast
  field_simp
  ring

/-- **Unbiasedness under complete randomization.** With [an even number `k ≥ 4` of arcs of
`m ≥ 2` units](hyp:hk,hk4,hm), [the HT estimator has mean `τ`](goal), the GATE of [the drift
response](hyp:a,b,τ). -/
theorem ocDesign_unbiased [NeZero k] [NeZero m] (hk : Even k) (hk4 : 4 ≤ k) (hm : 2 ≤ m)
    (a b τ : ℝ) :
    (ocDesign hk).E (htExp (ocDesign hk) oAssign (fullExp (cycleG (k * m)) true)
        (fullExp (cycleG (k * m)) false) (limResp (cycleG (k * m)) (sinBase a b (k * m)) τ))
      = τ := by
  have hπ : πc k m ≠ 0 := (πc_pos hk4 hm).ne'
  rw [E_htExp _ _ _ _ _ (limResp_spec _ _ τ) (fun i => by rw [ocDesign_expProb hk hk4 hm]; exact hπ)
    (fun i => by rw [ocDesign_expProb hk hk4 hm]; exact hπ), gate_limResp]

lemma sum_trig_arcs (hk : 2 ≤ k) (φ : ℝ) :
    (∑ c : Fin k, Real.sin (2 * (c : ℕ) * (Real.pi * ((1 : ℕ) : ℝ) / k) + φ) = 0) ∧
    (∑ c : Fin k, Real.cos (2 * (c : ℕ) * (Real.pi * ((1 : ℕ) : ℝ) / k) + φ) = 0) := by
  have hs := sum_sin_full (n := k) (ℓ := 1) one_pos (by omega)
  have hc := sum_cos_full (n := k) (ℓ := 1) one_pos (by omega)
  constructor
  · rw [Fin.sum_univ_eq_sum_range
      (fun c : ℕ => Real.sin (2 * (c : ℝ) * (Real.pi * ((1 : ℕ) : ℝ) / k) + φ)) k]
    simp only [Real.sin_add, Finset.sum_add_distrib, ← Finset.sum_mul, hs, hc]
    ring
  · rw [Fin.sum_univ_eq_sum_range
      (fun c : ℕ => Real.cos (2 * (c : ℝ) * (Real.pi * ((1 : ℕ) : ℝ) / k) + φ)) k]
    simp only [Real.cos_add, Finset.sum_sub_distrib, ← Finset.sum_mul, hs, hc]
    ring

/-- The drift totals of the `k` arcs of [one rotation](hyp:r) [sum to zero](goal). -/
lemma sum_Sd_arcs [NeZero k] [NeZero m] (hk : 2 ≤ k) (r : Fin m) :
    ∑ c : Fin k, Sd (k * m) m ((c.val * m + r.val : ℕ) : ℝ) = 0 := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne k)
  have h0 : (m : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne m)
  have e : ∀ c : Fin k, ang (k * m) ((c.val * m + r.val : ℕ) : ℝ)
      = 2 * ((c : ℕ) : ℝ) * (Real.pi * ((1 : ℕ) : ℝ) / k) + ang (k * m) r.val := by
    intro c; unfold ang; push_cast; field_simp
  simp only [Sd_eq, e, Finset.sum_add_distrib, ← Finset.mul_sum,
    (sum_trig_arcs hk (ang (k * m) r.val)).1, (sum_trig_arcs hk (ang (k * m) r.val)).2]
  ring

lemma quad_E_Dc (hk : Even k) (hk2 : 2 ≤ k) (C : Fin k → ℝ) :
    (Dc k hk).E (fun z => (∑ c, C c * wv c z) ^ 2)
      = (k * ∑ c, C c ^ 2 - (∑ c, C c) ^ 2) / (4 * ((k : ℝ) - 1)) := by
  have hpt : ∀ z, (∑ c, C c * wv c z) ^ 2 = ∑ c, ∑ d, C c * C d * (wv c z * wv d z) := by
    intro z
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
  rw [FiniteDesign.E_congr _ hpt]
  simp only [FiniteDesign.E_sum, FiniteDesign.E_const_mul, E_wv_mul_Dc hk hk2]
  have e : ∀ c d : Fin k,
    C c * C d * (((k : ℝ) * (if c = d then 1 else 0) - 1) / (4 * ((k : ℝ) - 1)))
      = (k / (4 * ((k : ℝ) - 1))) * (if c = d then C c * C d else 0)
        - (1 / (4 * ((k : ℝ) - 1))) * (C c * C d) := by
    intro c d; split_ifs <;> ring
  simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]
  rw [sq (∑ c, C c), Finset.sum_mul]
  simp only [sq]
  ring

lemma quad_id (C : Fin k → ℝ) (μ : ℝ) (h : ∑ c, C c = k * μ) :
    k * ∑ c, C c ^ 2 - (∑ c, C c) ^ 2 = k * ∑ c, (C c - μ) ^ 2 := by
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h]
  ring

lemma sum_Sd_sq (hk : 3 ≤ k) (hm : 2 ≤ m) :
    ∑ r : Fin m, ∑ c : Fin k, Sd (k * m) m ((c.val * m + r.val : ℕ) : ℝ) ^ 2
      = ((k * m : ℕ) : ℝ) * ((Pc (k * m) m ^ 2 + Qc (k * m) m ^ 2) / 2) := by
  set F : ℕ → ℝ := fun s => (0 + Pc (k * m) m * Real.sin (ang (k * m) s)
    + Qc (k * m) m * Real.cos (ang (k * m) s)) ^ 2 with hF
  calc ∑ r : Fin m, ∑ c : Fin k, Sd (k * m) m ((c.val * m + r.val : ℕ) : ℝ) ^ 2
      = ∑ r : Fin m, ∑ c : Fin k, F (c.val * m + r.val) :=
        Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by
          rw [hF, Sd_eq]; ring
    _ = ∑ c : Fin k, ∑ r : Fin m, F (c.val * m + r.val) := Finset.sum_comm
    _ = ∑ s ∈ range (k * m), F s := sum_fin_prod_range F
    _ = _ := by rw [hF, sum_sq_trig (by nlinarith)]; ring

/-- The [part of the estimator linear in the centered arms](goal), for [scale `Dn`](hyp:Dn) and
[the drift response](hyp:a,b,τ). -/
noncomputable def mainPart [NeZero k] [NeZero m] (a b τ Dn : ℝ) (ω : Fin m × (Fin k → Bool)) :
    ℝ :=
  1 / Dn * ∑ c, coefC (Bof (sinBase a b (k * m)) ω.1) τ c * wv c ω.2

/-- The [rest of the estimator](goal): the constant and the adjacent-pair products, for
[scale `Dn`, constant `K0` and effect `τ`](hyp:Dn,K0,τ). -/
noncomputable def restPart [NeZero k] (τ Dn K0 : ℝ) (z : Fin k → Bool) : ℝ :=
  1 / Dn * (K0 + 2 * τ * ∑ c, wv c z * wv (c + 1) z)

/-- **The variance of the linear part.** Under complete randomization with [an even number
`k ≥ 4` of arcs of `m ≥ 2` units](hyp:hk,hk4,hm), [its variance is
`b² k² (P² + Q²)/(2 (k − 1) Dn²)`](goal), whatever [`a`, `τ` and `Dn`](hyp:a,τ,Dn). -/
theorem Var_mainPart [NeZero k] [NeZero m] (hk : Even k) (hk4 : 4 ≤ k) (hm : 2 ≤ m)
    (a b τ Dn : ℝ) :
    (ocDesign hk).Var (mainPart (k := k) (m := m) a b τ Dn)
      = b ^ 2 * k ^ 2 * (Pc (k * m) m ^ 2 + Qc (k * m) m ^ 2) / (2 * ((k : ℝ) - 1) * Dn ^ 2) := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne k)
  have h0 : (m : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne m)
  have hk1 : (k : ℝ) - 1 ≠ 0 := by
    have : (4 : ℝ) ≤ k := by exact_mod_cast hk4
    linarith
  set C : Fin m → Fin k → ℝ := fun r c => coefC (Bof (sinBase a b (k * m)) r) τ c with hC
  have hmean : ∀ r, (Dc k hk).E (fun z => ∑ c, C r c * wv c z) = 0 := fun r => by
    rw [FiniteDesign.E_sum]
    simp only [FiniteDesign.E_const_mul, E_wv_Dc, mul_zero, Finset.sum_const_zero]
  have hcv : ∀ r, (Dc k hk).Var (fun z => mainPart (k := k) (m := m) a b τ Dn (r, z))
      = (1 / Dn) ^ 2 * (b ^ 2 * k * (∑ c : Fin k, Sd (k * m) m ((c.val * m + r.val : ℕ) : ℝ) ^ 2)
          / ((k : ℝ) - 1)) := by
    intro r
    unfold mainPart
    rw [FiniteDesign.Var_const_mul, FiniteDesign.Var_eq]
    change _ * ((Dc k hk).E (fun z => (∑ c, C r c * wv c z) ^ 2)
      - ((Dc k hk).E (fun z => ∑ c, C r c * wv c z)) ^ 2) = _
    rw [hmean, quad_E_Dc hk (by omega)]
    have hCr : ∀ c, C r c = m * (2 * a + τ) + 2 * b * Sd (k * m) m ((c.val * m + r.val : ℕ) : ℝ) :=
      fun c => coefC_sin (by omega) a b τ r c
    rw [quad_id (C r) (m * (2 * a + τ)) (by
      simp only [hCr, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [sum_Sd_arcs (k := k) (by omega) r]
      ring)]
    simp only [hCr, add_sub_cancel_left, mul_pow, ← Finset.mul_sum]
    field_simp
    ring
  rw [ocDesign, var_mixDesign]
  have hz : (uniformDesign (Fin m)).Var
      (fun r => (Dc k hk).E (fun z => mainPart (k := k) (m := m) a b τ Dn (r, z))) = 0 := by
    have : (fun r => (Dc k hk).E (fun z => mainPart (k := k) (m := m) a b τ Dn (r, z)))
        = fun _ => 0 := by
      funext r
      unfold mainPart
      rw [FiniteDesign.E_const_mul]
      change 1 / Dn * (Dc k hk).E (fun z => ∑ c, C r c * wv c z) = 0
      rw [hmean, mul_zero]
    rw [this]
    simp [FiniteDesign.Var]
  rw [hz, add_zero]
  simp only [hcv]
  rw [E_uniformDesign, Fintype.card_fin, ← Finset.mul_sum, ← Finset.sum_div, ← Finset.mul_sum,
    sum_Sd_sq (by omega) hm]
  push_cast
  field_simp

lemma abs_sum_adj_le [NeZero k] (z : Fin k → Bool) :
    |∑ c, wv c z * wv (c + 1) z| ≤ k / 4 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  simp only [abs_mul, abs_wv, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

/-- **The rest is small.** [Its variance is at most `τ² k²/(4 Dn²)`](goal), for [any design on
the rotations and arms](hyp:D). -/
lemma Var_restPart_le [NeZero k] (D : FiniteDesign (Fin m × (Fin k → Bool))) (τ Dn K0 : ℝ) :
    D.Var (fun ω => restPart τ Dn K0 ω.2) ≤ τ ^ 2 * k ^ 2 / (4 * Dn ^ 2) := by
  refine (Statistics.DesignBased.Var_le_E_sq_sub D _ (1 / Dn * K0)).trans ?_
  refine (FiniteDesign.E_mono D (Y := fun _ => τ ^ 2 * k ^ 2 / (4 * Dn ^ 2)) fun ω => ?_).trans
    (le_of_eq (FiniteDesign.E_const _ _))
  unfold restPart
  have h := abs_sum_adj_le ω.2
  have hsq : (∑ c, wv c ω.2 * wv (c + 1) ω.2) ^ 2 ≤ ((k : ℝ) / 4) ^ 2 := by
    rw [sq_le_sq, abs_of_nonneg (by positivity : (0 : ℝ) ≤ k / 4)]
    exact h
  have e : (1 / Dn * (K0 + 2 * τ * ∑ c, wv c ω.2 * wv (c + 1) ω.2) - 1 / Dn * K0) ^ 2
      = 4 * (τ / Dn) ^ 2 * (∑ c, wv c ω.2 * wv (c + 1) ω.2) ^ 2 := by ring
  have e2 : τ ^ 2 * k ^ 2 / (4 * Dn ^ 2) = 4 * (τ / Dn) ^ 2 * ((k : ℝ) / 4) ^ 2 := by
    by_cases hD : Dn = 0
    · simp [hD]
    · field_simp
  rw [e, e2]
  exact mul_le_mul_of_nonneg_left hsq (by positivity)

/-- The estimator splits as [the linear part plus the rest](goal). -/
lemma htExp_ocDesign_split [NeZero k] [NeZero m] (hk : Even k) (hk4 : 4 ≤ k) (hm : 2 ≤ m)
    (a b τ : ℝ) (ω : Fin m × (Fin k → Bool)) :
    htExp (ocDesign hk) oAssign (fullExp (cycleG (k * m)) true) (fullExp (cycleG (k * m)) false)
        (limResp (cycleG (k * m)) (sinBase a b (k * m)) τ) ω
      = mainPart a b τ (k * m * πc k m) ω
        + restPart τ (k * m * πc k m) (k * τ * (m - 1) / 2) ω.2 := by
  obtain ⟨r, z⟩ := ω
  rw [htExp_ocDesign hk hk4 hm, htNumerator_eq hm]
  unfold mainPart restPart
  ring

/-- **Theorem 5.1, complete randomization, finite `n`.** On the cycle with [an even number
`k ≥ 4` of arcs of `m ≥ 2` units](hyp:hk,hk4,hm), the drift baseline and [effect
`τ`](hyp:a,b,τ), for [every `t > 0`](hyp:ht), [the variance of the HT estimator is within
`t A + (1 + 1/t) B` of `A = b² k² (P² + Q²)/(2 (k − 1) Dn²)`](goal), where `Dn = k m πc` and
`B = τ² k²/(4 Dn²)`. -/
theorem abs_var_htExp_ocDesign_sub_le [NeZero k] [NeZero m] (hk : Even k) (hk4 : 4 ≤ k)
    (hm : 2 ≤ m) (a b τ : ℝ) {t : ℝ} (ht : 0 < t) :
    |(ocDesign hk).Var (htExp (ocDesign hk) oAssign (fullExp (cycleG (k * m)) true)
        (fullExp (cycleG (k * m)) false) (limResp (cycleG (k * m)) (sinBase a b (k * m)) τ))
      - b ^ 2 * k ^ 2 * (Pc (k * m) m ^ 2 + Qc (k * m) m ^ 2)
          / (2 * ((k : ℝ) - 1) * (k * m * πc k m) ^ 2)|
      ≤ t * (b ^ 2 * k ^ 2 * (Pc (k * m) m ^ 2 + Qc (k * m) m ^ 2)
          / (2 * ((k : ℝ) - 1) * (k * m * πc k m) ^ 2))
        + (1 + 1 / t) * (τ ^ 2 * k ^ 2 / (4 * (k * m * πc k m) ^ 2)) := by
  rw [(ocDesign (m := m) hk).Var_congr (htExp_ocDesign_split hk hk4 hm a b τ)]
  have h := Var_add_near (ocDesign (m := m) hk) (mainPart (k := k) (m := m) a b τ (k * m * πc k m))
    (fun ω => restPart τ (k * m * πc k m) (k * τ * (m - 1) / 2) ω.2) ht
  rw [Var_mainPart hk hk4 hm] at h
  have hr := Var_restPart_le (ocDesign (m := m) hk) τ (k * m * πc k m) (k * τ * (m - 1) / 2)
  have ht' : 0 ≤ 1 + 1 / t := by positivity
  have := mul_le_mul_of_nonneg_left hr ht'
  linarith

/-! #### The limit -/

lemma tendsto_πc (k : ℕ) : Tendsto (fun M : ℕ => πc k M) atTop (𝓝 (1 / 2)) := by
  have := (tendsto_const_div_atTop_nhds_zero_nat ((k : ℝ) / (2 * ((k : ℝ) - 1)))).const_sub
    (1 / 2 : ℝ)
  rw [sub_zero] at this
  exact this

lemma tendsto_A_complete (k : ℕ) (hk : 4 ≤ k) (b : ℝ) :
    Tendsto (fun M : ℕ => b ^ 2 * k ^ 2 * ((Pc (k * M) M / M) ^ 2 + (Qc (k * M) M / M) ^ 2)
        / (2 * ((k : ℝ) - 1) * (k * πc k M) ^ 2)) atTop
      (𝓝 (b ^ 2 * k ^ 2 * (1 - Real.cos (2 * Real.pi / k)) / (Real.pi ^ 2 * (k - 1)))) := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hk1 : (k : ℝ) - 1 ≠ 0 := by
    have : (4 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hnum := (tendsto_PQ k (by omega)).const_mul (b ^ 2 * k ^ 2)
  have hden := ((tendsto_πc k).const_mul (k : ℝ)).pow 2 |>.const_mul (2 * ((k : ℝ) - 1))
  have key := hnum.div hden (by simp [hk0, hk1])
  convert key using 2
  have := Real.pi_ne_zero
  field_simp

lemma tendsto_err_complete (k : ℕ) (hk : 4 ≤ k) (b τ : ℝ) :
    Tendsto (fun M : ℕ => b ^ 2 * k ^ 2 * ((Pc (k * M) M / M) ^ 2 + (Qc (k * M) M / M) ^ 2)
        / (2 * ((k : ℝ) - 1) * (k * πc k M) ^ 2) * (1 / M)
        + τ ^ 2 * k ^ 2 * ((1 / M) * (1 / M + 1)) / (4 * (k * πc k M) ^ 2)) atTop (𝓝 0) := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hinv : Tendsto (fun M : ℕ => 1 / (M : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 1
  have h1 := (tendsto_A_complete k hk b).mul hinv
  have h2 := ((hinv.mul (hinv.add_const 1)).const_mul (τ ^ 2 * k ^ 2)).div
    ((((tendsto_πc k).const_mul (k : ℝ)).pow 2).const_mul 4) (by simp [hk0])
  have := h1.add h2
  simp only [mul_zero, zero_mul, zero_div, add_zero] at this
  exact this

/-- **Theorem 5.1, complete randomization.** On the cycle with [an even number `k ≥ 4` of
arcs](hyp:hk,hk4) of `m + 2` units, the drift baseline `a + b sin(2π i/n)` and [effect
`τ`](hyp:a,b,τ), under a random oracle `k`-partition with complete randomization of the arcs at
`p = 1/2`, as `m → ∞` [the variance of the HT estimator of the GATE tends to
`b² k² (1 − cos(2π/k))/(π² (k − 1))`](goal), which does not depend on `a` or `τ`. -/
theorem tendsto_var_htExp_ocDesign (k : ℕ) [NeZero k] (hk : Even k) (hk4 : 4 ≤ k)
    (a b τ : ℝ) :
    Tendsto (fun m : ℕ => (ocDesign (k := k) (m := m + 2) hk).Var
        (htExp (ocDesign hk) oAssign (fullExp (cycleG (k * (m + 2))) true)
          (fullExp (cycleG (k * (m + 2))) false)
          (limResp (cycleG (k * (m + 2))) (sinBase a b (k * (m + 2))) τ))) atTop
      (𝓝 (b ^ 2 * k ^ 2 * (1 - Real.cos (2 * Real.pi / k)) / (Real.pi ^ 2 * (k - 1)))) := by
  have hA := (tendsto_A_complete k hk4 b).comp (tendsto_add_atTop_nat 2)
  have hE := (tendsto_err_complete k hk4 b τ).comp (tendsto_add_atTop_nat 2)
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne k)
  have hk1 : (k : ℝ) - 1 ≠ 0 := by
    have : (4 : ℝ) ≤ k := by exact_mod_cast hk4
    linarith
  have hdiff : Tendsto (fun m : ℕ => (ocDesign (k := k) (m := m + 2) hk).Var
        (htExp (ocDesign hk) oAssign (fullExp (cycleG (k * (m + 2))) true)
          (fullExp (cycleG (k * (m + 2))) false)
          (limResp (cycleG (k * (m + 2))) (sinBase a b (k * (m + 2))) τ))
        - ((fun M : ℕ => b ^ 2 * k ^ 2 * ((Pc (k * M) M / M) ^ 2 + (Qc (k * M) M / M) ^ 2)
          / (2 * ((k : ℝ) - 1) * (k * πc k M) ^ 2)) ∘ fun m => m + 2) m) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun m => ?_) hE
    have hM0 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hMpos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
    have hπ : πc k (m + 2) ≠ 0 := (πc_pos hk4 (by omega)).ne'
    have h := abs_var_htExp_ocDesign_sub_le (m := m + 2) hk hk4 (by omega) a b τ
      (one_div_pos.mpr hMpos)
    rw [Real.norm_eq_abs]
    have eA : b ^ 2 * k ^ 2 * (Pc (k * (m + 2)) (m + 2) ^ 2 + Qc (k * (m + 2)) (m + 2) ^ 2)
          / (2 * ((k : ℝ) - 1) * (k * ((m + 2 : ℕ) : ℝ) * πc k (m + 2)) ^ 2)
        = b ^ 2 * k ^ 2 * ((Pc (k * (m + 2)) (m + 2) / ((m + 2 : ℕ) : ℝ)) ^ 2
            + (Qc (k * (m + 2)) (m + 2) / ((m + 2 : ℕ) : ℝ)) ^ 2)
          / (2 * ((k : ℝ) - 1) * (k * πc k (m + 2)) ^ 2) := by
      field_simp
    rw [eA] at h
    refine h.trans (le_of_eq ?_)
    simp only [Function.comp]
    field_simp
  have := hdiff.add hA
  simp only [zero_add, sub_add_cancel] at this
  exact this

end CompleteRing

/-! ### Witnesses -/

/-- **Witness, independent randomization, four arcs.** With `k = 4`, [the limit is
`(2a + τ)²/4 + 4b²/π²`](goal), for [any `a`, `b`, `τ`](hyp:a,b,τ). -/
theorem tendsto_var_htExp_oDesign_four (a b τ : ℝ) :
    Tendsto (fun m : ℕ => (oDesign (k := 4) (m := m + 2)).Var
        (htExp oDesign oAssign (fullExp (cycleG (4 * (m + 2))) true)
          (fullExp (cycleG (4 * (m + 2))) false)
          (limResp (cycleG (4 * (m + 2))) (sinBase a b (4 * (m + 2))) τ))) atTop
      (𝓝 ((2 * a + τ) ^ 2 / 4 + 4 * b ^ 2 / Real.pi ^ 2)) := by
  have h := tendsto_var_htExp_oDesign 4 (by norm_num) a b τ
  have e : Real.cos (2 * Real.pi / ((4 : ℕ) : ℝ)) = 0 := by
    rw [show 2 * Real.pi / ((4 : ℕ) : ℝ) = Real.pi / 2 by push_cast; ring, Real.cos_pi_div_two]
  rw [e] at h
  convert h using 2
  push_cast
  ring

/-- **Witness, complete randomization, four arcs.** With `k = 4`, [the limit is
`16 b²/(3π²)`](goal) for [any `a`, `b`, `τ`](hyp:a,b,τ): positive whenever `b ≠ 0`, so the
variance does not vanish as `n → ∞`. -/
theorem tendsto_var_htExp_ocDesign_four (a b τ : ℝ) :
    Tendsto (fun m : ℕ => (ocDesign (k := 4) (m := m + 2) ⟨2, rfl⟩).Var
        (htExp (ocDesign ⟨2, rfl⟩) oAssign (fullExp (cycleG (4 * (m + 2))) true)
          (fullExp (cycleG (4 * (m + 2))) false)
          (limResp (cycleG (4 * (m + 2))) (sinBase a b (4 * (m + 2))) τ))) atTop
      (𝓝 (16 * b ^ 2 / (3 * Real.pi ^ 2))) := by
  have h := tendsto_var_htExp_ocDesign 4 ⟨2, rfl⟩ (by norm_num) a b τ
  have e : Real.cos (2 * Real.pi / ((4 : ℕ) : ℝ)) = 0 := by
    rw [show 2 * Real.pi / ((4 : ℕ) : ℝ) = Real.pi / 2 by push_cast; ring, Real.cos_pi_div_two]
  rw [e] at h
  convert h using 2
  push_cast
  ring

/-- **Arithmetic only.** The closed-form four-arc limits of `tendsto_var_htExp_oDesign_four` and
`tendsto_var_htExp_ocDesign_four` are [positive for `b = 1`](goal). This is a fact about the two
numbers, not a statement about any design or variance; with the witnesses above it shows the curse
of large clusters. -/
theorem four_arc_limits_pos :
    0 < (2 * 0 + 0) ^ 2 / 4 + 4 * (1 : ℝ) ^ 2 / Real.pi ^ 2 ∧
      0 < 16 * (1 : ℝ) ^ 2 / (3 * Real.pi ^ 2) := by
  have := Real.pi_pos
  constructor <;> positivity


end UYCycle

end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.UYCycle

@[deprecated (since := "2026-12-13")] alias ugander_yin_thm_5_1_indep := tendsto_var_htExp_oDesign
@[deprecated (since := "2026-12-13")]
alias ugander_yin_thm_5_1_complete_bound := abs_var_htExp_ocDesign_sub_le
@[deprecated (since := "2026-12-13")]
alias ugander_yin_thm_5_1_complete := tendsto_var_htExp_ocDesign
@[deprecated (since := "2026-12-13")] alias thm_5_1_indep_k4 := tendsto_var_htExp_oDesign_four
@[deprecated (since := "2026-12-13")] alias thm_5_1_complete_k4 := tendsto_var_htExp_ocDesign_four
@[deprecated (since := "2026-12-13")] alias thm_5_1_k4_limits_pos := four_arc_limits_pos

end ExperimentLib.UYCycle
