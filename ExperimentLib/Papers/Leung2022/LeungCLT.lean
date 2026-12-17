/-
M13d: Theorem 3 (asymptotic normality) of Leung (2022).

Proof structure (Leung, Section 4.1 and Appendix B):

* Split each summand `Zᵢ = Xᵢ + Rᵢ` with `Xᵢ = E[Zᵢ | Fᵢ]` the conditional expectation given
  the clusters `Fᵢ = Γᵢ` its exposure watches (`condZ`), and `Rᵢ` the remainder (`remZ`).
* **Step 1** (`var_sum_remZ_le`): the remainder is small, `Var(∑ Rᵢ) ≲ n (N ψ(κ)² + T)`, so
  `E[(√m (1/n) ∑ Rᵢ)²] → 0` when `ψ(κₙ) → 0` and `mₙ/n → 0`.
* **Step 2**: the `Xᵢ` have the dependency graph "`Γᵢ` and `Γⱼ` share a cluster", with degree
  `≲ n/mₙ`; the growing-degree Stein CLT (`Deps/GrowingDegreeCLT.lean`) gives normality of
  their standardized sum.
* The two are combined by Chebyshev and Causalean's converging-together lemma.
-/
module

public import Causalean.Experimentation.TwoStageInterference.Variance
public import ExperimentLib.Statistics.DesignBased.DependencyVariance
public import ExperimentLib.Papers.Leung2022.LeungVariance
public import ExperimentLib.Core.Probability.GrowingDegreeCLT
public import Causalean.Stat.FiniteDesign.Chebyshev
public import Causalean.Stat.FiniteDesign.MeasureBridge
public import Causalean.Experimentation.DesignBased.Slutsky
public import PaperLib.Probability.Distributions.StdNormal.Basic

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib

variable {U C X : Type*} [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C]
  [PseudoMetricSpace X]

/-! ### Finite-sample variance algebra -/

section VarAlgebra

variable {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω)

@[deprecated (since := "2026-12-13")]
alias var_sum_le := Statistics.DesignBased.Var_sum_le_sum_of_abs_Cov_le

/-- Triangle inequality for standard deviations: `sd(A + B) ≤ sd A + sd B`. -/
lemma sqrt_var_add_le (A B : Ω → ℝ) :
    Real.sqrt (D.Var (fun z => A z + B z)) ≤ Real.sqrt (D.Var A) + Real.sqrt (D.Var B) := by
  have hA : 0 ≤ D.Var A := D.E_nonneg fun _ => sq_nonneg _
  have hB : 0 ≤ D.Var B := D.E_nonneg fun _ => sq_nonneg _
  let _ : MeasurableSpace Ω := ⊤
  have : MeasurableSingletonClass Ω := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  rw [Real.sqrt_le_left (by positivity)]
  have hv : D.Var (fun z => A z + B z) = D.Var A + D.Var B + 2 * D.Cov A B := by
    rw [FiniteDesign.Var_eq, FiniteDesign.Var_eq, FiniteDesign.Var_eq, FiniteDesign.Cov_eq,
      FiniteDesign.E_add]
    have : (fun z => (A z + B z) ^ 2) = fun z => A z ^ 2 + B z ^ 2 + 2 * (A z * B z) := by
      funext z; ring
    rw [this, FiniteDesign.E_add, FiniteDesign.E_add, FiniteDesign.E_const_mul]
    ring
  have hc := (le_abs_self _).trans (D.abs_Cov_le A B)
  rw [hv, add_sq, Real.sq_sqrt hA, Real.sq_sqrt hB]
  linarith

end VarAlgebra

/-! ### The decomposition `Zᵢ = Xᵢ + Rᵢ` -/

/-- `Xᵢ = E[Zᵢ | Γᵢ]`, the [conditional expectation of unit `i`'s summand given the clusters its
exposure watches](goal). -/
noncomputable def condZ (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (clus : U → C) (Γ : U → Finset C)
    (μ : U → (U → Bool) → ℝ) (i : U) : (C → Bool) → ℝ :=
  condAvg p hp0.le hp1.le (Γ i) (expZ p clus Γ μ i)

/-- `Rᵢ = Zᵢ − Xᵢ`, the [remainder](goal). -/
noncomputable def remZ (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (clus : U → C) (Γ : U → Finset C)
    (μ : U → (U → Bool) → ℝ) (i : U) (z : C → Bool) : ℝ :=
  expZ p clus Γ μ i z - condZ p hp0 hp1 clus Γ μ i z

omit [Fintype U] [DecidableEq U] in
theorem E_remZ (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (clus : U → C) (Γ : U → Finset C)
    (μ : U → (U → Bool) → ℝ) (i : U) :
    (design (C := C) p hp0.le hp1.le).E (remZ p hp0 hp1 clus Γ μ i) = 0 := by
  unfold remZ condZ
  rw [FiniteDesign.E_sub, E_condAvg, sub_self]

omit [DecidableEq U] [Fintype C] [DecidableEq C] in
/-- The variation of `Zᵢ` while a set of clusters `F ⊇ Γᵢ` covering the units within `a` of
`i` is held fixed is at most `W ψ(a)`. -/
lemma expZ_var_le (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (clus : U → C) (pos : U → X)
    (Γ : U → Finset C) (μ : U → (U → Bool) → ℝ) (ψ : ℝ → ℝ)
    (hψ : ∀ i (s : ℝ) (d d' : U → Bool), (∀ j ∈ ballU pos i s, d j = d' j) →
      |μ i d - μ i d'| ≤ ψ s)
    (i : U) (a : ℝ) (F : Finset C) (hΓF : Γ i ⊆ F) (hcov : ∀ j ∈ ballU pos i a, clus j ∈ F)
    (z z' : C → Bool) (hzz : ∀ c ∈ F, z c = z' c) :
    |expZ p clus Γ μ i z - expZ p clus Γ μ i z'|
      ≤ (1 / p ^ (Γ i).card + 1 / (1 - p) ^ (Γ i).card) * ψ a := by
  have hT1 : T1 (Γ i) z = T1 (Γ i) z' :=
    Finset.prod_congr rfl fun c hc => by rw [hzz c (hΓF hc)]
  have hT0 : T0 (Γ i) z = T0 (Γ i) z' :=
    Finset.prod_congr rfl fun c hc => by rw [hzz c (hΓF hc)]
  have hw : 0 ≤ 1 / p ^ (Γ i).card + 1 / (1 - p) ^ (Γ i).card := by
    have : (0 : ℝ) < p ^ (Γ i).card := pow_pos hp0 _
    have : (0 : ℝ) < (1 - p) ^ (Γ i).card := pow_pos (by linarith) _
    positivity
  unfold expZ
  rw [hT1, hT0, ← mul_sub, abs_mul]
  exact mul_le_mul (abs_weight_le p hp0 hp1 _ z') (hψ i a _ _ fun l hl => hzz _ (hcov l hl))
    (abs_nonneg _) hw

omit [DecidableEq U] in
/-- **Step 1 (finite sample).** With [the watched clusters covering the `κ`-ball](hyp:hcov) and
the hypotheses of `var_expHat_le`, the remainder sum satisfies
`Var(∑ᵢ Rᵢ) ≤ ∑ᵢ ∑ⱼ bᵢⱼ` with `bᵢⱼ = 2(W₄ ψ(κ))²` for `ρᵢⱼ < 2κ + D` and
`bᵢⱼ = 6 W₄² Ψ₀ ψ((ρᵢⱼ − D)/2)` otherwise. -/
theorem var_sum_remZ_le (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (clus : U → C) (pos : U → X)
    (κ D : ℝ) (Γ : U → Finset C) (hΓ : ∀ i, Γ i ⊆ ballC clus pos i κ)
    (hcov : ∀ i, ∀ j ∈ ballU pos i κ, clus j ∈ Γ i) (hΓ4 : ∀ i, (Γ i).card ≤ 4)
    (hD : ∀ j k, clus j = clus k → dist (pos j) (pos k) < D)
    (μ : U → (U → Bool) → ℝ)
    (ψ : ℝ → ℝ) (Ψ₀ : ℝ) (hψ0 : ∀ s, 0 ≤ ψ s) (hψmax : ∀ s, ψ s ≤ Ψ₀)
    (hψ : ∀ i (s : ℝ) (d d' : U → Bool), (∀ j ∈ ballU pos i s, d j = d' j) →
      |μ i d - μ i d'| ≤ ψ s) :
    let W := 1 / p ^ 4 + 1 / (1 - p) ^ 4
    (design (C := C) p hp0.le hp1.le).Var (fun z => ∑ i, remZ p hp0 hp1 clus Γ μ i z)
      ≤ ∑ i, ∑ j, (if dist (pos i) (pos j) < 2 * κ + D then 2 * (W * ψ κ) ^ 2
          else 6 * W ^ 2 * Ψ₀ * ψ ((dist (pos i) (pos j) - D) / 2)) := by
  intro W
  set Dsg := design (C := C) p hp0.le hp1.le
  have hΨ : 0 ≤ Ψ₀ := (hψ0 0).trans (hψmax 0)
  have hwpos : ∀ k : ℕ, 0 ≤ 1 / p ^ k + 1 / (1 - p) ^ k := fun k => by
    have : (0 : ℝ) < p ^ k := pow_pos hp0 _
    have : (0 : ℝ) < (1 - p) ^ k := pow_pos (by linarith) _
    positivity
  have hW0 : 0 ≤ W := hwpos 4
  have hWle : ∀ i, 1 / p ^ (Γ i).card + 1 / (1 - p) ^ (Γ i).card ≤ W :=
    fun i => weight_le_four p hp0 hp1 _ (hΓ4 i)
  -- |Rᵢ| ≤ W ψ(κ)
  have hR : ∀ i z, |remZ p hp0 hp1 clus Γ μ i z| ≤ W * ψ κ := fun i z => by
    unfold remZ condZ
    refine (abs_sub_condAvg_le p hp0.le hp1.le (Γ i) _
      ((1 / p ^ (Γ i).card + 1 / (1 - p) ^ (Γ i).card) * ψ κ) (fun z z' h =>
      expZ_var_le p hp0 hp1 clus pos Γ μ ψ hψ i κ (Γ i) le_rfl (hcov i) z z' h) z).trans ?_
    exact mul_le_mul_of_nonneg_right (hWle i) (hψ0 _)
  refine Statistics.DesignBased.Var_sum_le_sum_of_abs_Cov_le Dsg _ _ fun i j => ?_
  split_ifs with hnear
  · have := abs_Cov_le_of_bound (C := C) p hp0.le hp1.le _ _ _ _ (hR i) (hR j)
    linarith [show 2 * (W * ψ κ) * (W * ψ κ) = 2 * (W * ψ κ) ^ 2 by ring]
  · set a := (dist (pos i) (pos j) - D) / 2 with ha
    have hκa : κ ≤ a := by rw [ha]; push Not at hnear; linarith
    -- R varies by at most W ψ(a) while the clusters within a are fixed
    have hRvar : ∀ k : U, ∀ z z' : C → Bool, (∀ c ∈ ballC clus pos k a, z c = z' c) →
        |remZ p hp0 hp1 clus Γ μ k z - remZ p hp0 hp1 clus Γ μ k z'| ≤ W * ψ a := by
      intro k z z' h
      have hsub : Γ k ⊆ ballC clus pos k a := (hΓ k).trans (ballC_mono clus pos k hκa)
      have hX : condZ p hp0 hp1 clus Γ μ k z = condZ p hp0 hp1 clus Γ μ k z' :=
        condAvg_dep p hp0.le hp1.le (Γ k) _ z z' fun c hc => h c (hsub hc)
      unfold remZ
      rw [hX, sub_sub_sub_cancel_right]
      exact (expZ_var_le p hp0 hp1 clus pos Γ μ ψ hψ k a _ hsub
        (fun l hl => Finset.mem_image_of_mem clus hl) z z' h).trans
        (mul_le_mul_of_nonneg_right (hWle k) (hψ0 _))
    have h := abs_Cov_le_of_approx (C := C) p hp0.le hp1.le
      (remZ p hp0 hp1 clus Γ μ i) (remZ p hp0 hp1 clus Γ μ j)
      (condAvg p hp0.le hp1.le (ballC clus pos i a) (remZ p hp0 hp1 clus Γ μ i))
      (condAvg p hp0.le hp1.le (ballC clus pos j a) (remZ p hp0 hp1 clus Γ μ j))
      _ _ (disjoint_ballC clus pos D hD i j a (by rw [ha]; linarith))
      (condAvg_dep p hp0.le hp1.le _ _) (condAvg_dep p hp0.le hp1.le _ _)
      (W * Ψ₀) (W * Ψ₀) (W * ψ a) (W * ψ a)
      (abs_condAvg_le p hp0.le hp1.le _ _ _ fun z =>
        (hR i z).trans (mul_le_mul_of_nonneg_left (hψmax κ) hW0))
      (abs_condAvg_le p hp0.le hp1.le _ _ _ fun z =>
        (hR j z).trans (mul_le_mul_of_nonneg_left (hψmax κ) hW0))
      (abs_sub_condAvg_le p hp0.le hp1.le _ _ _ (hRvar i))
      (abs_sub_condAvg_le p hp0.le hp1.le _ _ _ (hRvar j))
    refine h.trans ?_
    have hψa := hψ0 a; have hψm := hψmax a
    have : W * ψ a * (W * ψ a) ≤ W * ψ a * (W * Ψ₀) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hψm hW0) (by positivity)
    nlinarith

/-! ### Combining the two parts -/

section Combine

variable {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω)

/-- **Finite-sample combination.** Let `σ = sd(k(A + B))` and `σ̃ = sd(kA)` be positive, and
`e = Var(kB)`. The standardized full statistic `S = k(A + B − E[A + B])/σ` and the standardized
first part `T = k(A − E A)/σ̃` satisfy `Var(S − T) ≤ 4e/σ²`. -/
lemma var_standardized_diff_le (A B : Ω → ℝ) (k : ℝ)
    (hσ : 0 < Real.sqrt (D.Var (fun z => k * (A z + B z))))
    (hσ' : 0 < Real.sqrt (D.Var (fun z => k * A z))) :
    let σ := Real.sqrt (D.Var (fun z => k * (A z + B z)))
    let σ' := Real.sqrt (D.Var (fun z => k * A z))
    D.Var (fun z => k * (A z + B z - D.E (fun z => A z + B z)) / σ - k * (A z - D.E A) / σ')
      ≤ 4 * D.Var (fun z => k * B z) / σ ^ 2 := by
  intro σ σ'
  have he : 0 ≤ D.Var (fun z => k * B z) := D.E_nonneg fun _ => sq_nonneg _
  set e := D.Var (fun z => k * B z)
  -- rewrite S − T as a combination of kB and kA plus a constant
  have hform : (fun z => k * (A z + B z - D.E (fun z => A z + B z)) / σ - k * (A z - D.E A) / σ')
      = fun z => ((1 / σ) * (k * B z) + (1 / σ - 1 / σ') * (k * A z))
          + (-(k * D.E (fun z => A z + B z)) / σ + k * D.E A / σ') := by
    funext z; field_simp; ring
  rw [hform, Causalean.Experimentation.TwoStageInterference.FiniteDesign.Var_add_const]
  refine (ExperimentLib.Statistics.DesignBased.Var_add_le D _ _).trans ?_
  have v1 : D.Var (fun z => (1 / σ) * (k * B z)) = (1 / σ) ^ 2 * e :=
    FiniteDesign.Var_const_mul D _ (fun z => k * B z)
  have v2 : D.Var (fun z => (1 / σ - 1 / σ') * (k * A z))
      = (1 / σ - 1 / σ') ^ 2 * D.Var (fun z => k * A z) :=
    FiniteDesign.Var_const_mul D _ (fun z => k * A z)
  rw [v1, v2]
  -- (σ' − σ)² ≤ e by the sd triangle inequality, both ways
  have hsq : Real.sqrt e ^ 2 = e := Real.sq_sqrt he
  have hσA : D.Var (fun z => k * A z) = σ' ^ 2 :=
    (Real.sq_sqrt (D.E_nonneg fun _ => sq_nonneg _)).symm
  have t1 : σ ≤ σ' + Real.sqrt e := by
    have := sqrt_var_add_le D (fun z => k * A z) (fun z => k * B z)
    have hAB : (fun z => k * A z + k * B z) = fun z => k * (A z + B z) := by funext z; ring
    rw [hAB] at this
    exact this
  have t2 : σ' ≤ σ + Real.sqrt e := by
    have := sqrt_var_add_le D (fun z => k * (A z + B z)) (fun z => -(k * B z))
    have hneg : D.Var (fun z => -(k * B z)) = e := by
      have := FiniteDesign.Var_const_mul D (-1) (fun z => k * B z)
      simpa using this
    have hAB : (fun z => k * (A z + B z) + -(k * B z)) = fun z => k * A z := by
      funext z; ring
    rw [hAB, hneg] at this
    exact this
  have hdiff : (σ' - σ) ^ 2 ≤ e := by
    have : |σ' - σ| ≤ Real.sqrt e := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    calc (σ' - σ) ^ 2 = |σ' - σ| ^ 2 := (sq_abs _).symm
      _ ≤ Real.sqrt e ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
      _ = e := hsq
  rw [hσA]
  have hs : σ ≠ 0 := hσ.ne'
  have hs' : σ' ≠ 0 := hσ'.ne'
  have : (1 / σ - 1 / σ') ^ 2 * σ' ^ 2 = (σ' - σ) ^ 2 / σ ^ 2 := by
    field_simp
  rw [this]
  have hσ2 : 0 < σ ^ 2 := by positivity
  have h1 : 2 * ((1 / σ) ^ 2 * e) = 2 * (e / σ ^ 2) := by field_simp
  rw [h1, show 4 * e / σ ^ 2 = 2 * (e / σ ^ 2) + 2 * (e / σ ^ 2) by ring]
  have := div_le_div_of_nonneg_right hdiff hσ2.le
  linarith

end Combine

open Filter Topology in
/-- **Asymptotic combination.** Along a sequence of designs, suppose the first part is
[eventually non-degenerate, `sd(kₙ Aₙ) ≥ σmin > 0`](hyp:hσmin,hσ'), [the second part is negligible,
`Var(kₙ Bₙ) → 0`](hyp:he), and [the standardized first part has limiting CDF `Φ`](hyp:hT)
with [`Φ` continuous](hyp:hΦ). Then the standardized full statistic
`kₙ (Aₙ + Bₙ − E[Aₙ + Bₙ]) / sd(kₙ(Aₙ + Bₙ))` has limiting CDF `Φ`. -/
theorem cdf_tendsto_of_decomp {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)]
    (D : ∀ n, FiniteDesign (Ω n)) (A B : ∀ n, Ω n → ℝ) (k : ℕ → ℝ) (σmin : ℝ)
    (hσmin : 0 < σmin)
    (hσ' : ∀ᶠ n in atTop, σmin ≤ Real.sqrt ((D n).Var (fun z => k n * A n z)))
    (he : Tendsto (fun n => (D n).Var (fun z => k n * B n z)) atTop (𝓝 0))
    (Φ : ℝ → ℝ) (hΦ : Continuous Φ)
    (hT : ∀ x : ℝ, Tendsto (fun n => (D n).Pr (fun z =>
      k n * (A n z - (D n).E (A n)) / Real.sqrt ((D n).Var (fun z => k n * A n z)) ≤ x))
      atTop (𝓝 (Φ x))) :
    ∀ x : ℝ, Tendsto (fun n => (D n).Pr (fun z =>
      k n * (A n z + B n z - (D n).E (fun z => A n z + B n z))
        / Real.sqrt ((D n).Var (fun z => k n * (A n z + B n z))) ≤ x)) atTop (𝓝 (Φ x)) := by
  set σ := fun n => Real.sqrt ((D n).Var (fun z => k n * (A n z + B n z)))
  set σ' := fun n => Real.sqrt ((D n).Var (fun z => k n * A n z))
  set e := fun n => (D n).Var (fun z => k n * B n z)
  have he0 : ∀ n, 0 ≤ e n := fun n => (D n).E_nonneg fun _ => sq_nonneg _
  -- eventually √e ≤ σmin/2, hence σ ≥ σmin/2
  have hsqrt : Tendsto (fun n => Real.sqrt (e n)) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp he
    rw [Real.sqrt_zero] at this
    exact this
  have hev : ∀ᶠ n in atTop, Real.sqrt (e n) ≤ σmin / 2 :=
    (hsqrt.eventually (ge_mem_nhds (by linarith : (0 : ℝ) < σmin / 2)))
  have hσlow : ∀ᶠ n in atTop, σmin / 2 ≤ σ n := by
    filter_upwards [hev, hσ'] with n hn hn'
    have t2 := sqrt_var_add_le (D n) (fun z => k n * (A n z + B n z)) (fun z => -(k n * B n z))
    have hneg : (D n).Var (fun z => -(k n * B n z)) = e n := by
      have := FiniteDesign.Var_const_mul (D n) (-1) (fun z => k n * B n z)
      simpa using this
    have hAB : (fun z => k n * (A n z + B n z) + -(k n * B n z)) = fun z => k n * A n z := by
      funext z; ring
    rw [hAB, hneg] at t2
    have := hn'
    simp only [σ]; linarith
  refine finiteDesign_cdf_converging_together D _ _ Φ (fun η hη => ?_) hT hΦ
  -- Chebyshev on S − T, which has mean zero
  have hbound : ∀ᶠ n in atTop, (D n).Pr (fun z => η ≤ |k n * (A n z + B n z -
      (D n).E (fun z => A n z + B n z)) / σ n - k n * (A n z - (D n).E (A n)) / σ' n|)
      ≤ 16 * e n / (σmin ^ 2 * η ^ 2) := by
    filter_upwards [hσlow, hσ'] with n hn hn'
    have hσpos : 0 < σ n := lt_of_lt_of_le (by linarith) hn
    have hσ'pos : 0 < σ' n := lt_of_lt_of_le hσmin hn'
    set F := fun z => k n * (A n z + B n z - (D n).E (fun z => A n z + B n z)) / σ n
      - k n * (A n z - (D n).E (A n)) / σ' n
    have hEF : (D n).E F = 0 := by
      simp only [F]
      rw [FiniteDesign.E_sub]
      simp only [div_eq_mul_inv]
      rw [show (fun z => k n * (A n z + B n z - (D n).E (fun z => A n z + B n z)) * (σ n)⁻¹)
          = fun z => (k n * (σ n)⁻¹) * ((A n z + B n z) - (D n).E (fun z => A n z + B n z)) by
            funext z; ring,
        show (fun z => k n * (A n z - (D n).E (A n)) * (σ' n)⁻¹)
          = fun z => (k n * (σ' n)⁻¹) * (A n z - (D n).E (A n)) by funext z; ring,
        FiniteDesign.E_const_mul, FiniteDesign.E_const_mul, FiniteDesign.E_sub,
        FiniteDesign.E_sub, FiniteDesign.E_const, FiniteDesign.E_const]
      ring
    have hch := (D n).chebyshev F hη
    rw [hEF] at hch
    simp only [sub_zero] at hch
    have hvar := var_standardized_diff_le (D n) (A n) (B n) (k n) hσpos hσ'pos
    refine hch.trans ?_
    have hη2 : 0 < η ^ 2 := by positivity
    rw [div_le_div_iff₀ hη2 (by positivity)]
    have h4 : (D n).Var F * σ n ^ 2 ≤ 4 * e n := by
      have hv : (D n).Var F ≤ 4 * e n / σ n ^ 2 := hvar
      rwa [le_div_iff₀ (by positivity)] at hv
    have hσ2 : σmin ^ 2 ≤ 4 * σ n ^ 2 := by nlinarith
    have hVF : 0 ≤ (D n).Var F := (D n).E_nonneg fun _ => sq_nonneg _
    have k1 : (D n).Var F * σmin ^ 2 ≤ 16 * e n := by
      nlinarith [mul_le_mul_of_nonneg_left hσ2 hVF]
    calc (D n).Var F * (σmin ^ 2 * η ^ 2) = ((D n).Var F * σmin ^ 2) * η ^ 2 := by ring
      _ ≤ 16 * e n * η ^ 2 := mul_le_mul_of_nonneg_right k1 hη2.le
  have hlim : Tendsto (fun n => 16 * e n / (σmin ^ 2 * η ^ 2)) atTop (𝓝 0) := by
    simpa using (he.const_mul 16).div_const (σmin ^ 2 * η ^ 2)
  exact squeeze_zero' (Eventually.of_forall fun n => (D n).Pr_nonneg _) hbound hlim

/-! ### Step 2: the dependency graph of the conditional expectations -/

open MeasureTheory ProbabilityTheory in
/-- The [dependency graph](goal) of any family `X'ᵢ` in which [`X'ᵢ` depends only on the
clusters `Γᵢ`](hyp:hX): `i` and `j` are adjacent iff `Γᵢ` and `Γⱼ` share a cluster. It is
reflexive because [each unit watches its own cluster](hyp:hself); functions of disjoint sets of
clusters are independent under the product design. -/
noncomputable def exposureDepGraph (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (clus : U → C)
    (Γ : U → Finset C) (hself : ∀ i, clus i ∈ Γ i) (X' : U → (C → Bool) → ℝ)
    (hX : ∀ i (z z' : C → Bool), (∀ c ∈ Γ i, z c = z' c) → X' i z = X' i z') :
    Causalean.Mathlib.Probability.SteinMethod.DepGraph X'
      (design (C := C) p hp0.le hp1.le).toMeasure where
  G i j := ¬ Disjoint (Γ i) (Γ j)
  decG := Classical.decRel _
  refl i := Finset.not_disjoint_iff.mpr ⟨clus i, hself i, hself i⟩
  symm i j h := fun hd => h hd.symm
  meas i := measurable_of_countable _
  indep A B hAB := by
    classical
    have hdisj : Disjoint (A.biUnion Γ) (B.biUnion Γ) := by
      rw [Finset.disjoint_biUnion_left]
      intro a ha
      rw [Finset.disjoint_biUnion_right]
      intro b hb
      have := hAB a ha b hb
      push Not at this
      exact this
    unfold design clusterDesign bernoulliDesign
    exact indepFun_prodDesign_of_depends_on_disjoint_blocks _ hdisj _ _
      (fun w w' h => funext fun k => hX k w w' fun c hc =>
        h c (Finset.mem_biUnion.mpr ⟨k, k.2, hc⟩))
      (fun w w' h => funext fun k => hX k w w' fun c hc =>
        h c (Finset.mem_biUnion.mpr ⟨k, k.2, hc⟩))

open MeasureTheory ProbabilityTheory Filter Topology in
/-- **Theorem 3 (asymptotic normality).** Consider a sequence of experiments with `n` units,
[a common `p ∈ (0,1)`](hyp:hp0,hp1), [each unit watching its own cluster and at most four
clusters](hyp:hself,hΓ4), [outcomes bounded by `Y`](hyp:hY0,hY), and [`Mₙ → ∞`](hyp:hM,hMpos)
(the number of clusters) with [dependency degree `≤ c n/Mₙ`](hyp:hc,hdeg). Let
`kₙ = √Mₙ / n`. Assume [non-degeneracy of the conditional-expectation part,
`sd(kₙ ∑ Xᵢ) ≥ σmin > 0` for all large `n`](hyp:hσmin,hσ) (Leung's `liminf σₙ > 0`; it cannot
hold at `n = 0`, where the sum is empty) and [negligibility of the remainder,
`Var(kₙ ∑ Rᵢ) → 0`](hyp:hstep1) (Step 1, see `var_sum_remZ_le`). Then
`√Mₙ (θ̂ − E θ̂)/sd(√Mₙ θ̂) ⇒ N(0, 1)`: its CDF converges pointwise to `Φ`. -/
theorem expHat_clt {U C : ℕ → Type*} [∀ n, Fintype (U n)]
    [∀ n, Fintype (C n)] [∀ n, DecidableEq (C n)]
    (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (clus : ∀ n, U n → C n) (Γ : ∀ n, U n → Finset (C n)) (μ : ∀ n, U n → (U n → Bool) → ℝ)
    (hcard : ∀ n, Fintype.card (U n) = n)
    (hself : ∀ n i, clus n i ∈ Γ n i) (hΓ4 : ∀ n i, (Γ n i).card ≤ 4)
    (Y : ℝ) (hY0 : 0 ≤ Y) (hY : ∀ n k d, |μ n k d| ≤ Y)
    (M : ℕ → ℝ) (hM : Tendsto M atTop atTop) (hMpos : ∀ n, 0 < M n)
    (c : ℝ) (hc : 0 ≤ c)
    (hdeg : ∀ n i, ((Finset.univ.filter fun j => ¬ Disjoint (Γ n i) (Γ n j)).card : ℝ)
      ≤ c * n / M n)
    (σmin : ℝ) (hσmin : 0 < σmin)
    (hσ : ∀ᶠ n in atTop, σmin ≤ Real.sqrt ((design (C := C n) p hp0.le hp1.le).Var
      (fun z => Real.sqrt (M n) / n * ∑ i, condZ p hp0 hp1 (clus n) (Γ n) (μ n) i z)))
    (hstep1 : Tendsto (fun n => (design (C := C n) p hp0.le hp1.le).Var
      (fun z => Real.sqrt (M n) / n * ∑ i, remZ p hp0 hp1 (clus n) (Γ n) (μ n) i z))
      atTop (𝓝 0)) :
    ∀ x : ℝ, Tendsto (fun n => (design (C := C n) p hp0.le hp1.le).Pr (fun z =>
      Real.sqrt (M n) * (expHat p (clus n) (Γ n) (μ n) z
          - (design (C := C n) p hp0.le hp1.le).E (expHat p (clus n) (Γ n) (μ n)))
        / Real.sqrt ((design (C := C n) p hp0.le hp1.le).Var
            (fun z => Real.sqrt (M n) * expHat p (clus n) (Γ n) (μ n) z)) ≤ x))
      atTop (𝓝 (ProbabilityTheory.stdNormalCDF x)) := by
  set Dn := fun n => design (C := C n) p hp0.le hp1.le
  set k : ℕ → ℝ := fun n => Real.sqrt (M n) / n
  set A : ∀ n, (C n → Bool) → ℝ := fun n z => ∑ i, condZ p hp0 hp1 (clus n) (Γ n) (μ n) i z
  set B : ∀ n, (C n → Bool) → ℝ := fun n z => ∑ i, remZ p hp0 hp1 (clus n) (Γ n) (μ n) i z
  set σ' : ℕ → ℝ := fun n => Real.sqrt ((Dn n).Var (fun z => k n * A n z))
  -- standardize by `max σ' σmin`, which equals `σ'` for all large `n`
  set σ'' : ℕ → ℝ := fun n => max (σ' n) σmin
  have hσ'pos : ∀ n, 0 < σ'' n := fun n => lt_of_lt_of_le hσmin (le_max_right _ _)
  have hσeq : ∀ᶠ n in atTop, σ'' n = σ' n := by
    filter_upwards [hσ] with n hn using max_eq_left hn
  set W := 1 / p ^ 4 + 1 / (1 - p) ^ 4
  have hW0 : 0 ≤ W := by
    have : (0 : ℝ) < p ^ 4 := pow_pos hp0 _
    have : (0 : ℝ) < (1 - p) ^ 4 := pow_pos (by linarith) _
    positivity
  -- bound on the conditional expectations
  have hZ : ∀ n i z, |expZ p (clus n) (Γ n) (μ n) i z| ≤ W * Y := fun n i z => by
    unfold expZ; rw [abs_mul]
    exact mul_le_mul ((abs_weight_le p hp0 hp1 _ z).trans
      (weight_le_four p hp0 hp1 _ (hΓ4 n i))) (hY n i _) (abs_nonneg _) hW0
  have hX : ∀ n i z, |condZ p hp0 hp1 (clus n) (Γ n) (μ n) i z| ≤ W * Y := fun n i z =>
    abs_condAvg_le p hp0.le hp1.le _ _ _ (hZ n i) z
  -- the standardized summands
  set X' : ∀ n, U n → (C n → Bool) → ℝ := fun n i z =>
    k n * (condZ p hp0 hp1 (clus n) (Γ n) (μ n) i z
      - (Dn n).E (condZ p hp0 hp1 (clus n) (Γ n) (μ n) i)) / σ'' n
  have hX'dep : ∀ n i (z z' : C n → Bool), (∀ c ∈ Γ n i, z c = z' c) → X' n i z = X' n i z' :=
    fun n i z z' h => by
      simp only [X', condZ]; rw [condAvg_dep p hp0.le hp1.le _ _ z z' h]
  set DG := fun n => exposureDepGraph p hp0 hp1 (clus n) (Γ n) (hself n) (X' n) (hX'dep n)
  -- the CLT for the conditional-expectation part (measure form)
  have hk0 : ∀ n, 0 ≤ k n := fun n => by positivity
  -- the standardized sum is `k (A − E A)/σ'`
  have hEA : ∀ n, (Dn n).E (fun z => k n * A n z)
      = k n * ∑ i, (Dn n).E (condZ p hp0 hp1 (clus n) (Γ n) (μ n) i) := fun n => by
    rw [FiniteDesign.E_const_mul, FiniteDesign.E_sum]
  have hsum : ∀ n z, Causalean.Mathlib.Probability.SteinMethod.depSum (X' n) z
      = (k n * A n z - (Dn n).E (fun z => k n * A n z)) / σ'' n := fun n z => by
    simp only [Causalean.Mathlib.Probability.SteinMethod.depSum, X', A, hEA n]
    rw [← Finset.sum_div, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact congrArg (· / σ'' n) (Finset.sum_congr rfl fun i _ => by ring)
  have hvarA : ∀ n, (Dn n).Var (fun z => k n * A n z) = σ' n ^ 2 := fun n =>
    (Real.sq_sqrt ((Dn n).E_nonneg fun _ => sq_nonneg _)).symm
  have hclt := Deps.stein_cdf_clt_of_depGraph_leung
    (fun n => (Dn n).toMeasure) hcard X' DG (fun n => ⌊c * n / M n⌋₊)
    (fun n i => by
      apply Nat.le_floor
      refine le_trans ?_ (hdeg n i)
      exact_mod_cast Finset.card_le_card fun j hj => by
        rw [Causalean.Mathlib.Probability.SteinMethod.DepGraph.mem_nbhd_iff] at hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
    (fun n => 2 * W * Y / σmin * (Real.sqrt (M n) / n)) M (c := c) (c' := 2 * W * Y / σmin) hc
    (fun n => by positivity)
    (fun n i z => by
      simp only [X']
      rw [abs_div, abs_of_pos (hσ'pos n), abs_mul, abs_of_nonneg (hk0 n)]
      have h1 : |condZ p hp0 hp1 (clus n) (Γ n) (μ n) i z
          - (Dn n).E (condZ p hp0 hp1 (clus n) (Γ n) (μ n) i)| ≤ 2 * (W * Y) :=
        (abs_sub _ _).trans (by
          linarith [hX n i z, (Dn n).abs_E_le (hX n i)])
      rw [div_le_iff₀ (hσ'pos n)]
      have hq : 1 ≤ σ'' n / σmin := (one_le_div hσmin).mpr (le_max_right _ _)
      calc k n * |_| ≤ k n * (2 * (W * Y)) := mul_le_mul_of_nonneg_left h1 (hk0 n)
        _ ≤ k n * (2 * (W * Y)) * (σ'' n / σmin) :=
          le_mul_of_one_le_right (by positivity) hq
        _ = 2 * W * Y / σmin * (Real.sqrt (M n) / n) * σ'' n := by
          simp only [k]; field_simp)
    (fun n => Nat.floor_le (by have := hMpos n; positivity))
    (fun n => le_of_eq (by ring)) hM
    (fun n i => by
      rw [← FiniteDesign.E_eq_integral]
      simp only [X', div_eq_mul_inv]
      rw [show (fun z => k n * (condZ p hp0 hp1 (clus n) (Γ n) (μ n) i z
            - (Dn n).E (condZ p hp0 hp1 (clus n) (Γ n) (μ n) i)) * (σ'' n)⁻¹)
          = fun z => (condZ p hp0 hp1 (clus n) (Γ n) (μ n) i z
            - (Dn n).E (condZ p hp0 hp1 (clus n) (Γ n) (μ n) i)) * (k n * (σ'' n)⁻¹) by
            funext z; ring,
        FiniteDesign.E_mul_const, FiniteDesign.E_sub, FiniteDesign.E_const, sub_self, zero_mul])
    (by
      filter_upwards [hσeq] with n hn
      rw [← FiniteDesign.E_eq_integral]
      simp only [hsum]
      rw [show (fun z => ((k n * A n z - (Dn n).E (fun z => k n * A n z)) / σ'' n) ^ 2)
          = fun z => (k n * A n z - (Dn n).E (fun z => k n * A n z)) ^ 2 * (1 / σ'' n ^ 2) by
            funext z; field_simp,
        FiniteDesign.E_mul_const]
      change (Dn n).Var (fun z => k n * A n z) * (1 / σ'' n ^ 2) = 1
      have hpos := hσ'pos n
      rw [hn] at hpos ⊢
      rw [hvarA n]; field_simp [hpos.ne'])
  -- measure form → design form
  have hT : ∀ x : ℝ, Tendsto (fun n => (Dn n).Pr (fun z =>
      k n * (A n z - (Dn n).E (A n)) / Real.sqrt ((Dn n).Var (fun z => k n * A n z)) ≤ x))
      atTop (𝓝 (ProbabilityTheory.stdNormalCDF x)) := by
    intro x
    have h := hclt x
    rw [ProbabilityTheory.stdNormalCDF_eq_measureReal_Iic]
    refine h.congr' ?_
    filter_upwards [hσeq] with n hn
    rw [Measure.real, Measure.map_apply (measurable_of_countable _) measurableSet_Iic,
      FiniteDesign.Pr_eq_measureReal, Measure.real]
    have hE' : (Dn n).E (fun z => k n * A n z) = k n * (Dn n).E (A n) :=
      FiniteDesign.E_const_mul _ _ _
    have hset : Causalean.Mathlib.Probability.SteinMethod.depSum (X' n) ⁻¹' Set.Iic x
        = {z | k n * (A n z - (Dn n).E (A n))
            / Real.sqrt ((Dn n).Var (fun z => k n * A n z)) ≤ x} := by
      ext z
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq, hsum, hE', ← mul_sub, hn]
      rfl
    rw [hset]
  have hmain := cdf_tendsto_of_decomp Dn A B k σmin hσmin hσ hstep1
    ProbabilityTheory.stdNormalCDF ProbabilityTheory.continuous_stdNormalCDF hT
  -- rewrite `A + B = ∑ Zᵢ = n θ̂`
  intro x
  refine (hmain x).congr fun n => ?_
  have hAB : ∀ z, A n z + B n z = ∑ i, expZ p (clus n) (Γ n) (μ n) i z := fun z => by
    simp only [A, B, remZ, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hθ : ∀ z, Real.sqrt (M n) * expHat p (clus n) (Γ n) (μ n) z
      = k n * (A n z + B n z) := fun z => by
    rw [hAB]; simp only [k, expHat, expZ, hcard]; ring
  have hfun : (fun z => Real.sqrt (M n) * expHat p (clus n) (Γ n) (μ n) z)
      = fun z => k n * (A n z + B n z) := funext hθ
  have hE : Real.sqrt (M n) * (Dn n).E (expHat p (clus n) (Γ n) (μ n))
      = k n * (Dn n).E (fun z => A n z + B n z) := by
    rw [← FiniteDesign.E_const_mul, ← FiniteDesign.E_const_mul]
    exact congrArg (Dn n).E hfun
  congr 1
  ext z
  rw [hfun, mul_sub, mul_sub, hθ z, hE]


end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib

@[deprecated (since := "2026-12-13")] alias leung_theorem3 := expHat_clt

end ExperimentLib
