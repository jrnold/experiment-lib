/-
Kojevnikov, Marmer & Song (2021), arXiv:1903.01059v6, Section 3.1: the law of large numbers
(Theorem 3.1) and the LLN for bounded Lipschitz transformations (Proposition 3.1).
-/
module

public import ExperimentLib.Papers.KojevnikovMarmerSong.Network
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The LLN for ψ-dependent arrays (KMS Theorem 3.1, Proposition 3.1)

* `variance_sum_comp_le`: for `g` bounded by `B` with Lipschitz constant `L`,
  `Var(∑ᵢ g(Yᵢ)) ≤ n (2B² δ^∂(0) + C (B + L)² ∑_{s=1}^{D} δ^∂(s) θ_s)`
  (the bound on `σ²_{n,k}` in the proof of Theorem 3.1, and Proposition 3.1's display).
* `lln_bound`: the finite-`n` bound behind Theorem 3.1, for every censoring level `K ≥ 1`,
  `E|n⁻¹ ∑ᵢ (Yᵢ − E Yᵢ)| ≤ √((2K² δ^∂(0) + C (K+1)² ∑_{s ≥ 1} δ^∂(s) θ_s)/n) + 2 K^{1−p} M`.
* `lln`: Theorem 3.1 (unconditional version): `E|n⁻¹ ∑ᵢ (Yᵢ − E Yᵢ)| → 0`.
* `lln_lipschitz`: Proposition 3.1 (unconditional version), in `L²`.

The paper's proof bounds the diagonal by `4nk²`; we keep the pairs at distance `0` explicit as
`δ^∂(0)`, which is `1` when `d i j = 0 ↔ i = j`.

`d` is `ℕ`-valued and bounded, so every pair of nodes is in some shell. The paper's Section 4 puts
disconnected nodes at distance `∞`; its sums over `s ≥ 1` then omit those pairs, and Theorem 3.1 and
Proposition 3.1 fail as printed (empty graph, all `Yᵢ` equal to one Rademacher variable; checked by
hand and in the Python test, not in Lean).
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Real Finset Filter Topology

namespace ExperimentLib
namespace KMS

section Finite

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype ι] {Y : ι → Ω → ℝ} {d : ι → ι → ℕ} {θ : ℕ → ℝ} {C : ℝ}

/-- `Var(∑ᵢ g(Yᵢ))` for a bounded Lipschitz `g` (KMS proof of Theorem 3.1 and Proposition 3.1). -/
theorem variance_sum_comp_le (hmeas : ∀ i, Measurable (Y i))
    (hψ : IsPsiDependent P Y d θ C) {D : ℕ} (hD : ∀ i j, d i j ≤ D)
    {g : ℝ → ℝ} {B L : ℝ} (hgm : Measurable g) (hgB : ∀ x, |g x| ≤ B)
    (hgL : ∀ x y, |g x - g y| ≤ L * |x - y|) :
    variance (fun ω ↦ ∑ i, g (Y i ω)) P ≤
      Fintype.card ι * (2 * B ^ 2 * deltaShell d 0 1 +
        C * (B + L) ^ 2 * ∑ s ∈ Icc 1 D, deltaShell d s 1 * θ s) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hgB 0)
  have hm : ∀ i, Measurable fun ω ↦ g (Y i ω) := fun i ↦ hgm.comp (hmeas i)
  have hgi : ∀ i, MemLp (fun ω ↦ g (Y i ω)) 2 P := fun i ↦
    MemLp.of_bound (hm i).aestronglyMeasurable B (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs]; exact hgB _)
  rw [variance_sum_eq univ hgi]
  -- Pairwise bound.
  set ρ : ℕ → ℝ := fun s ↦ if s = 0 then 2 * B ^ 2 else C * (B + L) ^ 2 * θ s
  have hpair : ∀ i j, pcov P (fun ω ↦ g (Y i ω)) (fun ω ↦ g (Y j ω)) ≤ ρ (d i j) := by
    intro i j
    refine (le_abs_self _).trans ?_
    simp only [ρ]
    split_ifs with h0
    · have hint : ∀ k, ∫ ω, |g (Y k ω)| ∂P ≤ B := fun k ↦
        integral_le_const_of_abs_le (hm k) fun ω ↦ hgB _
      have := abs_pcov_le_crude (P := P) (F := fun ω ↦ g (Y i ω)) (G := fun ω ↦ g (Y j ω))
        (a := B * B) (b := B) (c := B)
        (integral_le_const_of_abs_le ((hm i).mul (hm j)) fun ω ↦ by
          rw [Pi.mul_apply, abs_mul]; exact mul_le_mul (hgB _) (hgB _) (abs_nonneg _) hB)
        (hint i) (hint j)
      nlinarith
    · have hs : 0 < d i j := Nat.pos_of_ne_zero h0
      have hL : LipOn {i} L (fun x ↦ g (x i)) := fun x y ↦ by simpa using hgL (x i) (y i)
      have hL' : LipOn {j} L (fun x ↦ g (x j)) := fun x y ↦ by simpa using hgL (x j) (y j)
      have := hψ {i} {j} (d i j) hs (by simp) (fun x ↦ g (x i)) (fun x ↦ g (x j)) B L B L
        (fun x ↦ hgB _) hL (fun x ↦ hgB _) hL'
      simp only [Finset.card_singleton, Nat.cast_one, mul_one] at this
      calc _ ≤ C * (B + L) * (B + L) * θ (d i j) := this
        _ = _ := by ring
  have hsum : ∑ i, ∑ j, pcov P (fun ω ↦ g (Y i ω)) (fun ω ↦ g (Y j ω)) ≤
      ∑ i, ∑ j, ρ (d i j) * ((fun _ _ _ ↦ (1 : ℝ)) (d i j) i j) := by
    refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_
    simpa using hpair i j
  rw [sum_sum_eq_sum_shell d hD ρ (fun _ _ _ ↦ (1 : ℝ))] at hsum
  refine hsum.trans (le_of_eq ?_)
  have hshell : ∀ s, ∑ i, ∑ _k ∈ shell d s i, (1 : ℝ) = Fintype.card ι * deltaShell d s 1 := by
    intro s
    rcases Nat.eq_zero_or_pos (Fintype.card ι) with hn | hn
    · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hn
      simp
    · unfold deltaShell
      rw [mul_div_cancel₀ _ (by exact_mod_cast hn.ne')]
      simp
  have hr : range (D + 1) = insert 0 (Icc 1 D) := by
    ext s; simp only [mem_range, mem_insert, mem_Icc]; omega
  rw [hr, sum_insert (by simp)]
  simp only [ρ, ite_true, hshell]
  rw [mul_add, mul_sum, mul_sum]
  congr 1
  · ring
  · refine sum_congr rfl fun s hs ↦ ?_
    rw [ite_eq_right (by have := (mem_Icc.mp hs).1; omega)]
    ring

/-- **Finite-`n` LLN bound** (proof of KMS Theorem 3.1), for any censoring level `K ≥ 1`. -/
theorem lln_bound {p M : ℝ} (hY : MomentBound P Y p M) (hp : 1 < p)
    (hψ : IsPsiDependent P Y d θ C) {D : ℕ} (hD : ∀ i j, d i j ≤ D)
    (hn : 0 < Fintype.card ι) {K : ℝ} (hK : 1 ≤ K) :
    ∫ ω, |(∑ i, (Y i ω - ∫ ω', Y i ω' ∂P)) / Fintype.card ι| ∂P ≤
      sqrt ((2 * K ^ 2 * deltaShell d 0 1 +
        C * (K + 1) ^ 2 * ∑ s ∈ Icc 1 D, deltaShell d s 1 * θ s) / Fintype.card ι) +
      2 * (K ^ (1 - p) * M) := by
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hK
  have hn' : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hn
  set n : ℝ := (Fintype.card ι : ℝ)
  set φ : ι → Ω → ℝ := fun i ω ↦ censor K (Y i ω)
  set Z : Ω → ℝ := fun ω ↦ ∑ i, φ i ω
  have hφm : ∀ i, Measurable (φ i) := fun i ↦ hY.measurable_censor K i
  have hφ2 : ∀ i, MemLp (φ i) 2 P := fun i ↦
    MemLp.of_bound (hφm i).aestronglyMeasurable K (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs]; exact abs_censor_le hK0.le _)
  have hZ2 : MemLp Z 2 P := memLp_sum_apply' univ fun i _ ↦ hφ2 i
  have hφi : ∀ i, Integrable (φ i) P := fun i ↦ (hφ2 i).integrable one_le_two
  have hYi : ∀ i, Integrable (Y i) P := fun i ↦ hY.integrable hp.le i
  have hTi : ∀ i, Integrable (fun ω ↦ |tail K Y i ω|) P := fun i ↦ (hY.tail1 hp.le hK0 i).1
  have hTi' : ∀ i, Integrable (tail K Y i) P := fun i ↦
    ((hYi i).sub (hφi i))
  -- Decompose.
  have hdec : ∀ ω, (∑ i, (Y i ω - ∫ ω', Y i ω' ∂P)) =
      (Z ω - ∫ ω', Z ω' ∂P) + ∑ i, (tail K Y i ω - ∫ ω', tail K Y i ω' ∂P) := by
    intro ω
    have hZint : ∫ ω', Z ω' ∂P = ∑ i, ∫ ω', φ i ω' ∂P := integral_finsetSum _ fun i _ ↦ hφi i
    have htint : ∀ i, ∫ ω', tail K Y i ω' ∂P = ∫ ω', Y i ω' ∂P - ∫ ω', φ i ω' ∂P := fun i ↦
      integral_sub (hYi i) (hφi i)
    simp only [Z, hZint, tail, φ, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    have h := integral_sub (hYi i) (hφi i)
    simp only [φ] at h
    rw [h]; ring
  have hpt : ∀ ω, |(∑ i, (Y i ω - ∫ ω', Y i ω' ∂P)) / n| ≤
      |Z ω - ∫ ω', Z ω' ∂P| / n + ∑ i, (|tail K Y i ω| + ∫ ω', |tail K Y i ω'| ∂P) / n := by
    intro ω
    rw [hdec, abs_div, abs_of_pos hn', ← sum_div, ← add_div]
    refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add le_rfl ?_)) hn'.le
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
    exact (abs_sub _ _).trans (add_le_add le_rfl (abs_integral_le_integral_abs))
  have hI1 : Integrable (fun ω ↦ |Z ω - ∫ ω', Z ω' ∂P| / n) P :=
    (((hZ2.integrable one_le_two).sub (integrable_const _)).abs).div_const _
  have hI2 : Integrable (fun ω ↦ ∑ i, (|tail K Y i ω| + ∫ ω', |tail K Y i ω'| ∂P) / n) P :=
    integrable_sum_apply' _ fun i _ ↦ ((hTi i).add (integrable_const _)).div_const _
  have hmeasL : AEStronglyMeasurable
      (fun ω ↦ |(∑ i, (Y i ω - ∫ ω', Y i ω' ∂P)) / n|) P :=
    ((Finset.measurable_sum _ fun i _ ↦ (hY.meas i).sub_const _).div_const _).abs
      |>.aestronglyMeasurable
  calc ∫ ω, |(∑ i, (Y i ω - ∫ ω', Y i ω' ∂P)) / n| ∂P
      ≤ ∫ ω, (|Z ω - ∫ ω', Z ω' ∂P| / n +
          ∑ i, (|tail K Y i ω| + ∫ ω', |tail K Y i ω'| ∂P) / n) ∂P :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (hI1.add hI2)
          (ae_of_all _ hpt)
    _ = (∫ ω, |Z ω - ∫ ω', Z ω' ∂P| ∂P) / n +
          ∑ i, (2 * ∫ ω, |tail K Y i ω| ∂P) / n := by
        have hJ : ∀ i, Integrable
            (fun a ↦ (|tail K Y i a| + ∫ ω', |tail K Y i ω'| ∂P) / n) P := fun i ↦
          ((hTi i).add (integrable_const _)).div_const _
        rw [integral_add hI1 hI2, integral_div, integral_finsetSum _ fun i _ ↦ hJ i]
        congr 1
        refine sum_congr rfl fun i _ ↦ ?_
        rw [integral_div]
        have hadd : ∫ a, (|tail K Y i a| + ∫ ω', |tail K Y i ω'| ∂P) ∂P =
            ∫ a, |tail K Y i a| ∂P + ∫ ω', |tail K Y i ω'| ∂P := by
          rw [integral_add (hTi i) (integrable_const _), integral_const]; simp
        rw [hadd]; ring
    _ ≤ sqrt (variance Z P) / n + ∑ _i : ι, 2 * (K ^ (1 - p) * M) / n := by
        refine add_le_add (div_le_div_of_nonneg_right
          (integral_abs_sub_integral_le_sqrt_variance' hZ2) hn'.le)
          (sum_le_sum fun i _ ↦ div_le_div_of_nonneg_right ?_ hn'.le)
        linarith [(hY.tail1 hp.le hK0 i).2]
    _ ≤ _ := by
        rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hn'.ne']
        refine add_le_add ?_ le_rfl
        have hV := variance_sum_comp_le (P := P) hY.meas hψ hD (g := censor K) (B := K) (L := 1)
          (continuous_censor K).measurable (fun x ↦ abs_censor_le hK0.le x)
          (fun x y ↦ by simpa using abs_censor_sub_censor_le K x y)
        calc sqrt (variance Z P) / n = sqrt (variance Z P / n ^ 2) := by
              rw [sqrt_div' _ (by positivity), sqrt_sq hn'.le]
          _ ≤ _ := by
              refine sqrt_le_sqrt ?_
              rw [div_le_div_iff₀ (by positivity) hn', sq]
              nlinarith [hV]

omit [IsProbabilityMeasure P] in
/-- With `d i j = 0 → i = j`, every shell `N^∂(i; 0)` has at most one node, so `δ^∂(0) ≤ 1`. -/
lemma deltaShell_zero_le_one (hd0 : ∀ i j, d i j = 0 → i = j) : deltaShell d 0 1 ≤ 1 := by
  unfold deltaShell
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hn | hn
  · simp [hn]
  have hn' : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hn
  rw [div_le_one hn']
  calc ∑ i, ((shell d 0 i).card : ℝ) ^ (1 : ℝ) ≤ ∑ _i : ι, (1 : ℝ) := by
        refine sum_le_sum fun i _ ↦ ?_
        rw [rpow_one]
        have : (shell d 0 i).card ≤ 1 := by
          refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
          simp only [shell, mem_filter, mem_univ, true_and] at ha hb
          rw [← hd0 i a ha, ← hd0 i b hb]
        exact_mod_cast this
    _ = Fintype.card ι := by simp

end Finite

section Asymptotic

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
  {Y : ∀ n, ι n → Ω n → ℝ} {d : ∀ n, ι n → ι n → ℕ} {θ : ℕ → ℕ → ℝ} {C : ℝ} {D : ℕ → ℕ}

/-- **KMS Theorem 3.1 (LLN)**, unconditional version: under ψ-dependence, a uniform
`L^{1+ε}` bound (Assumption 3.1, `p = 1 + ε`) and `n⁻¹ ∑_{s ≥ 1} δ^∂_n(s) θ_{n,s} → 0`
(Assumption 3.2), `E|n⁻¹ ∑ᵢ (Yᵢ − E Yᵢ)| → 0`. The network distance must vanish only on the
diagonal and be bounded by some `Dₙ`, and `n → ∞`. -/
theorem lln {p M : ℝ} (hY : ∀ n, MomentBound (P n) (Y n) p M) (hp : 1 < p)
    (hψ : ∀ n, IsPsiDependent (P n) (Y n) (d n) (θ n) C)
    (hd0 : ∀ n i j, d n i j = 0 → i = j) (hD : ∀ n i j, d n i j ≤ D n)
    (hn : Tendsto (fun n ↦ (Fintype.card (ι n) : ℝ)) atTop atTop)
    (hA : Tendsto (fun n ↦ (∑ s ∈ Icc 1 (D n), deltaShell (d n) s 1 * θ n s) /
      Fintype.card (ι n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ ω, |(∑ i, (Y n i ω - ∫ ω', Y n i ω' ∂P n)) / Fintype.card (ι n)| ∂P n)
      atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha ↦ Eventually.of_forall fun n ↦
    lt_of_lt_of_le ha (integral_nonneg fun _ ↦ abs_nonneg _), fun a ha ↦ ?_⟩
  have hKt : Tendsto (fun K : ℝ ↦ 2 * (K ^ (1 - p) * M)) atTop (𝓝 0) := by
    have h := tendsto_rpow_neg_atTop (by linarith : 0 < p - 1)
    simp only [neg_sub] at h
    simpa using (h.mul_const M).const_mul 2
  obtain ⟨K, hK, hK1⟩ := ((hKt.eventually (gt_mem_nhds (half_pos ha))).and
    (eventually_ge_atTop 1)).exists
  have hG : Tendsto (fun n ↦ sqrt (2 * K ^ 2 * (Fintype.card (ι n) : ℝ)⁻¹ +
      C * (K + 1) ^ 2 * ((∑ s ∈ Icc 1 (D n), deltaShell (d n) s 1 * θ n s) /
        Fintype.card (ι n)))) atTop (𝓝 0) := by
    have := ((tendsto_const_nhds (x := 2 * K ^ 2)).mul (tendsto_inv_atTop_zero.comp hn)).add
      ((tendsto_const_nhds (x := C * (K + 1) ^ 2)).mul hA)
    simpa using this.sqrt
  filter_upwards [hG.eventually (gt_mem_nhds (half_pos ha)), hn.eventually (eventually_ge_atTop 1)]
    with n hGn hn1
  have hpos : 0 < Fintype.card (ι n) := by exact_mod_cast (zero_lt_one.trans_le hn1)
  have hn' : (0 : ℝ) < Fintype.card (ι n) := by exact_mod_cast hpos
  refine (lln_bound (hY n) hp (hψ n) (hD n) hpos hK1).trans_lt ?_
  have hδ := deltaShell_zero_le_one (hd0 n)
  have hδ0 : 0 ≤ deltaShell (d n) 0 1 :=
    div_nonneg (sum_nonneg fun _ _ ↦ rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)
  have hle : sqrt ((2 * K ^ 2 * deltaShell (d n) 0 1 + C * (K + 1) ^ 2 *
      ∑ s ∈ Icc 1 (D n), deltaShell (d n) s 1 * θ n s) / Fintype.card (ι n)) ≤
      sqrt (2 * K ^ 2 * (Fintype.card (ι n) : ℝ)⁻¹ + C * (K + 1) ^ 2 *
        ((∑ s ∈ Icc 1 (D n), deltaShell (d n) s 1 * θ n s) / Fintype.card (ι n))) := by
    refine sqrt_le_sqrt ?_
    rw [add_div, mul_div_assoc (C * (K + 1) ^ 2), div_eq_mul_inv (2 * K ^ 2 * _)]
    refine add_le_add ?_ le_rfl
    have : 0 ≤ 2 * K ^ 2 := by positivity
    have hinv : 0 ≤ (Fintype.card (ι n) : ℝ)⁻¹ := by positivity
    calc 2 * K ^ 2 * deltaShell (d n) 0 1 * (Fintype.card (ι n) : ℝ)⁻¹
        ≤ 2 * K ^ 2 * 1 * (Fintype.card (ι n) : ℝ)⁻¹ := by gcongr
      _ = _ := by ring
  linarith

/-- **KMS Proposition 3.1**, unconditional version: for a bounded Lipschitz `g`,
`Var(n⁻¹ ∑ᵢ g(Yᵢ)) → 0` under Assumption 3.2 (so `n⁻¹ ∑ᵢ (g(Yᵢ) − E g(Yᵢ)) → 0` in `L²`). -/
theorem lln_lipschitz (hmeas : ∀ n i, Measurable (Y n i))
    (hψ : ∀ n, IsPsiDependent (P n) (Y n) (d n) (θ n) C)
    (hd0 : ∀ n i j, d n i j = 0 → i = j) (hD : ∀ n i j, d n i j ≤ D n)
    {g : ℝ → ℝ} {B L : ℝ} (hgm : Measurable g) (hgB : ∀ x, |g x| ≤ B)
    (hgL : ∀ x y, |g x - g y| ≤ L * |x - y|)
    (hn : Tendsto (fun n ↦ (Fintype.card (ι n) : ℝ)) atTop atTop)
    (hA : Tendsto (fun n ↦ (∑ s ∈ Icc 1 (D n), deltaShell (d n) s 1 * θ n s) /
      Fintype.card (ι n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ variance (fun ω ↦ (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, g (Y n i ω)) (P n))
      atTop (𝓝 0) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hgB 0)
  have hG : Tendsto (fun n ↦ 2 * B ^ 2 * (Fintype.card (ι n) : ℝ)⁻¹ +
      C * (B + L) ^ 2 * ((∑ s ∈ Icc 1 (D n), deltaShell (d n) s 1 * θ n s) /
        Fintype.card (ι n))) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := 2 * B ^ 2)).mul (tendsto_inv_atTop_zero.comp hn)).add
      ((tendsto_const_nhds (x := C * (B + L) ^ 2)).mul hA)
  refine squeeze_zero' (Eventually.of_forall fun n ↦ variance_nonneg _ _) ?_ hG
  filter_upwards [hn.eventually (eventually_ge_atTop 1)] with n hn1
  have hn' : (0 : ℝ) < Fintype.card (ι n) := zero_lt_one.trans_le hn1
  rw [variance_const_mul]
  have hV := variance_sum_comp_le (P := P n) (hmeas n) (hψ n) (hD n) hgm hgB hgL
  have hδ := deltaShell_zero_le_one (hd0 n)
  have hδ0 : 0 ≤ deltaShell (d n) 0 1 :=
    div_nonneg (sum_nonneg fun _ _ ↦ rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)
  set N : ℝ := (Fintype.card (ι n) : ℝ)
  set S := ∑ s ∈ Icc 1 (D n), deltaShell (d n) s 1 * θ n s
  calc N⁻¹ ^ 2 * variance (fun ω ↦ ∑ i, g (Y n i ω)) (P n)
      ≤ N⁻¹ ^ 2 * (N * (2 * B ^ 2 * deltaShell (d n) 0 1 + C * (B + L) ^ 2 * S)) :=
        mul_le_mul_of_nonneg_left hV (by positivity)
    _ = 2 * B ^ 2 * deltaShell (d n) 0 1 * N⁻¹ + C * (B + L) ^ 2 * (S / N) := by
        field_simp
    _ ≤ 2 * B ^ 2 * N⁻¹ + C * (B + L) ^ 2 * (S / N) := by
        have : 0 ≤ 2 * B ^ 2 * N⁻¹ := by positivity
        nlinarith

end Asymptotic

end KMS
end ExperimentLib
