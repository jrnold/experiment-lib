module

public import PaperLib.Probability.EmpiricalProcess.DudleyContinuity
public import PaperLib.Probability.EmpiricalProcess.LipschitzCovering
public import PaperLib.Statistics.HighDimensional.SubgaussianProcess
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# Weighted empirical processes indexed by a Lipschitz class

Let `Z_1, …, Z_m` be independent draws from `μ`, let `a` be fixed weights with `∑ a_τ² ≤ s²`, and
let `g_y`, for `y` in `ι → ℝ`, be functions with `|g_y - g_z| ≤ L ‖y - z‖`. The process
`X(y) = ∑ a_τ (g_y(Z_τ) - ∫ g_y dμ)` has sub-Gaussian increments by Hoeffding's lemma, so Dudley's
theorem bounds its supremum over balls. All bounds hold for every sample size, every law, and every
such class, with constants that depend only on `ι`, `L`, and `s`. The weights can thus be random and
independent of the sample, as in the exchangeable bootstrap.

## Main definitions

* `centeredSum`: the process `X`.
* `cubeChainConst`: the constant of Dudley's theorem for the unit cube.

## Main results

* `dudleyEntropyLinteg_unitCube_lt_top`: the unit cube has a finite entropy integral.
* `measure_ball_increment_le`: a sub-Gaussian tail for the supremum of `|X(y) - X(c)|` over a ball.
* `exists_modulus`: equicontinuity in probability over bounded sets.
* `exists_uniform_small`: if the second moments of `g_y` are small, so is the supremum of `|X|`.
* `measure_dyadic_increment_le`: a bound on `|X(y) - X(c)|` at every distance from `c`.

## References

* [vandervaart1996weak] van der Vaart and Wellner, *Weak Convergence and Empirical Processes*,
  Sections 2.2 and 2.7.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal NNReal

namespace ExperimentLib.Probability.EmpiricalProcess

variable {ι : Type*} [Fintype ι]

/-! ### The entropy of the unit cube -/

/-- [The unit cube has at most `(2 / ε)^n` balls in a minimal `ε`-net](goal). -/
theorem exists_unitCube_net {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (Metric.coveringNumber (Real.toNNReal ε) (Set.univ : Set (ι → Set.Icc (0 : ℝ) 1)) : ℝ≥0∞) ≤
      ENNReal.ofReal ((2 / ε) ^ Fintype.card ι) ∧
    ∃ C : Finset (ι → Set.Icc (0 : ℝ) 1),
      Metric.IsCover (Real.toNNReal ε) Set.univ (C : Set (ι → Set.Icc (0 : ℝ) 1)) ∧
      (C.card : ℝ) ≤ (2 / ε) ^ Fintype.card ι := by
  have h1 : ∀ x : Set.Icc (0 : ℝ) 1, ENNReal.ofReal (ε / 2) ≤
      volume (Metric.closedBall x (ε / 2)) := fun x => by
    rcases le_total (x : ℝ) (1 / 2) with h | h
    · set y : Set.Icc (0 : ℝ) 1 := ⟨x + ε / 2, by linarith [x.2.1], by linarith⟩
      refine le_trans (le_of_eq ?_) (measure_mono (s := Set.Icc x y) fun z hz => ?_)
      · rw [unitInterval.volume_Icc]; simp [y]
      · have h2 : (x : ℝ) ≤ z := hz.1
        have h3 : (z : ℝ) ≤ x + ε / 2 := hz.2
        rw [Metric.mem_closedBall, Subtype.dist_eq, Real.dist_eq, abs_le]
        constructor <;> linarith
    · set y : Set.Icc (0 : ℝ) 1 := ⟨x - ε / 2, by linarith, by linarith [x.2.2]⟩
      refine le_trans (le_of_eq ?_) (measure_mono (s := Set.Icc y x) fun z hz => ?_)
      · rw [unitInterval.volume_Icc]; simp [y]
      · have h2 : (x : ℝ) - ε / 2 ≤ z := hz.1
        have h3 : (z : ℝ) ≤ x := hz.2
        rw [Metric.mem_closedBall, Subtype.dist_eq, Real.dist_eq, abs_le]
        constructor <;> linarith
  have h2 : ∀ x : ι → Set.Icc (0 : ℝ) 1, ENNReal.ofReal ((ε / 2) ^ Fintype.card ι) ≤
      (volume : Measure (ι → Set.Icc (0 : ℝ) 1)) (Metric.closedBall x (ε / 2)) := fun x => by
    rw [closedBall_pi _ (by positivity), volume_pi, Measure.pi_pi,
      ENNReal.ofReal_pow (by positivity)]
    exact (prod_const _).symm.trans_le (prod_le_prod fun i _ => h1 (x i))
  have h3 : (volume : Measure (ι → Set.Icc (0 : ℝ) 1)).real Set.univ / (ε / 2) ^ Fintype.card ι =
      (2 / ε) ^ Fintype.card ι := by
    rw [probReal_univ, one_div, ← inv_pow, inv_div]
  have hm : 0 < (ε / 2) ^ Fintype.card ι := by positivity
  refine ⟨(Metric.coveringNumber_le_of_le_measure_closedBall hε hm h2).trans_eq (by rw [h3]), ?_⟩
  obtain ⟨C, h4, h5⟩ := Metric.exists_finset_isCover_card_le_of_le_measure_closedBall hε hm h2
  exact ⟨C, h4, h5.trans_eq h3⟩

/-- [The unit cube with the supremum distance has a finite Dudley entropy integral](goal). -/
theorem dudleyEntropyLinteg_unitCube_lt_top :
    dudleyEntropyLinteg (Set.univ : Set (ι → Set.Icc (0 : ℝ) 1)) 1 < ⊤ := by
  set n : ℕ := Fintype.card ι
  set K : ℝ := √(2 * n)
  have hcov : ∀ ε : ℝ, ε ∈ Set.Ioc (0 : ℝ) 1 →
      (metricEntropy (Set.univ : Set (ι → Set.Icc (0 : ℝ) 1)) ε) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (K * ε ^ (-(1 / 2 : ℝ))) := fun ε hε => by
    have hε0 := hε.1
    have h1 := (exists_unitCube_net (ι := ι) hε.1 hε.2).1
    set N := Metric.coveringNumber (Real.toNNReal ε) (Set.univ : Set (ι → Set.Icc (0 : ℝ) 1))
    have hN : N ≠ ⊤ := fun h => by
      rw [h] at h1
      exact absurd h1 (by simp)
    have h2 : (N.toNat : ℝ) ≤ (2 / ε) ^ n := by
      rw [← ENat.natCast_toNat hN, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast] at h1
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
    have h3 : (0 : ℝ) < N.toNat := by
      refine Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h0 => ?_)
      have h4 : N = 0 := by rw [← ENat.natCast_toNat hN, h0]; rfl
      exact (Metric.coveringNumber_pos_iff.mpr Set.univ_nonempty).ne' h4
    have h4 : Real.log N.toNat ≤ 2 * n / ε := by
      refine (Real.log_le_log h3 h2).trans ?_
      rw [Real.log_pow]
      have h5 := Real.log_le_self (x := 2 / ε) (by positivity)
      calc (n : ℝ) * Real.log (2 / ε) ≤ n * (2 / ε) := by gcongr
        _ = 2 * n / ε := by ring
    rw [metricEntropy_eq_ofReal_log hN,
      ENNReal.ofReal_rpow_of_nonneg (Real.log_natCast_nonneg _) (by norm_num),
      ← Real.sqrt_eq_rpow]
    refine ENNReal.ofReal_le_ofReal ((Real.sqrt_le_sqrt h4).trans_eq ?_)
    rw [Real.sqrt_div (by positivity), Real.rpow_neg hε0.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
  have hint : IntegrableOn (fun ε : ℝ => K * ε ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 1) :=
    ((intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))).1).const_mul _
  refine (setLIntegral_mono' measurableSet_Ioc hcov).trans_lt ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hint ((ae_restrict_mem measurableSet_Ioc).mono
    fun ε hε => mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hε.1.le _))]
  exact ENNReal.ofReal_lt_top

/-! ### Suprema over balls -/

/-- [A multiple of a sub-Gaussian variable is sub-Gaussian](goal), with [any larger
parameter](hyp:hd). -/
theorem const_mul_of_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ} {c d : ℝ≥0}
    (h : HasSubgaussianMGF Y c P) (a : ℝ) (hd : a ^ 2 * c ≤ d) :
    HasSubgaussianMGF (fun ω => a * Y ω) d P :=
  (h.const_mul a).mono (NNReal.coe_le_coe.mp hd)

/-- [Twice the constant of Dudley's theorem](goal) for processes on the unit cube. -/
noncomputable def cubeChainConst (ι : Type*) [Fintype ι] : ℝ :=
  2 * dudleySupConst (dudleyEntropyLinteg (Set.univ : Set (ι → Set.Icc (0 : ℝ) 1)) 1).toReal
    (Metric.diam (Set.univ : Set (ι → Set.Icc (0 : ℝ) 1))) (1 : ℝ≥0)

theorem cubeChainConst_pos : 0 < cubeChainConst ι :=
  mul_pos two_pos (dudleySupConst_pos _ _ _)

section Ball

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : (ι → ℝ) → Ω → ℝ} {L : ℝ}

/-- **The supremum over a ball.** If [the increments of a continuous process are sub-Gaussian with
parameter `(L ‖y - z‖)²`](hyp:hm,hcont,hinc), then [the largest increment from the center of a ball
of radius `r` exceeds `A (1 + u) L r` with probability at most `4 exp(-u² / 2)`](goal). -/
theorem measure_ball_increment_le (hm : ∀ y, Measurable (X y)) (hcont : ∀ ω, Continuous (X · ω))
    (hL : 0 < L) (hinc : ∀ y z, HasSubgaussianMGF (fun ω => X y ω - X z ω)
      (Real.toNNReal (L * ‖y - z‖) ^ 2) P) (c : ι → ℝ) {r : ℝ} (hr : 0 < r) {u : ℝ} (hu : 0 ≤ u) :
    P {ω | ∃ y, ‖y - c‖ ≤ r ∧ cubeChainConst ι * (1 + u) * (L * r) < |X y ω - X c ω|} ≤
      ENNReal.ofReal (4 * Real.exp (-u ^ 2 / 2)) := by
  set φ : (ι → Set.Icc (0 : ℝ) 1) → ι → ℝ := fun z i => c i + r * (2 * (z i : ℝ) - 1) with hφ
  have hLr : 0 < 2 * (L * r) := by positivity
  set Y : (ι → Set.Icc (0 : ℝ) 1) → Ω → ℝ := fun z ω => (2 * (L * r))⁻¹ * (X (φ z) ω - X c ω)
  have hφd : ∀ z z', ‖φ z - φ z'‖ ≤ 2 * r * dist z z' := fun z z' => by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    have h1 : |(z i : ℝ) - z' i| ≤ dist z z' := dist_le_pi_dist z z' i
    rw [Pi.sub_apply, Real.norm_eq_abs, show φ z i - φ z' i = 2 * r * ((z i : ℝ) - z' i) by
      simp only [hφ]; ring, abs_mul, abs_of_pos (by positivity : 0 < 2 * r)]
    gcongr
  have hφc : ∀ z, ‖φ z - c‖ ≤ r := fun z => by
    refine (pi_norm_le_iff_of_nonneg hr.le).mpr fun i => ?_
    rw [Pi.sub_apply, Real.norm_eq_abs, show φ z i - c i = r * (2 * (z i : ℝ) - 1) by
      simp only [hφ]; ring, abs_mul, abs_of_pos hr]
    refine mul_le_of_le_one_right hr.le (abs_le.mpr ⟨?_, ?_⟩) <;> linarith [(z i).2.1, (z i).2.2]
  have key : ∀ (y z : ι → ℝ) (d : ℝ≥0), ‖y - z‖ ≤ 2 * r * d →
      HasSubgaussianMGF (fun ω => (2 * (L * r))⁻¹ * (X y ω - X z ω)) (d ^ 2) P :=
    fun y z d hd => by
    refine const_mul_of_le (hinc y z) _ ?_
    push_cast
    rw [Real.coe_toNNReal _ (by positivity), ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    rw [inv_mul_le_iff₀ hLr]
    calc L * ‖y - z‖ ≤ L * (2 * r * d) := by gcongr
      _ = _ := by ring
  have hYinc : IsSubgaussianIncrementProcess Y 1 P := by
    refine ⟨fun z => ((hm _).sub (hm _)).const_mul _, fun z z' => ?_⟩
    rw [one_mul]
    refine (key (φ z) (φ z') (nnDist z z') (hφd z z')).congr (.of_forall fun ω => ?_)
    simp only [Y]; ring
  have hYb : ∀ z, HasSubgaussianMGF (Y z) ((1 : ℝ≥0) ^ 2) P := fun z =>
    key (φ z) c 1 ((hφc z).trans (by push_cast; linarith))
  have hφcont : Continuous φ := by fun_prop
  have hYc : ∀ ω, Continuous fun z => Y z ω := fun ω =>
    (((hcont ω).comp hφcont).sub continuous_const).const_mul _
  have h1 := (hYinc.ae_continuous_and_bounds_of_isSeparableProcess
    dudleyEntropyLinteg_unitCube_lt_top hYb
      (isSeparableProcess_of_ae_continuous (.of_forall hYc))).2.1 u hu
  refine le_trans (measure_mono fun ω hω => ?_) ((ENNReal.le_ofReal_iff_toReal_le
    (measure_ne_top _ _) (by positivity)).mpr h1)
  obtain ⟨y, hy, hy1⟩ := hω
  set z : ι → Set.Icc (0 : ℝ) 1 := fun i => ⟨((y i - c i) / r + 1) / 2, by
    have h2 := abs_le.mp ((norm_le_pi_norm (y - c) i).trans hy)
    have h3 : -1 ≤ (y i - c i) / r := by rw [le_div_iff₀ hr]; simpa using h2.1
    linarith, by
    have h2 := abs_le.mp ((norm_le_pi_norm (y - c) i).trans hy)
    have h3 : (y i - c i) / r ≤ 1 := by rw [div_le_one hr]; simpa using h2.2
    linarith⟩
  have hz : φ z = y := by
    funext i
    simp only [hφ, z]
    field_simp
    ring
  have h2 : |Y z ω| ≤ ⨆ z, |Y z ω| := le_ciSup (f := fun z => |Y z ω|)
    (isCompact_range (hYc ω).abs).bddAbove z
  refine Set.mem_ofPred.mpr (le_trans ?_ h2)
  simp only [Y, hz, abs_mul, abs_inv, abs_of_pos hLr]
  rw [le_inv_mul_iff₀ hLr]
  refine le_of_eq_of_le ?_ hy1.le
  rw [cubeChainConst]
  ring

/-- **A bound at every distance.** Under the conditions of `measure_ball_increment_le`, [the
probability that `|X(y) - X(c)|` exceeds `A (1 + u + k) L 2^k r` for some `k` and some `y` within
`2^k r` of `c` is at most `12 exp(-u)`](goal). -/
theorem measure_dyadic_increment_le (hm : ∀ y, Measurable (X y))
    (hcont : ∀ ω, Continuous (X · ω)) (hL : 0 < L)
    (hinc : ∀ y z, HasSubgaussianMGF (fun ω => X y ω - X z ω)
      (Real.toNNReal (L * ‖y - z‖) ^ 2) P) (c : ι → ℝ) {r : ℝ} (hr : 0 < r) {u : ℝ} (hu : 0 ≤ u) :
    P {ω | ∃ (k : ℕ) (y : ι → ℝ), ‖y - c‖ ≤ 2 ^ k * r ∧
      cubeChainConst ι * (1 + (u + k)) * (L * (2 ^ k * r)) < |X y ω - X c ω|} ≤
      ENNReal.ofReal (12 * Real.exp (-u)) := by
  have h1 : ∀ k : ℕ, 4 * Real.exp (-(u + k) ^ 2 / 2) ≤
      4 * Real.exp (1 / 2) * Real.exp (-u) * Real.exp (-1) ^ k := fun k => by
    rw [← Real.exp_natCast_mul, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    gcongr
    nlinarith [sq_nonneg (u + k - 1)]
  have h2 : HasSum (fun k : ℕ => 4 * Real.exp (1 / 2) * Real.exp (-u) * Real.exp (-1) ^ k)
      (4 * Real.exp (1 / 2) * Real.exp (-u) * (1 - Real.exp (-1))⁻¹) :=
    (hasSum_geometric_of_lt_one (Real.exp_pos _).le (by simp)).mul_left _
  have h3 : 4 * Real.exp (1 / 2) * Real.exp (-u) * (1 - Real.exp (-1))⁻¹ ≤
      12 * Real.exp (-u) := by
    have h4 : Real.exp (-1) ≤ 0.37 := by linarith [Real.exp_neg_one_lt_d9]
    have h5 : Real.exp (1 / 2) ≤ 1.7 := by
      refine le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) ?_
      rw [← Real.exp_natCast_mul]
      norm_num
      linarith [Real.exp_one_lt_d9]
    have h6 : (1 - Real.exp (-1))⁻¹ ≤ 1.6 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      norm_num at h4 ⊢
      linarith
    have h7 : 0 ≤ (1 - Real.exp (-1))⁻¹ := inv_nonneg.mpr (by linarith)
    calc _ = 4 * (Real.exp (1 / 2) * (1 - Real.exp (-1))⁻¹) * Real.exp (-u) := by ring
      _ ≤ 4 * (1.7 * 1.6) * Real.exp (-u) := by gcongr
      _ ≤ _ := by nlinarith [Real.exp_pos (-u)]
  have h4 : {ω | ∃ (k : ℕ) (y : ι → ℝ), ‖y - c‖ ≤ 2 ^ k * r ∧
      cubeChainConst ι * (1 + (u + k)) * (L * (2 ^ k * r)) < |X y ω - X c ω|} =
      ⋃ k : ℕ, {ω | ∃ y : ι → ℝ, ‖y - c‖ ≤ 2 ^ k * r ∧
        cubeChainConst ι * (1 + (u + k)) * (L * (2 ^ k * r)) < |X y ω - X c ω|} := by
    ext ω; simp
  rw [h4]
  refine (measure_iUnion_le _).trans ((tsum_le_tsum fun k =>
    (measure_ball_increment_le hm hcont hL hinc c (by positivity) (by positivity)).trans
      (ENNReal.ofReal_le_ofReal (h1 k))).trans ?_)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) h2.summable, h2.tsum_eq]
  exact ENNReal.ofReal_le_ofReal h3

end Ball

/-- For [constants `L`, `R`, and `ε`](hyp:hL,hR,hε), [there is a radius `δ` such that every
continuous process with sub-Gaussian increments of parameter `(L ‖y - z‖)²` varies by more than `ε`
between two points within `δ` of each other, in the ball of radius `R`, with probability at most
`ε`](goal). -/
theorem exists_modulus_of_subgaussian (ι : Type*) [Fintype ι] {L R ε : ℝ} (hL : 0 < L) (hR : 0 < R)
    (hε : 0 < ε) : ∃ δ > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (X : (ι → ℝ) → Ω → ℝ), (∀ y, Measurable (X y)) →
      (∀ ω, Continuous (X · ω)) → (∀ y z, HasSubgaussianMGF (fun ω => X y ω - X z ω)
        (Real.toNNReal (L * ‖y - z‖) ^ 2) P) →
      P {ω | ∃ y z, ‖y‖ ≤ R ∧ ‖z - y‖ ≤ δ ∧ ε < |X y ω - X z ω|} ≤ ENNReal.ofReal ε := by
  set A := cubeChainConst ι with hA
  have hA0 : 0 < A := cubeChainConst_pos
  set n : ℕ := Fintype.card ι
  set B : ℝ := ε / (4 * A * L) with hB
  have hB0 : 0 < B := by positivity
  -- the union bound tends to zero as the radius shrinks
  have h1 : Tendsto (fun k : ℝ => (4 * R) ^ n * (4 * Real.exp (3 / 2)) *
      (k ^ (n : ℝ) * Real.exp (-B * k))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero n B hB0).const_mul
      ((4 * R) ^ n * (4 * Real.exp (3 / 2)))
  obtain ⟨k, h2, h3, h4⟩ := ((h1.eventually_lt_const hε).and
    ((eventually_ge_atTop (1 / B)).and (eventually_ge_atTop (max 1 (1 / (2 * R)))))).exists
  have hk : 0 < k := one_pos.trans_le ((le_max_left _ _).trans h4)
  have hδ : 0 < 1 / k := by positivity
  refine ⟨1 / k, hδ, fun {Ω} _ P _ X hm hcont hinc => ?_⟩
  set u : ℝ := B * k - 1 with hu
  have hu0 : 0 ≤ u := by
    rw [div_le_iff₀ hB0] at h3; linarith
  have hη : 0 < 1 / k / (2 * R) := by positivity
  have hη1 : 1 / k / (2 * R) ≤ 1 := by
    have h5 := (le_max_right _ _).trans h4
    rw [div_div, div_le_one (by positivity)]
    rwa [div_le_iff₀ (by positivity)] at h5
  obtain ⟨C, hC, hC1⟩ := (exists_unitCube_net (ι := ι) hη hη1).2
  set φ : (ι → Set.Icc (0 : ℝ) 1) → ι → ℝ := fun z i => R * (2 * (z i : ℝ) - 1) with hφ
  have h5 : {ω | ∃ y z, ‖y‖ ≤ R ∧ ‖z - y‖ ≤ 1 / k ∧ ε < |X y ω - X z ω|} ⊆
      ⋃ w ∈ C, {ω | ∃ y, ‖y - φ w‖ ≤ 2 / k ∧ A * (1 + u) * (L * (2 / k)) <
        |X y ω - X (φ w) ω|} := by
    rintro ω ⟨y, z, hy, hz, hyz⟩
    set w : ι → Set.Icc (0 : ℝ) 1 := fun i => ⟨(y i / R + 1) / 2, by
      have h2 := abs_le.mp ((norm_le_pi_norm y i).trans hy)
      have h3 : -1 ≤ y i / R := by rw [le_div_iff₀ hR]; linarith [h2.1]
      linarith, by
      have h2 := abs_le.mp ((norm_le_pi_norm y i).trans hy)
      have h3 : y i / R ≤ 1 := by rw [div_le_one hR]; exact h2.2
      linarith⟩
    have hw : φ w = y := by
      funext i
      simp only [hφ, w]
      field_simp
      ring
    obtain ⟨w', hw', hd⟩ := hC (Set.mem_univ w)
    have hd' : dist w w' ≤ 1 / k / (2 * R) := by
      have h6 : edist w w' ≤ (Real.toNNReal (1 / k / (2 * R)) : ℝ≥0∞) := hd
      rw [edist_dist] at h6
      exact (ENNReal.ofReal_le_ofReal_iff hη.le).mp h6
    have h6 : ‖y - φ w'‖ ≤ 1 / k := by
      rw [← hw]
      refine (pi_norm_le_iff_of_nonneg hδ.le).mpr fun i => ?_
      have h7 : |(w i : ℝ) - w' i| ≤ dist w w' := dist_le_pi_dist w w' i
      rw [Pi.sub_apply, Real.norm_eq_abs, show φ w i - φ w' i = 2 * R * ((w i : ℝ) - w' i) by
        simp only [hφ]; ring, abs_mul, abs_of_pos (by positivity : 0 < 2 * R)]
      calc 2 * R * |(w i : ℝ) - w' i| ≤ 2 * R * (1 / k / (2 * R)) := by gcongr; exact h7.trans hd'
        _ = 1 / k := by field_simp
    have h7 : A * (1 + u) * (L * (2 / k)) = ε / 2 := by
      rw [hu, hB]; field_simp; ring
    have h8 : ε / 2 < |X y ω - X (φ w') ω| ∨ ε / 2 < |X z ω - X (φ w') ω| := by
      by_contra hcon
      push Not at hcon
      have h9 := abs_sub_le (X y ω) (X (φ w') ω) (X z ω)
      rw [abs_sub_comm (X (φ w') ω)] at h9
      linarith [hcon.1, hcon.2]
    refine Set.mem_iUnion₂.mpr ⟨w', hw', ?_⟩
    have h10 : 1 / k + 1 / k = 2 / k := by ring
    rcases h8 with h8 | h8
    · exact ⟨y, by linarith, by rwa [h7]⟩
    · refine ⟨z, ?_, by rwa [h7]⟩
      calc ‖z - φ w'‖ = ‖(z - y) + (y - φ w')‖ := by rw [sub_add_sub_cancel]
        _ ≤ _ := (norm_add_le _ _).trans (by linarith)
  refine (measure_mono h5).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (sum_le_sum fun w _ => measure_ball_increment_le hm hcont hL hinc (φ w)
    (by positivity : 0 < 2 / k) hu0).trans ?_
  rw [sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ h2.le)
  have h6 : (2 / (1 / k / (2 * R))) ^ n = (4 * R) ^ n * k ^ (n : ℝ) := by
    rw [Real.rpow_natCast, ← mul_pow]; congr 1; field_simp; ring
  have h7 : Real.exp (-u ^ 2 / 2) ≤ Real.exp (3 / 2) * Real.exp (-B * k) := by
    rw [← Real.exp_add]
    gcongr
    nlinarith [sq_nonneg (u - 1)]
  calc (C.card : ℝ) * (4 * Real.exp (-u ^ 2 / 2)) ≤ (4 * R) ^ n * k ^ (n : ℝ) *
        (4 * (Real.exp (3 / 2) * Real.exp (-B * k))) := by rw [← h6]; gcongr
    _ = _ := by ring

/-! ### Sums over a Lipschitz class -/

section Lipschitz

variable {κ Θ Ω : Type*} [Fintype κ] [MeasurableSpace Θ] [MeasurableSpace Ω] {μ : Measure Θ}
  {P : Measure Ω} {θ : κ → Ω → Θ} {a : κ → ℝ} {g : (ι → ℝ) → Θ → ℝ} {s L : ℝ}

/-- The [centered weighted sum](goal) `∑ a_τ (g_y(θ_τ) - ∫ g_y dμ)`. -/
noncomputable def centeredSum (μ : Measure Θ) (a : κ → ℝ) (g : (ι → ℝ) → Θ → ℝ) (z : κ → Θ)
    (y : ι → ℝ) : ℝ :=
  ∑ τ, a τ * (g y (z τ) - ∫ ξ, g y ξ ∂μ)

/-- The [functions `g_y` are measurable and integrable, and `y ↦ g_y(ξ)` is `L`-Lipschitz for every
item](goal). -/
structure IsLipschitzClass (μ : Measure Θ) (g : (ι → ℝ) → Θ → ℝ) (L : ℝ) : Prop where
  measurable : ∀ y, Measurable (g y)
  integrable : ∀ y, Integrable (g y) μ
  lipschitz : ∀ y z ξ, |g y ξ - g z ξ| ≤ L * ‖y - z‖

theorem IsLipschitzClass.continuous_centeredSum [IsProbabilityMeasure μ]
    (hg : IsLipschitzClass μ g L) (hL : 0 < L) (a : κ → ℝ) (z : κ → Θ) :
    Continuous (centeredSum μ a g z) := by
  have h1 : ∀ ξ, Continuous (g · ξ) := fun ξ =>
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L) fun y z => by
      rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hL.le]
      exact hg.lipschitz y z ξ).continuous
  have h2 : Continuous fun y => ∫ ξ, g y ξ ∂μ :=
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L) fun y z => by
      rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hL.le,
        ← integral_sub (hg.integrable y) (hg.integrable z)]
      refine (abs_integral_le_integral_abs).trans ?_
      exact (integral_mono ((hg.integrable y).sub (hg.integrable z)).abs (integrable_const _)
        fun ξ => hg.lipschitz y z ξ).trans_eq (by simp)).continuous
  unfold centeredSum
  fun_prop

theorem measurable_centeredSum (hg : IsLipschitzClass μ g L) (hθ : ∀ τ, Measurable (θ τ))
    (a : κ → ℝ) (y : ι → ℝ) : Measurable fun ω => centeredSum μ a g (θ · ω) y := by
  exact Finset.measurable_fun_sum _ fun τ _ =>
    (((hg.measurable y).comp (hθ τ)).sub_const _).const_mul (a τ)

variable (hθ : ∀ τ, Measurable (θ τ)) (hi : iIndepFun θ P) (hlaw : ∀ τ, P.map (θ τ) = μ)
  (hg : IsLipschitzClass μ g L) (hs : ∑ τ, a τ ^ 2 ≤ s ^ 2)

include hθ hi hlaw hg hs

/-- [The increments of the process are sub-Gaussian with parameter `(s L ‖y - z‖)²`](goal), by
Hoeffding's lemma. -/
theorem hasSubgaussianMGF_centeredSum_sub (hs0 : 0 < s) (hL : 0 < L) (y z : ι → ℝ) :
    HasSubgaussianMGF (fun ω => centeredSum μ a g (θ · ω) y - centeredSum μ a g (θ · ω) z)
      (Real.toNNReal (s * L * ‖y - z‖) ^ 2) P := by
  have := hi.isProbabilityMeasure
  set D : ℝ := L * ‖y - z‖
  have hD : 0 ≤ D := by positivity
  have hd : Measurable fun ξ => g y ξ - g z ξ := (hg.measurable y).sub (hg.measurable z)
  have h1 : ∀ τ, HasSubgaussianMGF (fun ω => a τ * ((g y (θ τ ω) - g z (θ τ ω)) -
      ∫ ω', (g y (θ τ ω') - g z (θ τ ω')) ∂P)) (Real.toNNReal ((a τ * D) ^ 2)) P := fun τ => by
    refine const_mul_of_le (hasSubgaussianMGF_of_mem_Icc (a := -D) (b := D)
      (hd.comp (hθ τ)).aemeasurable
        (.of_forall fun ω => abs_le.mp (hg.lipschitz y z (θ τ ω)))) _ ?_
    rw [Real.coe_toNNReal _ (sq_nonneg _)]
    push_cast
    rw [sub_neg_eq_add, Real.norm_of_nonneg (by linarith)]
    exact le_of_eq (by ring)
  have h2 : iIndepFun (fun τ ω => a τ * ((g y (θ τ ω) - g z (θ τ ω)) -
      ∫ ω', (g y (θ τ ω') - g z (θ τ ω')) ∂P)) P :=
    hi.comp (fun τ ξ => a τ * ((g y ξ - g z ξ) - ∫ ω', (g y (θ τ ω') - g z (θ τ ω')) ∂P))
      fun τ => (hd.sub_const _).const_mul _
  refine ((HasSubgaussianMGF.sum_of_iIndepFun h2 (s := univ) fun τ _ => h1 τ).mono ?_).congr
    (.of_forall fun ω => ?_)
  · rw [← NNReal.coe_le_coe]
    push_cast
    rw [Real.coe_toNNReal _ (by positivity)]
    calc ∑ τ, ((Real.toNNReal ((a τ * D) ^ 2) : ℝ≥0) : ℝ) = (∑ τ, a τ ^ 2) * D ^ 2 := by
          rw [sum_mul]
          exact sum_congr rfl fun τ _ => by rw [Real.coe_toNNReal _ (sq_nonneg _), mul_pow]
      _ ≤ s ^ 2 * D ^ 2 := by gcongr
      _ = _ := by simp only [D]; ring
  · simp only [centeredSum]
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun τ _ => ?_
    have h3 : ∫ ω', (g y (θ τ ω') - g z (θ τ ω')) ∂P = ∫ ξ, g y ξ ∂μ - ∫ ξ, g z ξ ∂μ := by
      rw [← integral_sub (hg.integrable y) (hg.integrable z), ← hlaw τ,
        integral_map (hθ τ).aemeasurable hd.aestronglyMeasurable]
    rw [h3]; ring

/-- [The second moment of the process at one index](goal). -/
theorem integral_centeredSum_sq_le (y : ι → ℝ) (h2 : MemLp (g y) 2 μ) :
    Integrable (fun ω => centeredSum μ a g (θ · ω) y ^ 2) P ∧
      ∫ ω, centeredSum μ a g (θ · ω) y ^ 2 ∂P ≤ s ^ 2 * ∫ ξ, g y ξ ^ 2 ∂μ := by
  have := hi.isProbabilityMeasure
  have hp : ∀ τ, MeasurePreserving (θ τ) P μ := fun τ => ⟨hθ τ, hlaw τ⟩
  set Y : κ → Ω → ℝ := fun τ ω => a τ * (g y (θ τ ω) - ∫ ξ, g y ξ ∂μ)
  have hY : ∀ τ, MemLp (Y τ) 2 P := fun τ =>
    ((h2.comp_measurePreserving (hp τ)).sub (memLp_const _)).const_mul _
  have hY1 : iIndepFun Y P := hi.comp (fun τ ξ => a τ * (g y ξ - ∫ ξ, g y ξ ∂μ))
    fun τ => ((hg.measurable y).sub_const _).const_mul _
  have hm : ∀ τ, ∫ ω, g y (θ τ ω) ∂P = ∫ ξ, g y ξ ∂μ := fun τ => by
    rw [← hlaw τ, integral_map (hθ τ).aemeasurable (hg.measurable y).aestronglyMeasurable]
  have hY0 : ∀ τ, ∫ ω, Y τ ω ∂P = 0 := fun τ => by
    have h : Integrable (fun ω => g y (θ τ ω)) P :=
      (hp τ).integrable_comp_of_integrable (hg.integrable y)
    simp only [Y]
    rw [integral_const_mul, integral_sub h (integrable_const _), hm τ]
    simp
  have hS : MemLp (fun ω => centeredSum μ a g (θ · ω) y) 2 P := memLp_finsetSum _ fun τ _ => hY τ
  refine ⟨hS.integrable_sq, ?_⟩
  have h3 : ∫ ω, centeredSum μ a g (θ · ω) y ∂P = 0 := by
    simp only [centeredSum]
    rw [integral_finsetSum _ fun τ _ => (hY τ).integrable one_le_two]
    exact sum_eq_zero fun τ _ => hY0 τ
  rw [← variance_of_integral_eq_zero hS.aemeasurable h3]
  have h4 := IndepFun.variance_sum (s := univ) (fun τ _ => hY τ)
    fun i _ j _ hij => hY1.indepFun hij
  have hgm : ∀ τ, AEStronglyMeasurable (fun ω => g y (θ τ ω)) P := fun τ =>
    ((hg.measurable y).comp (hθ τ)).aestronglyMeasurable
  have h5 : ∀ τ, Var[Y τ; P] ≤ a τ ^ 2 * ∫ ξ, g y ξ ^ 2 ∂μ := fun τ => by
    have h6 : Var[Y τ; P] = a τ ^ 2 * Var[fun ω => g y (θ τ ω); P] := by
      rw [variance_const_mul, variance_sub_const (hgm τ)]
    rw [h6]
    gcongr
    refine (variance_le_expectation_sq (hgm τ)).trans_eq ?_
    rw [← hlaw τ, integral_map (hθ τ).aemeasurable
      ((hg.measurable y).pow_const 2).aestronglyMeasurable]
    rfl
  calc Var[fun ω => centeredSum μ a g (θ · ω) y; P] = Var[∑ τ, Y τ; P] := by
        congr 1; ext ω; simp [centeredSum, Y]
    _ = ∑ τ, Var[Y τ; P] := h4
    _ ≤ ∑ τ, a τ ^ 2 * ∫ ξ, g y ξ ^ 2 ∂μ := sum_le_sum fun τ _ => h5 τ
    _ = (∑ τ, a τ ^ 2) * ∫ ξ, g y ξ ^ 2 ∂μ := (sum_mul _ _ _).symm
    _ ≤ _ := by gcongr

end Lipschitz

section Uniform

/-- **Equicontinuity in probability.** For [constants `s`, `L`, `R`, and `ε`](hyp:hs0,hL,hR,hε),
[there is a radius `δ` that works for every sample size, law, vector of weights with `∑ a_τ² ≤ s²`,
and `L`-Lipschitz class: the process varies by more than `ε` between two indices within `δ` of each
other, in the ball of radius `R`, with probability at most `ε`](goal). -/
theorem exists_modulus (ι : Type*) [Fintype ι] {s L R ε : ℝ} (hs0 : 0 < s) (hL : 0 < L)
    (hR : 0 < R) (hε : 0 < ε) : ∃ δ > 0, ∀ {κ Θ Ω : Type*} [Fintype κ] [MeasurableSpace Θ]
      [MeasurableSpace Ω] (μ : Measure Θ) [IsProbabilityMeasure μ] (P : Measure Ω)
      (θ : κ → Ω → Θ) (a : κ → ℝ) (g : (ι → ℝ) → Θ → ℝ), (∀ τ, Measurable (θ τ)) →
      iIndepFun θ P → (∀ τ, P.map (θ τ) = μ) → IsLipschitzClass μ g L → ∑ τ, a τ ^ 2 ≤ s ^ 2 →
      P {ω | ∃ y z, ‖y‖ ≤ R ∧ ‖z - y‖ ≤ δ ∧
        ε < |centeredSum μ a g (θ · ω) y - centeredSum μ a g (θ · ω) z|} ≤ ENNReal.ofReal ε := by
  obtain ⟨δ, hδ, h⟩ := exists_modulus_of_subgaussian ι (mul_pos hs0 hL) hR hε
  refine ⟨δ, hδ, fun {κ Θ Ω} _ _ _ μ _ P θ a g hθ hi hlaw hg hs => ?_⟩
  have := hi.isProbabilityMeasure
  exact h P (fun y ω => centeredSum μ a g (θ · ω) y) (measurable_centeredSum hg hθ a)
    (fun ω => hg.continuous_centeredSum hL a _)
      (hasSubgaussianMGF_centeredSum_sub hθ hi hlaw hg hs hs0 hL)

/-- **A uniform bound from second moments.** For [constants `s`, `L`, `R`, and
`ε`](hyp:hs0,hL,hR,hε), [there is a level `ρ` that works for every sample size, law, vector of
weights with `∑ a_τ² ≤ s²`, and `L`-Lipschitz class: if the second moments of the class are at most
`ρ` over the ball of radius `R`, the process exceeds `ε` somewhere in that ball with probability at
most `ε`](goal). -/
theorem exists_uniform_small (ι : Type*) [Fintype ι] {s L R ε : ℝ} (hs0 : 0 < s) (hL : 0 < L)
    (hR : 0 < R) (hε : 0 < ε) : ∃ ρ > 0, ∀ {κ Θ Ω : Type*} [Fintype κ] [MeasurableSpace Θ]
      [MeasurableSpace Ω] (μ : Measure Θ) [IsProbabilityMeasure μ] (P : Measure Ω)
      (θ : κ → Ω → Θ) (a : κ → ℝ) (g : (ι → ℝ) → Θ → ℝ), (∀ τ, Measurable (θ τ)) →
      iIndepFun θ P → (∀ τ, P.map (θ τ) = μ) → IsLipschitzClass μ g L → ∑ τ, a τ ^ 2 ≤ s ^ 2 →
      (∀ y, ‖y‖ ≤ R → MemLp (g y) 2 μ ∧ ∫ ξ, g y ξ ^ 2 ∂μ ≤ ρ) →
      P {ω | ∃ y, ‖y‖ ≤ R ∧ ε < |centeredSum μ a g (θ · ω) y|} ≤ ENNReal.ofReal ε := by
  obtain ⟨δ, hδ, h⟩ := exists_modulus ι hs0 hL hR (half_pos hε)
  obtain ⟨T, hT, hTf, hTc⟩ := (isCompact_closedBall (0 : ι → ℝ) R).finite_cover_balls hδ
  set N : ℝ := hTf.toFinset.card + 1
  have hN : 0 < N := by positivity
  refine ⟨(ε / 2) ^ 3 / (s ^ 2 * N), by positivity,
    fun {κ Θ Ω} _ _ _ μ _ P θ a g hθ hi hlaw hg hs h2 => ?_⟩
  have := hi.isProbabilityMeasure
  have h3 : ∀ w ∈ T, P {ω | ε / 2 ≤ |centeredSum μ a g (θ · ω) w|} ≤
      ENNReal.ofReal (ε / 2 / N) := fun w hw => by
    have hwR : ‖w‖ ≤ R := by simpa using hT hw
    obtain ⟨h4, h5⟩ := integral_centeredSum_sq_le hθ hi hlaw hg hs w (h2 w hwR).1
    have h6 := mul_meas_ge_le_integral_of_nonneg (.of_forall fun ω => sq_nonneg _) h4 ((ε / 2) ^ 2)
    have h7 : {ω | ε / 2 ≤ |centeredSum μ a g (θ · ω) w|} =
        {ω | (ε / 2) ^ 2 ≤ centeredSum μ a g (θ · ω) w ^ 2} := by
      ext ω
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← sq_abs (centeredSum _ _ _ _ _),
        pow_le_pow_iff_left₀ (by positivity) (abs_nonneg _) two_ne_zero]
    rw [h7, ← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    have h8 : s ^ 2 * ∫ ξ, g w ξ ^ 2 ∂μ ≤ (ε / 2) ^ 3 / N := by
      calc s ^ 2 * ∫ ξ, g w ξ ^ 2 ∂μ ≤ s ^ 2 * ((ε / 2) ^ 3 / (s ^ 2 * N)) := by
            gcongr; exact (h2 w hwR).2
        _ = _ := by field_simp
    refine le_of_mul_le_mul_left (h6.trans (h5.trans h8) |>.trans_eq ?_)
      (by positivity : 0 < (ε / 2) ^ 2)
    ring
  have h4 : {ω | ∃ y, ‖y‖ ≤ R ∧ ε < |centeredSum μ a g (θ · ω) y|} ⊆
      {ω | ∃ y z, ‖y‖ ≤ R ∧ ‖z - y‖ ≤ δ ∧
        ε / 2 < |centeredSum μ a g (θ · ω) y - centeredSum μ a g (θ · ω) z|} ∪
      ⋃ w ∈ hTf.toFinset, {ω | ε / 2 ≤ |centeredSum μ a g (θ · ω) w|} := by
    rintro ω ⟨y, hy, hy1⟩
    obtain ⟨w, hw, hyw⟩ := Set.mem_iUnion₂.mp (hTc (mem_closedBall_zero_iff.mpr hy))
    by_cases h5 : ε / 2 ≤ |centeredSum μ a g (θ · ω) w|
    · exact .inr (Set.mem_iUnion₂.mpr ⟨w, hTf.mem_toFinset.mpr hw, h5⟩)
    · refine .inl ⟨y, w, hy, ?_, ?_⟩
      · rw [← dist_eq_norm, dist_comm]; exact (Metric.mem_ball.mp hyw).le
      · have h6 := abs_sub_abs_le_abs_sub (centeredSum μ a g (θ · ω) y)
          (centeredSum μ a g (θ · ω) w)
        rw [not_le] at h5
        linarith
  refine (measure_mono h4).trans ((measure_union_le _ _).trans ?_)
  have h5 : P (⋃ w ∈ hTf.toFinset, {ω | ε / 2 ≤ |centeredSum μ a g (θ · ω) w|}) ≤
      ENNReal.ofReal (ε / 2) := by
    refine (measure_biUnion_finset_le _ _).trans ((sum_le_sum fun w hw =>
      h3 w (hTf.mem_toFinset.mp hw)).trans ?_)
    rw [sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_div_left_comm]
    refine mul_le_of_le_one_right (by positivity) ((div_le_one hN).mpr ?_)
    simp only [N]; linarith
  refine (add_le_add (h μ P θ a g hθ hi hlaw hg hs) h5).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

end Uniform

end ExperimentLib.Probability.EmpiricalProcess
