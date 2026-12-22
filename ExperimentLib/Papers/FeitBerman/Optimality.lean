/-
Optimality results and finite checks that complete `SampleSize.lean` for Feit & Berman,
"Test & Roll: Profit-Maximizing A/B Tests" (arXiv:1811.00457v2).

* `profitEq`: the total expected profit when the two priors share a mean but not a spread
  (`profitSym` is the case `σ₁ = σ₂`).
* `profitEq_le_of_tangent`: a point that satisfies the first-order conditions (with the right
  inequality at a boundary) maximizes `profitEq` over all `n₁, n₂ ≥ 0`, `n₁ + n₂ ≤ N`.
* `incumbent_optimal`: Proposition C.1's sample sizes are the global maximizer when `N` is at
  least item 3's threshold.
* `incumbent_corner_optimal`: below the threshold the maximizer has `n₁ = 0` and a different
  `n₂` (`incCorner`), and `incumbent_item1_counterexample` shows that the printed formulas are
  then infeasible.
* `corA5_exists_max`: Corollary A.5 holds when `μ > 0`.
* `nFPC_spec`, `fpc_counterexample`, `fpc_size_counterexample`: footnote 2's sample size scales
  the variance of the difference in means by `(N − 2n)/(N − 1)`; in a finite population of four
  that is wrong.
-/
module

public import ExperimentLib.Papers.FeitBerman.SampleSize
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace ExperimentLib
namespace FeitBerman

open Real

noncomputable section

/-! ### First-order conditions are sufficient -/

/-- Total expected profit of a test & roll whose priors `N(μ, σ₁²)` and `N(μ, σ₂²)` share a mean:
`N μ + (N − n₁ − n₂) √(info σ₁ n₁ + info σ₂ n₂)/√(2π)`. -/
def profitEq (μ σ₁ σ₂ s N n₁ n₂ : ℝ) : ℝ :=
  N * μ + (N - n₁ - n₂) * √(info σ₁ s n₁ + info σ₂ s n₂) / √(2 * π)

theorem profitEq_self (μ σ s N n₁ n₂ : ℝ) :
    profitEq μ σ σ s N n₁ n₂ = profitSym μ σ s N n₁ n₂ := rfl

/-- `info` lies below its tangent line at any `k ≥ 0` (it is concave). -/
lemma info_le_tangent {σ s n k : ℝ} (hs : 0 < s) (hn : 0 ≤ n) (hk : 0 ≤ k) :
    info σ s n ≤ info σ s k + σ ^ 4 * s ^ 2 / (k * σ ^ 2 + s ^ 2) ^ 2 * (n - k) := by
  have hA : 0 < n * σ ^ 2 + s ^ 2 := by positivity
  have hK : 0 < k * σ ^ 2 + s ^ 2 := by positivity
  have key : info σ s k + σ ^ 4 * s ^ 2 / (k * σ ^ 2 + s ^ 2) ^ 2 * (n - k) - info σ s n =
      σ ^ 4 * σ ^ 2 * s ^ 2 * (n - k) ^ 2 /
        ((k * σ ^ 2 + s ^ 2) ^ 2 * (n * σ ^ 2 + s ^ 2)) := by
    unfold info
    field_simp
    ring
  have : 0 ≤ σ ^ 4 * σ ^ 2 * s ^ 2 * (n - k) ^ 2 /
      ((k * σ ^ 2 + s ^ 2) ^ 2 * (n * σ ^ 2 + s ^ 2)) := by positivity
  linarith

/-- **The first-order conditions are sufficient.** Let `(k₁, k₂)` be feasible, let `L` satisfy
`L (N − k₁ − k₂) = 2 (info k₁ + info k₂)`, and suppose the slope of each `info` at `k_j` is `L`, or
at most `L` in the direction of `n_j − k_j`. Then `(k₁, k₂)` earns at least as much as
`(n₁, n₂)`. -/
theorem profitEq_le_of_tangent (μ : ℝ) {σ₁ σ₂ s N k₁ k₂ n₁ n₂ L : ℝ} (hs : 0 < s) (hk₁ : 0 ≤ k₁)
    (hk₂ : 0 ≤ k₂) (hkN : k₁ + k₂ < N) (hn₁ : 0 ≤ n₁) (hn₂ : 0 ≤ n₂) (hnN : n₁ + n₂ ≤ N)
    (h₁ : σ₁ ^ 4 * s ^ 2 / (k₁ * σ₁ ^ 2 + s ^ 2) ^ 2 * (n₁ - k₁) ≤ L * (n₁ - k₁))
    (h₂ : σ₂ ^ 4 * s ^ 2 / (k₂ * σ₂ ^ 2 + s ^ 2) ^ 2 * (n₂ - k₂) ≤ L * (n₂ - k₂))
    (hL : L * (N - k₁ - k₂) = 2 * (info σ₁ s k₁ + info σ₂ s k₂)) :
    profitEq μ σ₁ σ₂ s N n₁ n₂ ≤ profitEq μ σ₁ σ₂ s N k₁ k₂ := by
  have t₁ := info_le_tangent (σ := σ₁) hs hn₁ hk₁
  have t₂ := info_le_tangent (σ := σ₂) hs hn₂ hk₂
  have hH0 : 0 ≤ info σ₁ s k₁ + info σ₂ s k₂ :=
    add_nonneg (info_nonneg _ _ hk₁) (info_nonneg _ _ hk₂)
  unfold profitEq
  set H := info σ₁ s n₁ + info σ₂ s n₂
  set K := info σ₁ s k₁ + info σ₂ s k₂
  set T := N - k₁ - k₂ with hT
  set t := N - n₁ - n₂ with ht
  have hT0 : 0 < T := by simp only [hT]; linarith
  have ht0 : 0 ≤ t := by simp only [ht]; linarith
  have hH : H ≤ K + L * (T - t) := by
    have : T - t = (n₁ - k₁) + (n₂ - k₂) := by simp only [hT, ht]; ring
    rw [this]; linarith
  have hHT : H * T ≤ K * (3 * T - 2 * t) := by
    have := mul_le_mul_of_nonneg_right hH hT0.le
    nlinarith
  have hcube : t ^ 2 * (3 * T - 2 * t) ≤ T ^ 3 := by
    have : 0 ≤ (T - t) ^ 2 * (T + 2 * t) := by positivity
    nlinarith
  have hsq : t ^ 2 * H ≤ T ^ 2 * K := by
    have e1 : t ^ 2 * (H * T) ≤ t ^ 2 * (K * (3 * T - 2 * t)) :=
      mul_le_mul_of_nonneg_left hHT (sq_nonneg t)
    have e2 : K * (t ^ 2 * (3 * T - 2 * t)) ≤ K * T ^ 3 := mul_le_mul_of_nonneg_left hcube hH0
    refine le_of_mul_le_mul_right (a := T) ?_ hT0
    calc t ^ 2 * H * T = t ^ 2 * (H * T) := by ring
      _ ≤ K * (t ^ 2 * (3 * T - 2 * t)) := by linarith
      _ ≤ T ^ 2 * K * T := by linarith
  have hroot : t * √H ≤ T * √K := by
    have e1 : t * √H = √(t ^ 2 * H) := by rw [Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht0]
    have e2 : T * √K = √(T ^ 2 * K) := by rw [Real.sqrt_mul (sq_nonneg T), Real.sqrt_sq hT0.le]
    rw [e1, e2]
    exact Real.sqrt_le_sqrt hsq
  have := div_le_div_of_nonneg_right hroot (Real.sqrt_nonneg (2 * π))
  linarith

/-! ### Proposition C.1, item 1 -/

/-- `n₁* ≥ 0` once `N` reaches item 3's threshold. -/
lemma incumbent_N₁_nonneg {N s c σ₁ : ℝ} (hc : 1 < c) (hσ : 0 < σ₁) (hs : 0 < s)
    (hthr : (2 * c ^ 4 - c ^ 2 - 1) * s ^ 2 / (c ^ 2 * σ₁ ^ 2) ≤ N) :
    0 ≤ incN₁ N s c σ₁ := by
  have hc0 : 0 < c := by linarith
  rw [div_le_iff₀ (by positivity)] at hthr
  unfold incN₁
  have hroot : c * s * (1 + 2 * c ^ 2) ≤ √(incRad N s c σ₁) := by
    apply Real.le_sqrt_of_sq_le
    unfold incRad
    have h2 : 0 ≤ 2 * (c ^ 2 + 1) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hthr h2]
  have : 0 ≤ √(incRad N s c σ₁) - c * s * (1 + 2 * c ^ 2) := by linarith
  positivity

/-- Item 3's threshold is positive. -/
lemma incumbent_threshold_pos {s c σ₁ : ℝ} (hc : 1 < c) (hσ : 0 < σ₁) (hs : 0 < s) :
    0 < (2 * c ^ 4 - c ^ 2 - 1) * s ^ 2 / (c ^ 2 * σ₁ ^ 2) := by
  have hc0 : 0 < c := by linarith
  have : 0 < 2 * c ^ 4 - c ^ 2 - 1 := by
    have : 0 < c ^ 2 - 1 := by nlinarith
    nlinarith [mul_pos this (by positivity : 0 < 2 * c ^ 2 + 1)]
  positivity

/-- **Proposition C.1, item 1, repaired:** when `N` is at least item 3's threshold, the printed
`(n₁*, n₂*)` maximize the total expected profit over all `n₁, n₂ ≥ 0` with `n₁ + n₂ ≤ N`, and are
themselves feasible. -/
theorem incumbent_optimal (μ : ℝ) {N s c σ₁ : ℝ} (hc : 1 < c) (hσ : 0 < σ₁) (hs : 0 < s)
    (hthr : (2 * c ^ 4 - c ^ 2 - 1) * s ^ 2 / (c ^ 2 * σ₁ ^ 2) ≤ N) :
    (0 ≤ incN₁ N s c σ₁ ∧ 0 ≤ incN₂ N s c σ₁ ∧ incN₁ N s c σ₁ + incN₂ N s c σ₁ < N) ∧
    ∀ n₁ n₂ : ℝ, 0 ≤ n₁ → 0 ≤ n₂ → n₁ + n₂ ≤ N →
      profitEq μ σ₁ (c * σ₁) s N n₁ n₂ ≤
        profitEq μ σ₁ (c * σ₁) s N (incN₁ N s c σ₁) (incN₂ N s c σ₁) := by
  have hc0 : 0 < c := by linarith
  have hN : 0 < N := (incumbent_threshold_pos hc hσ hs).trans_le hthr
  have hk₁ := incumbent_N₁_nonneg hc hσ hs hthr
  have hk₂ := incumbent_N₂_pos hc hσ hs hN
  have hcore := incumbent_core (N := N) (s := s) hc0 hσ hN.le
  have hden := incumbent_den (N := N) (s := s) hc0 hσ
  set k₁ := incN₁ N s c σ₁
  set k₂ := incN₂ N s c σ₁
  have hA : 0 < k₁ * σ₁ ^ 2 + s ^ 2 := by positivity
  have hs2 : 0 < s ^ 2 := by positivity
  have hkN : k₁ + k₂ < N := by
    have : 0 < s ^ 2 * (N - k₁ - k₂) := by rw [hcore]; positivity
    have := pos_of_mul_pos_right this hs2.le
    linarith
  have hB : k₂ * (c * σ₁) ^ 2 + s ^ 2 = c ^ 2 * (k₁ * σ₁ ^ 2 + s ^ 2) := by
    rw [hden]; ring
  have hslope : (c * σ₁) ^ 4 * s ^ 2 / (k₂ * (c * σ₁) ^ 2 + s ^ 2) ^ 2 =
      σ₁ ^ 4 * s ^ 2 / (k₁ * σ₁ ^ 2 + s ^ 2) ^ 2 := by
    rw [hB]; field_simp
  refine ⟨⟨hk₁, hk₂.le, hkN⟩, fun n₁ n₂ hn₁ hn₂ hnN ↦ ?_⟩
  refine profitEq_le_of_tangent μ (L := σ₁ ^ 4 * s ^ 2 / (k₁ * σ₁ ^ 2 + s ^ 2) ^ 2) hs hk₁ hk₂.le
    hkN hn₁ hn₂ hnN le_rfl (by rw [hslope]) ?_
  unfold info
  rw [hB]
  have e1 : σ₁ ^ 4 * s ^ 2 / (k₁ * σ₁ ^ 2 + s ^ 2) ^ 2 * (N - k₁ - k₂) =
      σ₁ ^ 4 * (s ^ 2 * (N - k₁ - k₂)) / (k₁ * σ₁ ^ 2 + s ^ 2) ^ 2 := by ring
  rw [e1, hcore]
  field_simp
  ring

/-- The optimal challenger sample when the incumbent is not tested:
`n₂ = s(√(8c²σ₁²N + 9s²) − 3s)/(4c²σ₁²)`, the root of `2c²σ₁²n² + 3s²n = N s²`. -/
def incCorner (N s c σ₁ : ℝ) : ℝ :=
  s * (√(8 * c ^ 2 * σ₁ ^ 2 * N + 9 * s ^ 2) - 3 * s) / (4 * c ^ 2 * σ₁ ^ 2)

/-- `incCorner` solves its first-order condition. -/
lemma incCorner_foc {N s c σ₁ : ℝ} (hc : 0 < c) (hσ : 0 < σ₁) (hN : 0 ≤ N) :
    2 * c ^ 2 * σ₁ ^ 2 * incCorner N s c σ₁ ^ 2 + 3 * s ^ 2 * incCorner N s c σ₁ = N * s ^ 2 := by
  have hR : √(8 * c ^ 2 * σ₁ ^ 2 * N + 9 * s ^ 2) ^ 2 = 8 * c ^ 2 * σ₁ ^ 2 * N + 9 * s ^ 2 :=
    sq_sqrt (by positivity)
  unfold incCorner
  set R := √(8 * c ^ 2 * σ₁ ^ 2 * N + 9 * s ^ 2)
  field_simp
  linear_combination 2 * s ^ 2 * hR

/-- **Proposition C.1 below item 3's threshold:** the maximizer tests only the challenger, at
`incCorner`, not at the printed `n₂*`. -/
theorem incumbent_corner_optimal (μ : ℝ) {N s c σ₁ : ℝ} (hc : 1 < c) (hσ : 0 < σ₁) (hs : 0 < s)
    (hN : 0 < N) (hthr : N ≤ (2 * c ^ 4 - c ^ 2 - 1) * s ^ 2 / (c ^ 2 * σ₁ ^ 2)) :
    (0 < incCorner N s c σ₁ ∧ incCorner N s c σ₁ < N) ∧
    ∀ n₁ n₂ : ℝ, 0 ≤ n₁ → 0 ≤ n₂ → n₁ + n₂ ≤ N →
      profitEq μ σ₁ (c * σ₁) s N n₁ n₂ ≤
        profitEq μ σ₁ (c * σ₁) s N 0 (incCorner N s c σ₁) := by
  have hc0 : 0 < c := by linarith
  have hfoc := incCorner_foc (s := s) hc0 hσ hN.le
  have hs2 : 0 < s ^ 2 := by positivity
  have hk : 0 < incCorner N s c σ₁ := by
    unfold incCorner
    have : 3 * s < √(8 * c ^ 2 * σ₁ ^ 2 * N + 9 * s ^ 2) := by
      apply Real.lt_sqrt_of_sq_lt
      have : 0 < 8 * c ^ 2 * σ₁ ^ 2 * N := by positivity
      nlinarith
    have : 0 < √(8 * c ^ 2 * σ₁ ^ 2 * N + 9 * s ^ 2) - 3 * s := by linarith
    positivity
  set k := incCorner N s c σ₁
  have hkN : k < N := by
    have : 0 < 2 * c ^ 2 * σ₁ ^ 2 * k ^ 2 + 2 * s ^ 2 * k := by positivity
    have : k * s ^ 2 < N * s ^ 2 := by nlinarith
    exact lt_of_mul_lt_mul_right this hs2.le
  -- the threshold says `c²σ₁²k ≤ (c² − 1)s²`
  have hkm : c ^ 2 * σ₁ ^ 2 * k ≤ (c ^ 2 - 1) * s ^ 2 := by
    rw [le_div_iff₀ (by positivity)] at hthr
    by_contra h
    push Not at h
    have hc2 : 0 < c ^ 2 - 1 := by nlinarith
    have hm : 0 < (c ^ 2 - 1) * s ^ 2 := by positivity
    set q := c ^ 2 * σ₁ ^ 2 * k
    have e : 2 * q ^ 2 + 3 * s ^ 2 * q = N * (c ^ 2 * σ₁ ^ 2) * s ^ 2 := by
      simp only [q]; linear_combination (c ^ 2 * σ₁ ^ 2) * hfoc
    have h1 := mul_le_mul_of_nonneg_right hthr hs2.le
    have h2 : ((c ^ 2 - 1) * s ^ 2) ^ 2 < q ^ 2 := by gcongr
    have h3 : s ^ 2 * ((c ^ 2 - 1) * s ^ 2) < s ^ 2 * q := by gcongr
    nlinarith
  have hB : 0 < k * (c * σ₁) ^ 2 + s ^ 2 := by positivity
  refine ⟨⟨hk, hkN⟩, fun n₁ n₂ hn₁ hn₂ hnN ↦ ?_⟩
  refine profitEq_le_of_tangent μ
    (L := (c * σ₁) ^ 4 * s ^ 2 / (k * (c * σ₁) ^ 2 + s ^ 2) ^ 2) hs le_rfl hk.le
    (by linarith) hn₁ hn₂ hnN ?_ le_rfl ?_
  · rw [sub_zero]
    apply mul_le_mul_of_nonneg_right _ hn₁
    have hle : k * (c * σ₁) ^ 2 + s ^ 2 ≤ c ^ 2 * s ^ 2 := by nlinarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (k * (c * σ₁) ^ 2 + s ^ 2) ^ 2 ≤ (c ^ 2 * s ^ 2) ^ 2 := by gcongr
    have h2 : 0 ≤ σ₁ ^ 4 * s ^ 2 := by positivity
    calc σ₁ ^ 4 * s ^ 2 * (k * (c * σ₁) ^ 2 + s ^ 2) ^ 2
        ≤ σ₁ ^ 4 * s ^ 2 * (c ^ 2 * s ^ 2) ^ 2 := mul_le_mul_of_nonneg_left h1 h2
      _ = (c * σ₁) ^ 4 * s ^ 2 * (0 * σ₁ ^ 2 + s ^ 2) ^ 2 := by ring
  · unfold info
    rw [mul_zero, zero_div, zero_add, sub_zero]
    rw [div_mul_eq_mul_div, mul_div_assoc', div_eq_div_iff (by positivity) hB.ne']
    linear_combination (-(c * σ₁) ^ 4 * (k * (c * σ₁) ^ 2 + s ^ 2)) * hfoc

/-- **Proposition C.1, item 1 is false for small `N`:** with `c = 2`, `s = σ₁ = 1` the printed
`n₁*` is negative at `N = 4`, and at `N = 1/10` the printed `n₂*` exceeds the population. -/
theorem incumbent_item1_counterexample :
    incN₁ 4 1 2 1 < 0 ∧ 1 / 10 < incN₂ (1 / 10) 1 2 1 := by
  constructor
  · have h : √(incRad 4 1 2 1) < 18 := by
      rw [Real.sqrt_lt' (by norm_num)]; unfold incRad; norm_num
    unfold incN₁
    apply div_neg_of_neg_of_pos <;> nlinarith
  · have h : (6 : ℝ) < √(incRad (1 / 10) 1 2 1) := by
      apply Real.lt_sqrt_of_sq_lt; unfold incRad; norm_num
    unfold incN₂
    rw [lt_div_iff₀ (by norm_num)]
    nlinarith

/-! ### Corollary A.5 for `μ > 0` -/

/-- The regret at `n*` is at most that of no test, `N σ/√π`. -/
lemma regret_nStar_le_noTest (μ : ℝ) {σ s N : ℝ} (hσ : 0 < σ) (hs : 0 < s) (hN : 0 < N) :
    regret μ σ s N (nStar σ s N) ≤ N * (σ / √π) := by
  have h := profitSym_le_nStar μ hσ hs hN le_rfl le_rfl (by simpa using hN.le)
  have h0 : profitSym μ σ s N 0 0 = N * μ := by simp [profitSym, info]
  unfold regret
  rw [h0] at h
  linarith

lemma continuousOn_nStar (s N : ℝ) : ContinuousOn (fun σ ↦ nStar σ s N) (Set.Ioi 0) := by
  have h : ContinuousOn (fun σ : ℝ ↦ s / σ) (Set.Ioi 0) :=
    continuousOn_const.div continuousOn_id fun x hx ↦ ne_of_gt hx
  unfold nStar
  exact ((continuousOn_const.mul (h.pow 2)).add ((continuousOn_const.mul (h.pow 2)).pow 2)).sqrt.sub
    (continuousOn_const.mul (h.pow 2))

lemma continuousOn_relRegret {μ s N : ℝ} (hμ : 0 < μ) (hs : 0 < s) (hN : 0 < N) :
    ContinuousOn (fun σ ↦ relRegret μ σ s N) (Set.Ioi 0) := by
  have hn := continuousOn_nStar s N
  have hid : ContinuousOn (fun σ : ℝ ↦ σ) (Set.Ioi 0) := continuousOn_id
  have hinfo : ContinuousOn (fun σ ↦ info σ s (nStar σ s N)) (Set.Ioi 0) := by
    unfold info
    refine ((hid.pow 4).mul hn).div ((hn.mul (hid.pow 2)).add continuousOn_const) fun σ hσ ↦ ?_
    have hσ' : 0 < σ := hσ
    have := nStar_pos hσ'.ne' hs.ne' hN
    positivity
  have hprof : ContinuousOn
      (fun σ ↦ profitSym μ σ s N (nStar σ s N) (nStar σ s N)) (Set.Ioi 0) := by
    unfold profitSym
    exact continuousOn_const.add ((((continuousOn_const.sub hn).sub hn).mul
      (hinfo.add hinfo).sqrt).div_const _)
  have hPI : ContinuousOn (fun σ : ℝ ↦ N * (μ + σ / √π)) (Set.Ioi 0) :=
    continuousOn_const.mul (continuousOn_const.add (hid.div_const _))
  unfold relRegret regret
  refine (hPI.sub hprof).div hPI fun σ hσ ↦ ?_
  have hσ' : 0 < σ := hσ
  positivity

/-- **Corollary A.5, repaired:** when `μ > 0`, some `σ₀ > 0` maximizes the relative regret of the
profit-maximizing test & roll. -/
theorem corA5_exists_max {μ s N : ℝ} (hμ : 0 < μ) (hs : 0 < s) (hN : 0 < N) :
    ∃ σ₀ > 0, ∀ σ > 0, relRegret μ σ s N ≤ relRegret μ σ₀ s N := by
  have hπ : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have hu : 0 < √N := Real.sqrt_pos.2 hN
  have hu2 : √N ^ 2 = N := sq_sqrt hN.le
  set f := fun σ ↦ relRegret μ σ s N with hf
  -- the relative regret vanishes at both ends
  have hsmall : ∀ σ > 0, f σ * μ ≤ σ / √π := by
    intro σ hσ
    have hD : 0 < N * (μ + σ / √π) := by positivity
    have hr := regret_nStar_le_noTest μ hσ hs hN
    have h1 : f σ ≤ N * (σ / √π) / (N * (μ + σ / √π)) := by
      simp only [hf, relRegret]; gcongr
    have h2 : N * (σ / √π) / (N * (μ + σ / √π)) * μ ≤ σ / √π := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hD]
      have : 0 ≤ N * (σ / √π) * (σ / √π) := by positivity
      nlinarith
    exact (mul_le_mul_of_nonneg_right h1 hμ.le).trans h2
  have hlarge : ∀ σ > 0, f σ * (√N * σ) ≤ 3 * s := by
    intro σ hσ
    have hD : 0 < N * (μ + σ / √π) := by positivity
    have hr := regret_nStar_le μ hσ hs hN
    have h1 : f σ ≤ 3 * s * √N / √π / (N * (μ + σ / √π)) := by
      simp only [hf, relRegret]; gcongr
    have h2 : 3 * s * √N / √π / (N * (μ + σ / √π)) * (√N * σ) ≤ 3 * s := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hD]
      have e : 3 * s * √N / √π * (√N * σ) = 3 * s * (√N ^ 2 * (σ / √π)) := by ring
      rw [e, hu2]
      have : 0 ≤ 3 * s * (N * μ) := by positivity
      nlinarith
    exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans h2
  have hc : 0 < f 1 := by
    have hk := nStar_pos (σ := 1) one_ne_zero hs.ne' hN
    have h := regret_gt μ one_pos hs hN hk le_rfl
    have h0 : 0 < N * 1 / √π * (s ^ 2 / (2 * (nStar 1 s N * 1 ^ 2 + s ^ 2))) := by positivity
    have hr : 0 < regret μ 1 s N (nStar 1 s N) := h0.trans h
    simp only [hf, relRegret]
    positivity
  set a := min 1 (f 1 * μ * √π)
  set b := max 1 (3 * s / (√N * f 1))
  have ha : 0 < a := lt_min one_pos (by positivity)
  have ha1 : a ≤ 1 := min_le_left _ _
  have hb1 : 1 ≤ b := le_max_left _ _
  have hsub : Set.Icc a b ⊆ Set.Ioi 0 := fun x hx ↦ ha.trans_le hx.1
  obtain ⟨σ₀, hσ₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (s := Set.Icc a b) ⟨1, ha1, hb1⟩
    ((continuousOn_relRegret hμ hs hN).mono hsub)
  have h1 : f 1 ≤ f σ₀ := hmax ⟨ha1, hb1⟩
  refine ⟨σ₀, hsub hσ₀, fun σ hσ ↦ ?_⟩
  have hσ' : 0 < σ := hσ
  change f σ ≤ f σ₀
  rcases lt_or_ge σ a with h | h
  · refine le_trans ?_ h1
    have h2 : σ ≤ f 1 * μ * √π := h.le.trans (min_le_right _ _)
    have h3 := hsmall σ hσ
    have h4 : σ / √π ≤ f 1 * μ := by rw [div_le_iff₀ hπ]; exact h2
    exact le_of_mul_le_mul_right (h3.trans h4) hμ
  · rcases le_or_gt σ b with h' | h'
    · exact hmax ⟨h, h'⟩
    · refine le_trans ?_ h1
      have h2 : 3 * s / (√N * f 1) ≤ σ := (le_max_right _ _).trans h'.le
      rw [div_le_iff₀ (by positivity)] at h2
      have h3 := hlarge σ hσ
      have h4 : f σ * (√N * σ) ≤ f 1 * (√N * σ) := by linarith
      exact le_of_mul_le_mul_right h4 (by positivity)

/-! ### Footnote 2: the finite-population correction -/

/-- What footnote 2's `n_FPC` solves: the usual power equation `z² · Var = d²` with the variance of
the difference in means taken as `(2s²/n) · (N − 2n)/(N − 1)`. -/
theorem nFPC_spec {z s d N : ℝ} (hz : 0 < z) (hs : 0 < s) (hd : 0 < d) (hN : 1 < N) :
    z ^ 2 * (2 * s ^ 2 / nFPC z s d N * ((N - 2 * nFPC z s d N) / (N - 1))) = d ^ 2 := by
  have hN1 : 0 < N - 1 := by linarith
  have hN0 : 0 < N := by linarith
  have hD : 0 < (N - 1) * d ^ 2 + 4 * s ^ 2 * z ^ 2 := by positivity
  unfold nFPC
  have e : N - 2 * (2 * N * z ^ 2 * s ^ 2 / ((N - 1) * d ^ 2 + 4 * s ^ 2 * z ^ 2)) =
      N * (N - 1) * d ^ 2 / ((N - 1) * d ^ 2 + 4 * s ^ 2 * z ^ 2) := by
    field_simp; ring
  rw [e]
  field_simp

/-- Variance (divisor `N`) of a finite population of four. -/
def popVar (y : Fin 4 → ℚ) : ℚ := (∑ i, (y i - (∑ j, y j) / 4) ^ 2) / 4

/-- Randomization variance of `y i − y j` when one unit `i` is drawn for arm 1 and another unit `j`
for arm 2, all 12 ordered pairs equally likely, and the treatment has no effect. -/
def diffVar (y : Fin 4 → ℚ) : ℚ :=
  (∑ i, ∑ j, if i = j then 0 else (y i - y j) ^ 2) / 12 -
    ((∑ i, ∑ j, if i = j then 0 else (y i - y j)) / 12) ^ 2

/-- **Footnote 2's correction is wrong for a difference in means.** For the population
`{0, 0, 1, 1}` with one unit per arm and no treatment effect, the variance of the difference is
`2/3`. The corrected formula `(2s²/n)(N − 2n)/(N − 1)` gives `1/3` when `s²` has divisor `N`, and
`4/9` when it has divisor `N − 1`. -/
theorem fpc_counterexample :
    popVar ![0, 0, 1, 1] = 1 / 4 ∧ diffVar ![0, 0, 1, 1] = 2 / 3 ∧
      2 * popVar ![0, 0, 1, 1] / 1 * ((4 - 2 * 1) / (4 - 1)) = 1 / 3 ∧
      2 * (4 / 3 * popVar ![0, 0, 1, 1]) / 1 * ((4 - 2 * 1) / (4 - 1)) = 4 / 9 := by
  have h1 : popVar ![0, 0, 1, 1] = 1 / 4 := by decide +kernel
  have h2 : diffVar ![0, 0, 1, 1] = 2 / 3 := by decide +kernel
  rw [h1]
  exact ⟨rfl, h2, by norm_num, by norm_num⟩

/-- **The size `n_FPC` misses its target.** In the same population, whichever divisor `s²` has (`N`
gives `1/4`, `N − 1` gives `1/3`), some `z > 0` makes `n_FPC = 1` for the effect `d = 1`, but
`z² Var(difference) ≠ d²`, so the test does not have the power it was sized for. -/
theorem fpc_size_counterexample (s : ℝ) (hs : s ^ 2 = 1 / 4 ∨ s ^ 2 = 1 / 3) :
    ∃ z > 0, nFPC z s 1 4 = 1 ∧ z ^ 2 * (diffVar ![0, 0, 1, 1] : ℝ) ≠ 1 ^ 2 := by
  rw [fpc_counterexample.2.1]
  rcases hs with h | h
  · have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
    refine ⟨√3, by positivity, ?_, ?_⟩
    · unfold nFPC; rw [h, h3]; norm_num
    · rw [h3]; norm_num
  · refine ⟨3 / 2, by norm_num, ?_, by norm_num⟩
    unfold nFPC; rw [h]; norm_num

end

end FeitBerman
end ExperimentLib
