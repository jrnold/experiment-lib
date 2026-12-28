module

public import ExperimentLib.Papers.PougetAbadieEtAl.SingleDesign
public import PaperLib.Probability.Moments.SubGaussianMoments

/-!
# Re-randomized Bernoulli against complete randomization (Lemma 4 and Theorem 5)

Pouget-Abadie et al. (2019), Theorem 5: the variance of the difference in means under Bernoulli
assignment, redrawn when all units land in one arm, differs from its variance under complete
randomization by at most `5 (S_t/n_t² + S_c/n_c²)`. Lemma 4 is the bound on the inverse moment of
the number of treated units that it needs.

The number treated `η` is `Binomial(n, p)` conditioned on `1 ≤ η ≤ n - 1`. The printed proof of
Lemma 4 bounds its second term, `|E{1/(1+X)}/(1-α) - 1/(np)|`, by `pⁿ/((1-α)n)`, which is false.
Here both terms are kept together: with `D = (1-α)(E(1/η) - 1/(np))` and `u = (np)⁻²`, the
binomial absorption identities give `-2u ≤ D ≤ (3 + 1/n)u`, hence the constant `14/3`.

## Main definitions

* `truncBinE`: expectation under a binomial conditioned on `1 ≤ η ≤ n - 1`.
* `brE`, `brVar`: expectation and variance under the re-randomized Bernoulli design.
* `diffMeans`: the difference in means with the realized arm sizes.

## Main results

* `abs_truncBinE_inv_sub_le_sharp`, `abs_truncBinE_inv_sub_le`: Lemma 4, with constants `14/3`
  and `5`.
* `brE_eq_truncBinE`: conditioning on the number treated.
* `brE_diffMeans`, `brVar_diffMeans`: the mean and the exact variance under the design.
* `abs_brVar_sub_crVar_le`: Theorem 5.

## References

* [pougetabadie2019]
-/

@[expose] public section

open scoped BigOperators
open Finset ExperimentLib.Statistics.DesignBased

namespace ExperimentLib.PougetAbadieEtAl

/-! ### The truncated binomial -/

/-- The [binomial probability of `k` successes](goal), `C(n, k) p^k (1-p)^(n-k)`. -/
noncomputable def binWeight (n : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)

/-- The [expectation of `f η`](goal) for `η` a `Binomial(n, p)` variable conditioned on
`1 ≤ η ≤ n - 1`. -/
noncomputable def truncBinE (n : ℕ) (p : ℝ) (f : ℕ → ℝ) : ℝ :=
  (∑ k ∈ Icc 1 (n - 1), binWeight n p k * f k) / ∑ k ∈ Icc 1 (n - 1), binWeight n p k

theorem binWeight_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    0 ≤ binWeight n p k := by
  have : 0 ≤ 1 - p := by linarith
  unfold binWeight; positivity

theorem binWeight_self (n : ℕ) (p : ℝ) : binWeight n p n = p ^ n := by simp [binWeight]

theorem sum_Icc_eq_add_last {n : ℕ} (hn : 1 ≤ n) (g : ℕ → ℝ) :
    ∑ k ∈ Icc 1 n, g k = ∑ k ∈ Icc 1 (n - 1), g k + g n := by
  have h : Icc 1 n = insert n (Icc 1 (n - 1)) := by ext k; simp only [mem_insert, mem_Icc]; omega
  rw [h, sum_insert (by simp only [mem_Icc]; omega), add_comm]

/-- [The probability of `1 ≤ X ≤ n - 1`](goal) for a binomial `X` is `1 - α`, with
`α = pⁿ + (1-p)ⁿ`. -/
theorem sum_binWeight {n : ℕ} (hn : 1 ≤ n) (p : ℝ) :
    ∑ k ∈ Icc 1 (n - 1), binWeight n p k = 1 - (p ^ n + (1 - p) ^ n) := by
  have h1 : ∑ k ∈ range (n + 1), binWeight n p k = 1 := by
    have := add_pow p (1 - p) n
    rw [add_sub_cancel, one_pow] at this
    rw [this]
    exact sum_congr rfl fun k _ => by unfold binWeight; ring
  have h2 : range (n + 1) = insert 0 (Icc 1 n) := by
    ext k; simp only [mem_insert, mem_Icc, mem_range]; omega
  rw [h2, sum_insert (by simp), sum_Icc_eq_add_last hn, binWeight_self] at h1
  have h0 : binWeight n p 0 = (1 - p) ^ n := by simp [binWeight]
  rw [h0] at h1
  linarith

/-- Real arithmetic for Lemma 4: `A` is the binomial part, `T` the remainder, `a = pⁿ` and
`b = (1-p)ⁿ`. -/
theorem lemma4_arith {x p a b A T : ℝ} (hx : 2 ≤ x) (hp0 : 0 < p) (hp1 : p ≤ 1) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b ≤ 1 / x ^ 2)
    (hA : A = (1 - (1 - p) * b - (x + 1) * p * b) / (p * (x + 1)) - a / (x + 1))
    (hT0 : 0 ≤ T) (hT : T ≤ 3 / (p ^ 2 * (x + 1) * (x + 2))) :
    |(A + T) / (1 - (a + b)) - 1 / (x * p)| ≤ 14 / 3 * (1 / (x * p) ^ 2) := by
  have hx0 : 0 < x := by linarith
  set u : ℝ := 1 / (x * p) ^ 2 with hu
  have hu0 : 0 < u := by positivity
  have hvu : 1 / x ^ 2 ≤ u := by
    rw [hu]
    refine one_div_le_one_div_of_le (by positivity) ?_
    rw [mul_pow]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hp0.le hp1)
  have hD : A + T - (1 - (a + b)) * (1 / (x * p)) =
      T - 1 / (x * (x + 1) * p) - (1 - p) * b / ((x + 1) * p) - b - a / (x + 1) +
        (a + b) / (x * p) := by
    rw [hA]; field_simp; ring
  have h1 : 1 / (x * (x + 1) * p) ≤ u := by
    rw [hu]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have : p * p ≤ 1 * p := mul_le_mul_of_nonneg_right hp1 hp0.le
    nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ x * x),
      mul_pos hx0 hp0]
  have h2 : (1 - p) * b / ((x + 1) * p) ≤ (a + b) / (x * p) := by
    refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
    · nlinarith [mul_nonneg hp0.le hb]
    · nlinarith
  have h2' : 0 ≤ (1 - p) * b / ((x + 1) * p) :=
    div_nonneg (mul_nonneg (by linarith) hb) (by positivity)
  have h3 : a / (x + 1) ≤ a := div_le_self ha (by linarith)
  have h3' : 0 ≤ a / (x + 1) := by positivity
  have h4 : 3 / (p ^ 2 * (x + 1) * (x + 2)) ≤ 3 * u := by
    rw [hu, mul_one_div]
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    have : 0 < p ^ 2 := by positivity
    nlinarith [mul_pos this hx0]
  have h5 : (a + b) / (x * p) ≤ 1 / x * u := by
    have e : 1 / x * u = (1 / x ^ 2) / (x * p) * (1 / p) := by rw [hu]; field_simp
    rw [e]
    have hle : (a + b) / (x * p) ≤ (1 / x ^ 2) / (x * p) :=
      div_le_div_of_nonneg_right hab (by positivity)
    have hp' : 1 ≤ 1 / p := by rw [le_div_iff₀ hp0]; linarith
    exact hle.trans (le_mul_of_one_le_right (by positivity) hp')
  have h6 : 0 ≤ 1 / (x * (x + 1) * p) := by positivity
  set t : ℝ := 1 / x with ht
  have ht0 : 0 < t := by positivity
  have ht2 : t ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hx
  have hv : 1 / x ^ 2 = t ^ 2 := by rw [ht]; field_simp
  have hZ : 1 - t ^ 2 ≤ 1 - (a + b) := by rw [← hv]; linarith
  have hZ0 : 0 < 1 - (a + b) := by nlinarith
  have hc : (3 + t) * u ≤ 14 / 3 * u * (1 - (a + b)) := by
    have : 3 + t ≤ 14 / 3 * (1 - t ^ 2) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hZ hu0.le, mul_le_mul_of_nonneg_right this hu0.le]
  have e : (A + T) / (1 - (a + b)) - 1 / (x * p) =
      (A + T - (1 - (a + b)) * (1 / (x * p))) / (1 - (a + b)) := by
    field_simp
  rw [e, abs_div, abs_of_pos hZ0, div_le_iff₀ hZ0]
  refine le_trans ?_ hc
  rw [hD, abs_le]
  constructor
  · nlinarith [mul_pos ht0 hu0]
  · nlinarith

/-- The condition `pⁿ + (1-p)ⁿ ≤ n⁻²` with `n ≥ 2` [excludes `p = 0`](goal). -/
theorem pos_of_trunc_cond {n : ℕ} {p : ℝ} (hn : 2 ≤ n) (hp0 : 0 ≤ p)
    (hα : p ^ n + (1 - p) ^ n ≤ 1 / (n : ℝ) ^ 2) : 0 < p := by
  rcases hp0.eq_or_lt with rfl | h
  · have hx : (2 : ℝ) ≤ n := by exact_mod_cast hn
    rw [zero_pow (by omega), sub_zero, one_pow, zero_add, le_div_iff₀ (by positivity)] at hα
    nlinarith
  · exact h

/-- **Lemma 4, with constant `14/3`.** For [`n ≥ 2`](hyp:hn), [`0 ≤ p ≤ 1`](hyp:hp0) and
[`pⁿ + (1-p)ⁿ ≤ n⁻²`](hyp:hα), the truncated binomial `η` satisfies
[`|E(1/η) - 1/(np)| ≤ (14/3) (np)⁻²`](goal). -/
theorem abs_truncBinE_inv_sub_le_sharp {n : ℕ} {p : ℝ} (hn : 2 ≤ n) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hα : p ^ n + (1 - p) ^ n ≤ 1 / (n : ℝ) ^ 2) :
    |truncBinE n p (fun k => (k : ℝ)⁻¹) - 1 / (n * p)| ≤ 14 / 3 * (1 / (n * p) ^ 2) := by
  have hp : 0 < p := pos_of_trunc_cond hn hp0 hα
  have hq : 0 ≤ 1 - p := by linarith
  have hx : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : 1 ≤ n := by omega
  have hw := binWeight_nonneg (n := n) hp0 hp1
  -- `1/k = 1/(k+1) + 1/(k(k+1))`
  have hsplit : ∑ k ∈ Icc 1 (n - 1), binWeight n p k * (k : ℝ)⁻¹ =
      ∑ k ∈ Icc 1 (n - 1), binWeight n p k / ((k : ℝ) + 1) +
        ∑ k ∈ Icc 1 (n - 1), binWeight n p k / ((k : ℝ) * ((k : ℝ) + 1)) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k hk => ?_
    have : (0 : ℝ) < k := by exact_mod_cast (mem_Icc.mp hk).1
    field_simp
  have hA := ProbabilityTheory.binomial_sum_div_add_one n hp.ne'
  have hS := ProbabilityTheory.binomial_sum_div_add_one_add_two n hp.ne'
  change ∑ k ∈ Icc 1 n, binWeight n p k / _ = _ at hA hS
  rw [sum_Icc_eq_add_last hn1, binWeight_self] at hA hS
  unfold truncBinE
  rw [sum_binWeight hn1, hsplit]
  refine lemma4_arith hx hp hp1 (by positivity) (by positivity) hα ?_ ?_ ?_
  · rw [eq_sub_iff_add_eq, hA, pow_succ, mul_comm ((1 - p) ^ n)]
  · exact sum_nonneg fun k _ => div_nonneg (hw k) (by positivity)
  · -- `1/(k(k+1)) ≤ 3/((k+1)(k+2))`, then the shifted sum
    have hle : ∑ k ∈ Icc 1 (n - 1), binWeight n p k / ((k : ℝ) * ((k : ℝ) + 1)) ≤
        3 * ∑ k ∈ Icc 1 (n - 1), binWeight n p k / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
      rw [mul_sum]
      refine sum_le_sum fun k hk => ?_
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (mem_Icc.mp hk).1
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg (hw k) (by nlinarith : (0 : ℝ) ≤ 2 * ((k : ℝ) + 1) * (k - 1))]
    refine hle.trans ?_
    rw [← mul_one_div]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hlast : 0 ≤ p ^ n / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by positivity
    refine (le_add_of_nonneg_right hlast).trans (hS.le.trans ?_)
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have e1 : 0 ≤ (1 - p) ^ (n + 2) := by positivity
    have e2 : 0 ≤ ((n : ℝ) + 2) * p * (1 - p) ^ (n + 1) := by positivity
    have e3 : 0 ≤ ((n + 2).choose 2 : ℝ) * p ^ 2 * (1 - p) ^ n := by positivity
    linarith

/-- **Lemma 4.** For [`n ≥ 2`](hyp:hn), [`0 ≤ p ≤ 1`](hyp:hp0) and
[`pⁿ + (1-p)ⁿ ≤ n⁻²`](hyp:hα), a `Binomial(n, p)` variable `η` conditioned on `1 ≤ η ≤ n - 1`
satisfies [`|E(1/η) - 1/(np)| ≤ 5 (np)⁻²`](goal). -/
theorem abs_truncBinE_inv_sub_le {n : ℕ} {p : ℝ} (hn : 2 ≤ n) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hα : p ^ n + (1 - p) ^ n ≤ 1 / (n : ℝ) ^ 2) :
    |truncBinE n p (fun k => (k : ℝ)⁻¹) - 1 / (n * p)| ≤ 5 * (1 / (n * p) ^ 2) :=
  (abs_truncBinE_inv_sub_le_sharp hn hp0 hp1 hα).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

theorem truncBinE_congr {n : ℕ} {p : ℝ} {f g : ℕ → ℝ} (h : ∀ k ∈ Icc 1 (n - 1), f k = g k) :
    truncBinE n p f = truncBinE n p g := by
  unfold truncBinE
  rw [sum_congr rfl fun k hk => by rw [h k hk]]

/-- Swapping the arms: [`n - η` is the truncated binomial with success probability
`1 - p`](goal). -/
theorem truncBinE_reflect (n : ℕ) (p : ℝ) (f : ℕ → ℝ) :
    truncBinE n p (fun k => f (n - k)) = truncBinE n (1 - p) f := by
  have hw : ∀ k ∈ Icc 1 (n - 1), binWeight n p k = binWeight n (1 - p) (n - k) := by
    intro k hk
    have hk := mem_Icc.mp hk
    unfold binWeight
    rw [Nat.choose_symm (by omega), show n - (n - k) = k by omega, sub_sub_cancel]
    ring
  have hsum : ∀ g : ℕ → ℝ, ∑ k ∈ Icc 1 (n - 1), binWeight n p k * g (n - k) =
      ∑ k ∈ Icc 1 (n - 1), binWeight n (1 - p) k * g k := fun g => by
    refine sum_nbij' (fun k => n - k) (fun k => n - k) ?_ ?_ ?_ ?_ ?_
    · intro k hk; have := mem_Icc.mp hk; simp only [mem_Icc]; omega
    · intro k hk; have := mem_Icc.mp hk; simp only [mem_Icc]; omega
    · intro k hk; have := mem_Icc.mp hk; omega
    · intro k hk; have := mem_Icc.mp hk; omega
    · intro k hk; rw [hw k hk]
  have h1 := hsum fun _ => 1
  simp only [mul_one] at h1
  unfold truncBinE
  rw [hsum f, h1]

/-- [Truncated expectations are linear](goal), when [the truncation event has positive
probability](hyp:hZ). -/
theorem truncBinE_affine {n : ℕ} {p : ℝ} (hZ : ∑ k ∈ Icc 1 (n - 1), binWeight n p k ≠ 0)
    (a b c : ℝ) (f g : ℕ → ℝ) :
    truncBinE n p (fun k => a * f k + b * g k + c) =
      a * truncBinE n p f + b * truncBinE n p g + c := by
  unfold truncBinE
  have h : ∑ k ∈ Icc 1 (n - 1), binWeight n p k * (a * f k + b * g k + c) =
      a * ∑ k ∈ Icc 1 (n - 1), binWeight n p k * f k +
        b * ∑ k ∈ Icc 1 (n - 1), binWeight n p k * g k +
          c * ∑ k ∈ Icc 1 (n - 1), binWeight n p k := by
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun k _ => by ring
  rw [h]
  field_simp

/-! ### The design -/

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The [assignments the re-randomized design accepts](goal): treated sets that are neither empty
nor everything. -/
def mixedSets (U : Type*) [Fintype U] [DecidableEq U] : Finset (Finset U) :=
  univ.filter fun A => 0 < A.card ∧ A.card < Fintype.card U

/-- The [expectation of `F A` under the re-randomized Bernoulli design](goal): each unit is
treated independently with probability `p`, conditional on both arms being nonempty. `A` is the
treated set. -/
noncomputable def brE (p : ℝ) (F : Finset U → ℝ) : ℝ :=
  (∑ A ∈ mixedSets U, p ^ A.card * (1 - p) ^ (Fintype.card U - A.card) * F A) /
    ∑ A ∈ mixedSets U, p ^ A.card * (1 - p) ^ (Fintype.card U - A.card)

/-- The [variance under the re-randomized Bernoulli design](goal). -/
noncomputable def brVar (p : ℝ) (F : Finset U → ℝ) : ℝ :=
  brE p fun A => (F A - brE p F) ^ 2

/-- The [difference in means with the realized arm sizes](goal), for the treated set `A` and
potential outcomes `y1`, `y0`. -/
noncomputable def diffMeans (y1 y0 : U → ℝ) (A : Finset U) : ℝ :=
  (∑ i ∈ A, y1 i) / A.card - (∑ i ∈ univ \ A, y0 i) / (univ \ A).card

theorem diffMeans_eq_dimOn (y1 y0 : U → ℝ) {k : ℕ} {A : Finset U}
    (hA : A ∈ powersetCard k (univ : Finset U)) :
    diffMeans y1 y0 A = dimOn univ k y1 y0 A := by
  have hA := mem_powersetCard.mp hA
  unfold diffMeans dimOn
  rw [card_sdiff_of_subset hA.1, Nat.cast_sub (card_le_card hA.1), hA.2]

theorem sum_mixedSets (p : ℝ) (F : Finset U → ℝ) :
    ∑ A ∈ mixedSets U, p ^ A.card * (1 - p) ^ (Fintype.card U - A.card) * F A =
      ∑ k ∈ Icc 1 (Fintype.card U - 1), binWeight (Fintype.card U) p k * subsetAvg univ k F := by
  rw [← sum_fiberwise_of_maps_to (g := Finset.card) (t := Icc 1 (Fintype.card U - 1))
    (fun A hA => by
      have := (mem_filter.mp hA).2
      simp only [mem_Icc]; omega)]
  refine sum_congr rfl fun k hk => ?_
  have hk := mem_Icc.mp hk
  have hset : (mixedSets U).filter (fun A => A.card = k) = powersetCard k univ := by
    ext A
    simp only [mixedSets, mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
    omega
  have hc : ((Fintype.card U).choose k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : k ≤ Fintype.card U)).ne'
  rw [hset, sum_congr rfl fun A hA => by rw [(mem_powersetCard.mp hA).2], ← mul_sum]
  unfold binWeight subsetAvg
  rw [card_univ]
  field_simp

/-- **Conditioning on the number treated.** [The re-randomized Bernoulli design draws the number
treated from the truncated binomial, then a simple random sample of that size](goal). -/
theorem brE_eq_truncBinE (p : ℝ) (F : Finset U → ℝ) :
    brE p F = truncBinE (Fintype.card U) p fun k => subsetAvg univ k F := by
  unfold brE truncBinE
  rw [sum_mixedSets]
  congr 1
  have h := sum_mixedSets (U := U) p fun _ => 1
  simp only [mul_one] at h
  rw [h]
  refine sum_congr rfl fun k hk => ?_
  rw [subsetAvg_const (by rw [card_univ]; have := mem_Icc.mp hk; omega), mul_one]

/-- [The difference in means is unbiased under the re-randomized Bernoulli design](goal), when
[both arms can be nonempty](hyp:hZ). -/
theorem brE_diffMeans {p : ℝ} (hZ : p ^ Fintype.card U + (1 - p) ^ Fintype.card U ≠ 1)
    (hN : 1 ≤ Fintype.card U) (y1 y0 : U → ℝ) :
    brE p (diffMeans y1 y0) = (∑ i, y1 i - ∑ i, y0 i) / Fintype.card U := by
  have hZ' : ∑ k ∈ Icc 1 (Fintype.card U - 1), binWeight (Fintype.card U) p k ≠ 0 := by
    rw [sum_binWeight hN]; exact fun h => hZ (by linarith)
  rw [brE_eq_truncBinE, truncBinE_congr (g := fun _ => 0 * 0 + 0 * 0 +
    (∑ i, y1 i - ∑ i, y0 i) / Fintype.card U) (fun k hk => ?_),
    truncBinE_affine hZ' 0 0 _ (fun _ => 0) (fun _ => 0)]
  · ring
  · have hk := mem_Icc.mp hk
    rw [subsetAvg_congr _ _ fun A hA => diffMeans_eq_dimOn y1 y0 hA,
      expect_dim_cr (by omega) (by omega)]
    ring

/-- **The variance under the re-randomized Bernoulli design**:
[`S_t E(1/η_t) + S_c E(1/η_c) - S_tc/N`](goal), the display before Lemma 4. -/
theorem brVar_diffMeans {p : ℝ} (hZ : p ^ Fintype.card U + (1 - p) ^ Fintype.card U ≠ 1)
    (hN : 1 ≤ Fintype.card U) (y1 y0 : U → ℝ) :
    brVar p (diffMeans y1 y0) =
      popVar univ y1 * truncBinE (Fintype.card U) p (fun k => (k : ℝ)⁻¹) +
        popVar univ y0 * truncBinE (Fintype.card U) (1 - p) (fun k => (k : ℝ)⁻¹) -
          popVar univ (fun i => y1 i - y0 i) / Fintype.card U := by
  have hZ' : ∑ k ∈ Icc 1 (Fintype.card U - 1), binWeight (Fintype.card U) p k ≠ 0 := by
    rw [sum_binWeight hN]; exact fun h => hZ (by linarith)
  unfold brVar
  rw [brE_diffMeans hZ hN, brE_eq_truncBinE,
    ← truncBinE_reflect (Fintype.card U) p (fun k => (k : ℝ)⁻¹)]
  refine Eq.trans (truncBinE_congr fun k hk => ?_) ((truncBinE_affine hZ' (popVar univ y1)
    (popVar univ y0) (-(popVar univ (fun i => y1 i - y0 i) / Fintype.card U)) _ _).trans
      (sub_eq_add_neg _ _).symm)
  have hk := mem_Icc.mp hk
  have hv := var_dim_cr (U := U) (nt := k) (by omega) (by omega) y1 y0
  unfold subsetVar at hv
  rw [expect_dim_cr (by omega) (by omega)] at hv
  rw [subsetAvg_congr _ _ fun A hA => by rw [diffMeans_eq_dimOn y1 y0 hA], hv,
    Nat.cast_sub (by omega)]
  ring

/-- **Theorem 5.** Let [`N ≥ 2`](hyp:hN), [`n_t ≤ N`](hyp:hnt) and `p = n_t/N` with
[`p^N + (1-p)^N ≤ N⁻²`](hyp:hα). [The variances of the difference in means under the
re-randomized Bernoulli design and under complete randomization of `n_t` units differ by at most
`5 (S_t/n_t² + S_c/n_c²)`](goal). -/
theorem abs_brVar_sub_crVar_le {nt : ℕ} (hN : 2 ≤ Fintype.card U) (hnt : nt ≤ Fintype.card U)
    (hα : ((nt : ℝ) / Fintype.card U) ^ Fintype.card U +
      (1 - (nt : ℝ) / Fintype.card U) ^ Fintype.card U ≤ 1 / (Fintype.card U : ℝ) ^ 2)
    (y1 y0 : U → ℝ) :
    |brVar ((nt : ℝ) / Fintype.card U) (diffMeans y1 y0) -
        subsetVar univ nt (diffMeans y1 y0)| ≤
      5 * (popVar univ y1 / (nt : ℝ) ^ 2 +
        popVar univ y0 / ((Fintype.card U : ℝ) - nt) ^ 2) := by
  have hx : (2 : ℝ) ≤ Fintype.card U := by exact_mod_cast hN
  have hx0 : (0 : ℝ) < Fintype.card U := by linarith
  have hntx : (nt : ℝ) ≤ Fintype.card U := by exact_mod_cast hnt
  set p : ℝ := (nt : ℝ) / Fintype.card U with hp
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by rw [hp, div_le_one hx0]; exact hntx
  have hα' : (1 - p) ^ Fintype.card U + (1 - (1 - p)) ^ Fintype.card U ≤
      1 / (Fintype.card U : ℝ) ^ 2 := by rw [sub_sub_cancel, add_comm]; exact hα
  have hpos : 0 < p := pos_of_trunc_cond hN hp0 hα
  have hpos' : 0 < 1 - p := pos_of_trunc_cond hN (by linarith) hα'
  have hNp : (Fintype.card U : ℝ) * p = nt := by rw [hp]; field_simp
  have hNq : (Fintype.card U : ℝ) * (1 - p) = (Fintype.card U : ℝ) - nt := by
    rw [mul_sub, hNp, mul_one]
  have hnt0 : 0 < nt := by
    have : (0 : ℝ) < nt := hNp ▸ mul_pos hx0 hpos
    exact_mod_cast this
  have hntN : nt < Fintype.card U := by
    have : (0 : ℝ) < (Fintype.card U : ℝ) - nt := hNq ▸ mul_pos hx0 hpos'
    exact_mod_cast sub_pos.mp this
  have hZ : p ^ Fintype.card U + (1 - p) ^ Fintype.card U ≠ 1 := by
    refine (hα.trans_lt ?_).ne
    rw [div_lt_one (by positivity)]; nlinarith
  have h1 := abs_truncBinE_inv_sub_le hN hp0 hp1 hα
  have h2 := abs_truncBinE_inv_sub_le hN hpos'.le (by linarith) hα'
  rw [hNp] at h1
  rw [hNq] at h2
  have hS1 : 0 ≤ popVar univ y1 := popVar_nonneg y1 (by rw [card_univ]; omega)
  have hS0 : 0 ≤ popVar univ y0 := popVar_nonneg y0 (by rw [card_univ]; omega)
  rw [brVar_diffMeans hZ (by omega), subsetVar_congr fun A hA => diffMeans_eq_dimOn y1 y0 hA,
    var_dim_cr hnt0 hntN]
  set e1 := truncBinE (Fintype.card U) p (fun k => (k : ℝ)⁻¹)
  set e0 := truncBinE (Fintype.card U) (1 - p) (fun k => (k : ℝ)⁻¹)
  have e : popVar univ y1 * e1 + popVar univ y0 * e0 -
        popVar univ (fun i => y1 i - y0 i) / Fintype.card U -
      (popVar univ y1 / nt + popVar univ y0 / ((Fintype.card U : ℝ) - nt) -
        popVar univ (fun i => y1 i - y0 i) / Fintype.card U) =
      popVar univ y1 * (e1 - 1 / nt) +
        popVar univ y0 * (e0 - 1 / ((Fintype.card U : ℝ) - nt)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hS1, abs_of_nonneg hS0]
  calc _ ≤ popVar univ y1 * (5 * (1 / (nt : ℝ) ^ 2)) +
        popVar univ y0 * (5 * (1 / ((Fintype.card U : ℝ) - nt) ^ 2)) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 hS1) (mul_le_mul_of_nonneg_left h2 hS0)
    _ = _ := by ring

end ExperimentLib.PougetAbadieEtAl
