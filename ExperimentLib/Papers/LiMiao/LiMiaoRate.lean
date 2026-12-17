/-
JRN-670: the rates of arXiv:2505.20780v2 (Theorems 2(ii) and 3) for the pair Horvitz–Thompson
estimator under Bernoulli assignment. See `docs/notes/dyadic-proof-check.md` ("paper B").

With outcomes bounded by `K` (Assumption 2), treatment probabilities at least `P₁` and control
probabilities at least `P₀`, and the paper's counterfactual degrees `|N_i(b)|` (`nbrD`), with
`d₁(b)` their mean (`avgDeg`) and `d₂(b)` the mean of their squares (`sqDeg`):

* `lm_var_le`: `Var(τ̂_HT) ≤ (8K²/n) (d₂(1)/P₁ + d₂(0)/P₀ + d₁(1)/P₁² + d₁(0)/P₀²)` at every `n`.
  The proof bounds the exact variance `var_pairHTb_hoeffding`; v1's supplement bounds the same
  terms covariance by covariance.
* `Pr_pairHTb_dev_ge_le_rateSq`: hence, by Chebyshev, `Pr(|τ̂_HT − τ| ≥ M rₙ) ≤ 32K²/M²` with the
  paper's `rₙ = max_b {P_b⁻¹ d₁(b)^{1/2}, P_b^{-1/2} d₂(b)^{1/2}} n^{-1/2}` (`rateSq` is `rₙ²`).
  This is `τ̂_HT − τ = O_p(rₙ)` with an explicit constant.
* `Pr_pairHTb_dev_ge_le_sqDeg`: with `P₀, P₁ ≥ c`, `Var(τ̂_HT) ≤ (32K²/c²) max_b d₂(b)/n` and
  `Pr(|τ̂_HT − τ| ≥ M (max_b d₂(b)/n)^{1/2}) ≤ 32K²/(c² M²)`.

Not here: complete randomization (the library has no variance under that design) and the Hájek
estimator.
-/
module

public import ExperimentLib.Papers.LiMiao.LiMiaoDyadic
public import Causalean.Stat.FiniteDesign.Chebyshev

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib
namespace Dyadic

variable {U : Type*} [Fintype U] [DecidableEq U]

/-! ### Degrees -/

/-- The [average counterfactual degree](goal) `d₁(b) = n⁻¹ ∑ᵢ |N_i(b)|` (Definition 1). -/
noncomputable def avgDeg (Y : PairOut U) (b : Bool) : ℝ :=
  (1 / (Fintype.card U : ℝ)) * ∑ i, (nbrD Y i b : ℝ)

/-- The [mean squared counterfactual degree](goal) `d₂(b) = n⁻¹ ∑ᵢ |N_i(b)|²` (Definition 1). -/
noncomputable def sqDeg (Y : PairOut U) (b : Bool) : ℝ :=
  (1 / (Fintype.card U : ℝ)) * ∑ i, (nbrD Y i b : ℝ) ^ 2

/-- The [square of the paper's rate](goal)
`rₙ² = max_b max(d₁(b)/P_b², d₂(b)/P_b)/n` (Theorem 2), for [minimum treatment and control
probabilities](hyp:P1,P0). -/
noncomputable def rateSq (Y : PairOut U) (P1 P0 : ℝ) : ℝ :=
  max (max (avgDeg Y true / P1 ^ 2) (sqDeg Y true / P1))
      (max (avgDeg Y false / P0 ^ 2) (sqDeg Y false / P0)) / (Fintype.card U : ℝ)

/-! ### Bounds on the symmetrized outcomes -/

section Bounds

variable (Y : PairOut U) (K : ℝ) (hK : ∀ i j b, |Y i j b b| ≤ K)

omit [Fintype U] [DecidableEq U] in
include hK in
lemma pairS_sq_le (i j : U) (b : Bool) : pairS Y i j b ^ 2 ≤ 4 * K ^ 2 := by
  have h : |pairS Y i j b| ≤ 2 * K := by
    unfold pairS
    calc |Y i j b b + Y j i b b| ≤ |Y i j b b| + |Y j i b b| := abs_add_le _ _
      _ ≤ 2 * K := by linarith [hK i j b, hK j i b]
  calc pairS Y i j b ^ 2 = |pairS Y i j b| ^ 2 := (sq_abs _).symm
    _ ≤ (2 * K) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = 4 * K ^ 2 := by ring

include hK in
open scoped Classical in
/-- `∑_{j ≠ i} S_ij(b)² ≤ 4K² d_i(b)`, with `d_i(b)` the partners with `S_ij(b) ≠ 0`. -/
lemma sum_pairS_sq_le (i : U) (b : Bool) :
    ∑ j ∈ univ.erase i, pairS Y i j b ^ 2 ≤ 4 * K ^ 2 * (degS Y i b : ℝ) := by
  have h1 : ∑ j ∈ univ.erase i, pairS Y i j b ^ 2
      = ∑ j ∈ (univ.erase i).filter (fun j => pairS Y i j b ≠ 0), pairS Y i j b ^ 2 := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ => by by_cases h : pairS Y i j b = 0 <;> simp [h]
  rw [h1]
  calc ∑ j ∈ (univ.erase i).filter (fun j => pairS Y i j b ≠ 0), pairS Y i j b ^ 2
      ≤ ∑ _j ∈ (univ.erase i).filter (fun j => pairS Y i j b ≠ 0), 4 * K ^ 2 :=
        Finset.sum_le_sum fun j _ => pairS_sq_le Y K hK i j b
    _ = 4 * K ^ 2 * (degS Y i b : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl

include hK in
open scoped Classical in
/-- `(∑_{j ≠ i} S_ij(b))² ≤ 4K² d_i(b)²` (Cauchy–Schwarz on the support). -/
lemma sq_sum_pairS_le (i : U) (b : Bool) :
    (∑ j ∈ univ.erase i, pairS Y i j b) ^ 2 ≤ 4 * K ^ 2 * (degS Y i b : ℝ) ^ 2 := by
  have h0 : (∑ j ∈ univ.erase i, pairS Y i j b) ^ 2 ≤ (∑ j ∈ univ.erase i, |pairS Y i j b|)
    ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) 2
  have hcs := sq_sum_abs_le (univ.erase i) (fun j => pairS Y i j b)
  have hd : (((univ.erase i).filter fun j => pairS Y i j b ≠ 0).card : ℝ) = (degS Y i b : ℝ) := rfl
  rw [hd] at hcs
  have hsq := sum_pairS_sq_le Y K hK i b
  have hdeg : (0 : ℝ) ≤ degS Y i b := Nat.cast_nonneg _
  calc (∑ j ∈ univ.erase i, pairS Y i j b) ^ 2 ≤ (∑ j ∈ univ.erase i, |pairS Y i j b|) ^ 2 := h0
    _ ≤ (degS Y i b : ℝ) * ∑ j ∈ univ.erase i, pairS Y i j b ^ 2 := hcs
    _ ≤ (degS Y i b : ℝ) * (4 * K ^ 2 * (degS Y i b : ℝ)) := mul_le_mul_of_nonneg_left hsq hdeg
    _ = 4 * K ^ 2 * (degS Y i b : ℝ) ^ 2 := by ring

end Bounds

/-! ### The variance bound -/

section Variance

variable (p : U → ℝ) (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i < 1) (Y : PairOut U)
  (K : ℝ) (hK : ∀ i j b, |Y i j b b| ≤ K)
  (P1 P0 : ℝ) (hP1 : 0 < P1) (hP0 : 0 < P0) (hP1p : ∀ i, P1 ≤ p i) (hP0q : ∀ i, P0 ≤ 1 - p i)

include hp0 hp1 hK hP1 hP0 hP1p hP0q in
/-- One unit's main-effect term: `(∑ⱼ (q_i S_ij(1) + p_i S_ij(0)))²/(p_i q_i)
≤ 8K² (d_i(1)²/P₁ + d_i(0)²/P₀)`. -/
lemma main_term_le (i : U) :
    (∑ j ∈ univ.erase i, mainCoef p Y i j) ^ 2 / (p i * (1 - p i))
      ≤ 8 * K ^ 2 * ((nbrD Y i true : ℝ) ^ 2 / P1 + (nbrD Y i false : ℝ) ^ 2 / P0) := by
  set A := ∑ j ∈ univ.erase i, pairS Y i j true
  set B := ∑ j ∈ univ.erase i, pairS Y i j false
  have hsum : ∑ j ∈ univ.erase i, mainCoef p Y i j = (1 - p i) * A + p i * B := by
    unfold mainCoef
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hsum]
  have hp := hp0 i
  have hq : 0 < 1 - p i := by linarith [hp1 i]
  have hA : A ^ 2 ≤ 4 * K ^ 2 * (nbrD Y i true : ℝ) ^ 2 := by
    refine (sq_sum_pairS_le Y K hK i true).trans ?_
    have := (Nat.cast_le (α := ℝ)).mpr (degS_le_nbrD Y i true)
    gcongr
  have hB : B ^ 2 ≤ 4 * K ^ 2 * (nbrD Y i false : ℝ) ^ 2 := by
    refine (sq_sum_pairS_le Y K hK i false).trans ?_
    have := (Nat.cast_le (α := ℝ)).mpr (degS_le_nbrD Y i false)
    gcongr
  -- `(qA + pB)²/(pq) ≤ 2A²/P₁ + 2B²/P₀`
  have hq1 : 1 - p i ≤ p i / P1 :=
    le_trans (by linarith) ((one_le_div hP1).mpr (hP1p i))
  have hp1' : p i ≤ (1 - p i) / P0 :=
    le_trans (by linarith [hp1 i]) ((one_le_div hP0).mpr (hP0q i))
  have key : ((1 - p i) * A + p i * B) ^ 2 / (p i * (1 - p i))
      ≤ 2 * A ^ 2 / P1 + 2 * B ^ 2 / P0 := by
    rw [div_le_iff₀ (mul_pos hp hq)]
    have h1 : ((1 - p i) * A + p i * B) ^ 2
        ≤ 2 * (1 - p i) ^ 2 * A ^ 2 + 2 * p i ^ 2 * B ^ 2 := by
      nlinarith [sq_nonneg ((1 - p i) * A - p i * B)]
    have h2 : (1 - p i) ^ 2 * A ^ 2 ≤ A ^ 2 / P1 * (p i * (1 - p i)) := by
      have : (1 - p i) ^ 2 ≤ (1 - p i) * (p i / P1) := by
        rw [sq]; exact mul_le_mul_of_nonneg_left hq1 hq.le
      calc (1 - p i) ^ 2 * A ^ 2 ≤ (1 - p i) * (p i / P1) * A ^ 2 :=
            mul_le_mul_of_nonneg_right this (sq_nonneg _)
        _ = A ^ 2 / P1 * (p i * (1 - p i)) := by ring
    have h3 : p i ^ 2 * B ^ 2 ≤ B ^ 2 / P0 * (p i * (1 - p i)) := by
      have : p i ^ 2 ≤ p i * ((1 - p i) / P0) := by
        rw [sq]; exact mul_le_mul_of_nonneg_left hp1' hp.le
      calc p i ^ 2 * B ^ 2 ≤ p i * ((1 - p i) / P0) * B ^ 2 :=
            mul_le_mul_of_nonneg_right this (sq_nonneg _)
        _ = B ^ 2 / P0 * (p i * (1 - p i)) := by ring
    have e : (2 * A ^ 2 / P1 + 2 * B ^ 2 / P0) * (p i * (1 - p i))
        = 2 * (A ^ 2 / P1 * (p i * (1 - p i))) + 2 * (B ^ 2 / P0 * (p i * (1 - p i))) := by ring
    rw [e]
    linarith
  calc ((1 - p i) * A + p i * B) ^ 2 / (p i * (1 - p i)) ≤ 2 * A ^ 2 / P1 + 2 * B ^ 2 / P0 := key
    _ ≤ 2 * (4 * K ^ 2 * (nbrD Y i true : ℝ) ^ 2) / P1
          + 2 * (4 * K ^ 2 * (nbrD Y i false : ℝ) ^ 2) / P0 := by gcongr
    _ = 8 * K ^ 2 * ((nbrD Y i true : ℝ) ^ 2 / P1 + (nbrD Y i false : ℝ) ^ 2 / P0) := by ring

omit [Fintype U] [DecidableEq U] in
include hp0 hp1 hP1 hP0 hP1p hP0q in
/-- One pair's product term: `(q_i q_j S_ij(1) − p_i p_j S_ij(0))²/(p_i q_i p_j q_j)
≤ 2 S_ij(1)²/P₁² + 2 S_ij(0)²/P₀²`. -/
lemma prod_term_le (i j : U) :
    prodCoef p Y i j ^ 2 / (p i * (1 - p i) * (p j * (1 - p j)))
      ≤ 2 * pairS Y i j true ^ 2 / P1 ^ 2 + 2 * pairS Y i j false ^ 2 / P0 ^ 2 := by
  set a := pairS Y i j true
  set b := pairS Y i j false
  have hpi := hp0 i
  have hpj := hp0 j
  have hqi : 0 < 1 - p i := by linarith [hp1 i]
  have hqj : 0 < 1 - p j := by linarith [hp1 j]
  have hden : 0 < p i * (1 - p i) * (p j * (1 - p j)) := by positivity
  unfold prodCoef
  rw [div_le_iff₀ hden]
  set qi := 1 - p i
  set qj := 1 - p j
  have h1 : (qi * qj * a - p i * p j * b) ^ 2 ≤ 2 * (qi * qj) ^ 2 * a ^ 2 + 2 * (p i * p j) ^ 2 * b
    ^ 2 := by
    nlinarith [sq_nonneg (qi * qj * a + p i * p j * b)]
  -- `(q_i q_j)² ≤ p_i p_j q_i q_j / P₁²` since `q ≤ 1 ≤ p/P₁`
  have hqa : qi ≤ p i / P1 := le_trans (by linarith) ((one_le_div hP1).mpr (hP1p i))
  have hqb : qj ≤ p j / P1 := le_trans (by linarith) ((one_le_div hP1).mpr (hP1p j))
  have hpa : p i ≤ qi / P0 := le_trans (by linarith [hp1 i]) ((one_le_div hP0).mpr (hP0q i))
  have hpb : p j ≤ qj / P0 := le_trans (by linarith [hp1 j]) ((one_le_div hP0).mpr (hP0q j))
  have h2 : (qi * qj) ^ 2 ≤ (p i * qi * (p j * qj)) / P1 ^ 2 := by
    have : qi * qj ≤ p i / P1 * (p j / P1) :=
      mul_le_mul hqa hqb hqj.le (by positivity)
    calc (qi * qj) ^ 2 = (qi * qj) * (qi * qj) := sq _
      _ ≤ (qi * qj) * (p i / P1 * (p j / P1)) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = (p i * qi * (p j * qj)) / P1 ^ 2 := by field_simp
  have h3 : (p i * p j) ^ 2 ≤ (p i * qi * (p j * qj)) / P0 ^ 2 := by
    have : p i * p j ≤ qi / P0 * (qj / P0) :=
      mul_le_mul hpa hpb hpj.le (by positivity)
    calc (p i * p j) ^ 2 = (p i * p j) * (p i * p j) := sq _
      _ ≤ (p i * p j) * (qi / P0 * (qj / P0)) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = (p i * qi * (p j * qj)) / P0 ^ 2 := by field_simp
  have h2' := mul_le_mul_of_nonneg_right h2 (sq_nonneg a)
  have h3' := mul_le_mul_of_nonneg_right h3 (sq_nonneg b)
  have e1 : (p i * qi * (p j * qj)) / P1 ^ 2 * a ^ 2
      = a ^ 2 / P1 ^ 2 * (p i * qi * (p j * qj)) := by ring
  have e2 : (p i * qi * (p j * qj)) / P0 ^ 2 * b ^ 2
      = b ^ 2 / P0 ^ 2 * (p i * qi * (p j * qj)) := by ring
  rw [e1] at h2'
  rw [e2] at h3'
  have e3 : (2 * a ^ 2 / P1 ^ 2 + 2 * b ^ 2 / P0 ^ 2) * (p i * qi * (p j * qj))
      = 2 * (a ^ 2 / P1 ^ 2 * (p i * qi * (p j * qj)))
        + 2 * (b ^ 2 / P0 ^ 2 * (p i * qi * (p j * qj))) := by ring
  rw [e3]
  nlinarith

include hp0 hp1 hK hP1 hP0 hP1p hP0q in
/-- **The variance bound behind Theorem 2(ii)** (Bernoulli assignment). With [probabilities in
`(0, 1)`](hyp:hp0,hp1), [outcomes bounded by `K`](hyp:hK) (Assumption 2), [treatment probabilities
at least `P₁ > 0`](hyp:hP1,hP1p) and [control probabilities at least `P₀ > 0`](hyp:hP0,hP0q),
[`Var(τ̂_HT) ≤ (8K²/n)(d₂(1)/P₁ + d₂(0)/P₀ + d₁(1)/P₁² + d₁(0)/P₀²)`](goal), with the paper's
counterfactual degrees. -/
theorem lm_var_le :
    (bd p hp0 hp1).Var (pairHTb p Y)
      ≤ 8 * K ^ 2 / (Fintype.card U : ℝ)
        * (sqDeg Y true / P1 + sqDeg Y false / P0
          + avgDeg Y true / P1 ^ 2 + avgDeg Y false / P0 ^ 2) := by
  rw [var_pairHTb_hoeffding]
  set n := (Fintype.card U : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hmain : ∑ i, (∑ j ∈ univ.erase i, mainCoef p Y i j) ^ 2 / (p i * (1 - p i))
      ≤ ∑ i, 8 * K ^ 2 * ((nbrD Y i true : ℝ) ^ 2 / P1 + (nbrD Y i false : ℝ) ^ 2 / P0) :=
    Finset.sum_le_sum fun i _ => main_term_le p hp0 hp1 Y K hK P1 P0 hP1 hP0 hP1p hP0q i
  have hprod : ∑ i, ∑ j ∈ univ.erase i,
        prodCoef p Y i j ^ 2 / (p i * (1 - p i) * (p j * (1 - p j)))
      ≤ ∑ i, 8 * K ^ 2 * ((nbrD Y i true : ℝ) / P1 ^ 2 + (nbrD Y i false : ℝ) / P0 ^ 2) := by
    refine Finset.sum_le_sum fun i _ => ?_
    calc ∑ j ∈ univ.erase i, prodCoef p Y i j ^ 2 / (p i * (1 - p i) * (p j * (1 - p j)))
        ≤ ∑ j ∈ univ.erase i, (2 * pairS Y i j true ^ 2 / P1 ^ 2
            + 2 * pairS Y i j false ^ 2 / P0 ^ 2) :=
          Finset.sum_le_sum fun j _ => prod_term_le p hp0 hp1 Y P1 P0 hP1 hP0 hP1p hP0q i j
      _ = 2 / P1 ^ 2 * ∑ j ∈ univ.erase i, pairS Y i j true ^ 2
            + 2 / P0 ^ 2 * ∑ j ∈ univ.erase i, pairS Y i j false ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
          congr 1 <;> exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ 2 / P1 ^ 2 * (4 * K ^ 2 * (nbrD Y i true : ℝ))
            + 2 / P0 ^ 2 * (4 * K ^ 2 * (nbrD Y i false : ℝ)) := by
          have h1 := sum_pairS_sq_le Y K hK i true
          have h0 := sum_pairS_sq_le Y K hK i false
          have d1 := (Nat.cast_le (α := ℝ)).mpr (degS_le_nbrD Y i true)
          have d0 := (Nat.cast_le (α := ℝ)).mpr (degS_le_nbrD Y i false)
          have hK2 : 0 ≤ 4 * K ^ 2 := by positivity
          gcongr
          · exact h1.trans (mul_le_mul_of_nonneg_left d1 hK2)
          · exact h0.trans (mul_le_mul_of_nonneg_left d0 hK2)
      _ = 8 * K ^ 2 * ((nbrD Y i true : ℝ) / P1 ^ 2 + (nbrD Y i false : ℝ) / P0 ^ 2) := by
          ring
  have hS2 : ∑ i, 8 * K ^ 2 * ((nbrD Y i true : ℝ) ^ 2 / P1 + (nbrD Y i false : ℝ) ^ 2 / P0)
      = 8 * K ^ 2 * n * (sqDeg Y true / P1 + sqDeg Y false / P0) := by
    rcases eq_or_ne n 0 with h | h
    · have : IsEmpty U := Fintype.card_eq_zero_iff.mp (by rw [hn] at h; exact_mod_cast h)
      simp [Finset.univ_eq_empty, h]
    · unfold sqDeg
      rw [← hn, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div]
      field_simp
  have hS1 : ∑ i, 8 * K ^ 2 * ((nbrD Y i true : ℝ) / P1 ^ 2 + (nbrD Y i false : ℝ) / P0 ^ 2)
      = 8 * K ^ 2 * n * (avgDeg Y true / P1 ^ 2 + avgDeg Y false / P0 ^ 2) := by
    rcases eq_or_ne n 0 with h | h
    · have : IsEmpty U := Fintype.card_eq_zero_iff.mp (by rw [hn] at h; exact_mod_cast h)
      simp [Finset.univ_eq_empty, h]
    · unfold avgDeg
      rw [← hn, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div]
      field_simp
  rw [hS2] at hmain
  rw [hS1] at hprod
  have hA1 : 0 ≤ avgDeg Y true / P1 ^ 2 + avgDeg Y false / P0 ^ 2 := by
    unfold avgDeg; positivity
  have hK0 : 0 ≤ 8 * K ^ 2 * n := by positivity
  rcases eq_or_ne n 0 with h | h
  · simp [h]
  have hn : 0 < n := lt_of_le_of_ne hn0 (Ne.symm h)
  calc 1 / n ^ 2 * (∑ i, (∑ j ∈ univ.erase i, mainCoef p Y i j) ^ 2 / (p i * (1 - p i))
        + 1 / 2 * ∑ i, ∑ j ∈ univ.erase i,
            prodCoef p Y i j ^ 2 / (p i * (1 - p i) * (p j * (1 - p j))))
      ≤ 1 / n ^ 2 * (8 * K ^ 2 * n * (sqDeg Y true / P1 + sqDeg Y false / P0)
          + 1 / 2 * (8 * K ^ 2 * n * (avgDeg Y true / P1 ^ 2 + avgDeg Y false / P0 ^ 2))) := by
        gcongr
    _ ≤ 1 / n ^ 2 * (8 * K ^ 2 * n * (sqDeg Y true / P1 + sqDeg Y false / P0)
          + 8 * K ^ 2 * n * (avgDeg Y true / P1 ^ 2 + avgDeg Y false / P0 ^ 2)) := by
        have := mul_nonneg hK0 hA1
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith
    _ = 8 * K ^ 2 / n * (sqDeg Y true / P1 + sqDeg Y false / P0
          + avgDeg Y true / P1 ^ 2 + avgDeg Y false / P0 ^ 2) := by
        field_simp
        ring

include hp0 hp1 hK hP1 hP0 hP1p hP0q in
/-- The four-term bound is at most `32K² rₙ²`. -/
lemma lm_var_le_rateSq :
    (bd p hp0 hp1).Var (pairHTb p Y) ≤ 32 * K ^ 2 * rateSq Y P1 P0 := by
  refine (lm_var_le p hp0 hp1 Y K hK P1 P0 hP1 hP0 hP1p hP0q).trans ?_
  set n := (Fintype.card U : ℝ)
  set m := max (max (avgDeg Y true / P1 ^ 2) (sqDeg Y true / P1))
      (max (avgDeg Y false / P0 ^ 2) (sqDeg Y false / P0))
  have h1 : sqDeg Y true / P1 ≤ m := le_trans (le_max_right _ _) (le_max_left _ _)
  have h2 : sqDeg Y false / P0 ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
  have h3 : avgDeg Y true / P1 ^ 2 ≤ m := le_trans (le_max_left _ _) (le_max_left _ _)
  have h4 : avgDeg Y false / P0 ^ 2 ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
  have hK0 : 0 ≤ 8 * K ^ 2 / n := by positivity
  calc 8 * K ^ 2 / n * (sqDeg Y true / P1 + sqDeg Y false / P0
        + avgDeg Y true / P1 ^ 2 + avgDeg Y false / P0 ^ 2)
      ≤ 8 * K ^ 2 / n * (4 * m) := by gcongr; linarith
    _ = 32 * K ^ 2 * rateSq Y P1 P0 := by unfold rateSq; ring

include hp0 hp1 hK hP1 hP0 hP1p hP0q in
/-- **Theorem 2(ii) for `τ̂_HT` under Bernoulli assignment, `O_p(rₙ)` with an explicit
constant.** With [probabilities in `(0, 1)`](hyp:hp0,hp1), [outcomes bounded by `K`](hyp:hK),
[treatment and control probabilities at least `P₁, P₀ > 0`](hyp:hP1,hP0,hP1p,hP0q) and [any
`M > 0`](hyp:hM), with the paper's rate `rₙ = √(rateSq)` [positive](hyp:hr),
[`Pr(|τ̂_HT − τ| ≥ M rₙ) ≤ 32K²/M²`](goal). The constant does not depend on `n`, the design or the
outcomes, so `τ̂_HT − τ = O_p(rₙ)` along any sequence. -/
theorem Pr_pairHTb_dev_ge_le_rateSq {M : ℝ} (hM : 0 < M) (hr : 0 < rateSq Y P1 P0) :
    (bd p hp0 hp1).Pr (fun z => M * Real.sqrt (rateSq Y P1 P0) ≤ |pairHTb p Y z - tauP Y|)
      ≤ 32 * K ^ 2 / M ^ 2 := by
  have ht : 0 < M * Real.sqrt (rateSq Y P1 P0) := mul_pos hM (Real.sqrt_pos.mpr hr)
  have hc := FiniteDesign.chebyshev (bd p hp0 hp1) (pairHTb p Y) ht
  rw [E_pairHT_bernoulli] at hc
  refine hc.trans ?_
  have hV := lm_var_le_rateSq p hp0 hp1 Y K hK P1 P0 hP1 hP0 hP1p hP0q
  rw [mul_pow, Real.sq_sqrt hr.le, div_le_div_iff₀ (by positivity) (by positivity)]
  calc (bd p hp0 hp1).Var (pairHTb p Y) * M ^ 2 ≤ 32 * K ^ 2 * rateSq Y P1 P0 * M ^ 2 :=
        mul_le_mul_of_nonneg_right hV (sq_nonneg _)
    _ = 32 * K ^ 2 * (M ^ 2 * rateSq Y P1 P0) := by ring

end Variance

/-! ### Theorem 3 -/

section Theorem3

variable (p : U → ℝ) (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i < 1) (Y : PairOut U)
  (K : ℝ) (hK : ∀ i j b, |Y i j b b| ≤ K)
  (c : ℝ) (hc : 0 < c) (hcp : ∀ i, c ≤ p i) (hcq : ∀ i, c ≤ 1 - p i)

omit [DecidableEq U] in
/-- `d₁(b) ≤ d₂(b)`: degrees are whole numbers. -/
lemma avgDeg_le_sqDeg [DecidableEq U] (Y : PairOut U) (b : Bool) : avgDeg Y b ≤ sqDeg Y b := by
  unfold avgDeg sqDeg
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
  rcases Nat.eq_zero_or_pos (nbrD Y i b) with h | h
  · simp [h]
  · have : (1 : ℝ) ≤ nbrD Y i b := by exact_mod_cast h
    nlinarith

include hp0 hp1 hK hc hcp hcq in
/-- **Theorem 3, the variance.** With [probabilities in `(0, 1)`](hyp:hp0,hp1), [outcomes bounded by
`K`](hyp:hK) and [treatment and control probabilities at least `c > 0`](hyp:hc,hcp,hcq),
[`Var(τ̂_HT) ≤ (32K²/c²) max_b d₂(b)/n`](goal). -/
theorem var_pairHTb_le_sqDeg [Nonempty U] :
    (bd p hp0 hp1).Var (pairHTb p Y)
      ≤ 32 * K ^ 2 / c ^ 2 * (max (sqDeg Y true) (sqDeg Y false) / (Fintype.card U : ℝ)) := by
  refine (lm_var_le_rateSq p hp0 hp1 Y K hK c c hc hc hcp hcq).trans ?_
  obtain ⟨i⟩ := ‹Nonempty U›
  have hc1 : c ≤ 1 := by linarith [hcp i, hp1 i]
  set D := max (sqDeg Y true) (sqDeg Y false)
  have hb : ∀ b, avgDeg Y b / c ^ 2 ≤ D / c ^ 2 ∧ sqDeg Y b / c ≤ D / c ^ 2 := by
    intro b
    have hs : sqDeg Y b ≤ D := by cases b <;> simp [D]
    have hs0 : 0 ≤ sqDeg Y b := by unfold sqDeg; positivity
    have hc2 : c ^ 2 ≤ c := by nlinarith
    refine ⟨by gcongr; exact (avgDeg_le_sqDeg Y b).trans hs, ?_⟩
    calc sqDeg Y b / c ≤ sqDeg Y b / c ^ 2 := div_le_div_of_nonneg_left hs0 (by positivity) hc2
      _ ≤ D / c ^ 2 := by gcongr
  have hm : max (max (avgDeg Y true / c ^ 2) (sqDeg Y true / c))
      (max (avgDeg Y false / c ^ 2) (sqDeg Y false / c)) ≤ D / c ^ 2 :=
    max_le (max_le (hb true).1 (hb true).2) (max_le (hb false).1 (hb false).2)
  unfold rateSq
  have hK0 : 0 ≤ 32 * K ^ 2 := by positivity
  calc 32 * K ^ 2 * (max (max (avgDeg Y true / c ^ 2) (sqDeg Y true / c))
        (max (avgDeg Y false / c ^ 2) (sqDeg Y false / c)) / (Fintype.card U : ℝ))
      ≤ 32 * K ^ 2 * (D / c ^ 2 / (Fintype.card U : ℝ)) := by gcongr
    _ = 32 * K ^ 2 / c ^ 2 * (D / (Fintype.card U : ℝ)) := by ring

include hp0 hp1 hK hc hcp hcq in
/-- **Theorem 3 for `τ̂_HT` under Bernoulli assignment.** With [probabilities in
`(0, 1)`](hyp:hp0,hp1), [outcomes bounded by `K`](hyp:hK), [treatment and control probabilities at
least `c > 0`](hyp:hc,hcp,hcq), [any `M > 0`](hyp:hM) and [`max_b d₂(b) > 0`](hyp:hD),
[`Pr(|τ̂_HT − τ| ≥ M (max_b d₂(b)/n)^{1/2}) ≤ 32K²/(c² M²)`](goal): `τ̂_HT − τ =
O_p(max_b d₂(b)^{1/2} n^{-1/2})`. -/
theorem Pr_pairHTb_dev_ge_le_sqDeg [Nonempty U] {M : ℝ} (hM : 0 < M)
    (hD : 0 < max (sqDeg Y true) (sqDeg Y false)) :
    (bd p hp0 hp1).Pr (fun z => M * Real.sqrt (max (sqDeg Y true) (sqDeg Y false)
        / (Fintype.card U : ℝ)) ≤ |pairHTb p Y z - tauP Y|)
      ≤ 32 * K ^ 2 / (c ^ 2 * M ^ 2) := by
  set D := max (sqDeg Y true) (sqDeg Y false)
  have hn : (0 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
  have hr : 0 < D / (Fintype.card U : ℝ) := div_pos hD hn
  have ht : 0 < M * Real.sqrt (D / (Fintype.card U : ℝ)) := mul_pos hM (Real.sqrt_pos.mpr hr)
  have hcheb := FiniteDesign.chebyshev (bd p hp0 hp1) (pairHTb p Y) ht
  rw [E_pairHT_bernoulli] at hcheb
  refine hcheb.trans ?_
  have hV := var_pairHTb_le_sqDeg p hp0 hp1 Y K hK c hc hcp hcq
  rw [mul_pow, Real.sq_sqrt hr.le, div_le_div_iff₀ (by positivity) (by positivity)]
  calc (bd p hp0 hp1).Var (pairHTb p Y) * (c ^ 2 * M ^ 2)
      ≤ 32 * K ^ 2 / c ^ 2 * (D / (Fintype.card U : ℝ)) * (c ^ 2 * M ^ 2) :=
        mul_le_mul_of_nonneg_right hV (by positivity)
    _ = 32 * K ^ 2 * (M ^ 2 * (D / (Fintype.card U : ℝ))) := by
        field_simp

end Theorem3

end Dyadic
end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.Dyadic

@[deprecated (since := "2026-12-13")] alias lm_theorem2_ii := Pr_pairHTb_dev_ge_le_rateSq
@[deprecated (since := "2026-12-13")] alias lm_theorem3_var := var_pairHTb_le_sqDeg
@[deprecated (since := "2026-12-13")] alias lm_theorem3 := Pr_pairHTb_dev_ge_le_sqDeg

end ExperimentLib.Dyadic
