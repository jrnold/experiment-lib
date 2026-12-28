module

public import ExperimentLib.Papers.ChenAu.TrimmedMatch
public import Mathlib.Data.List.Sort
public import Mathlib.Data.List.ProdSigma

/-!
# Chen and Au (2022): Algorithm 1

Appendix A.1 of [chen2022] gives Algorithm 1, whose stated output is the roots of the trimmed-mean
equation (5.2). It sweeps `θ` upwards through the crossing points `θ_{ij}` of Lemma 2, swaps an
index into the untrimmed set `I` whenever a crossing changes `I`, records the candidate root `a/b`
of the cell to the right of the swap, and keeps a candidate if it lies in its cell.

The cell to the left of the first swap is never examined. `exists_crossing_le_of_mem_algorithm1`
proves that every output is at least some crossing point, for any data, and
`algorithm1_misses_root` gives data whose only root lies below all crossing points.

## Main definitions

- `crossing`, `crossingPairs`: the points `θ_{ij}`, and the pairs `i < j` sorted by `θ_{ij}`.
- `algStep`, `algOutput`, `algorithm1`: steps (iii) and (iv), and the algorithm.

## Main results

- `exists_crossing_le_of_mem_algorithm1`: outputs are never below every crossing point.
- `algorithm1_misses_root`: the only root is not in the output.
- `algorithm1_exAlg_eq_nil`, `algorithm1_finds_root`: two runs, one with no output and one that
  outputs a root.

## References

- [chen2022] A. Chen and T. C. Au, Ann. Appl. Stat. 16(1) (2022), Appendix A.1.
-/

@[expose] public section

open Finset

namespace ExperimentLib
namespace ChenAu

section Algorithm

variable {n : ℕ} {K : Type*} [Field K] [LinearOrder K]

/-- The crossing point `θ_{ij} = (y_j - y_i)/(x_j - x_i)` of a pair `p = (i, j)`. -/
def crossing (x y : Fin n → K) (p : Fin n × Fin n) : K :=
  (y p.2 - y p.1) / (x p.2 - x p.1)

/-- Step (i): the pairs `i < j`, ordered by increasing crossing point. -/
def crossingPairs (x y : Fin n → K) : List (Fin n × Fin n) :=
  ((List.finRange n ×ˢ List.finRange n).filter fun p ↦ p.1 < p.2).insertionSort
    fun p q ↦ crossing x y p ≤ crossing x y q

/-- The state of the sweep: the untrimmed set `I`, its sums `a = Σ_I y` and `b = Σ_I x`, and the
recorded pairs `(Θ₁[k], Θ₂[k])`, each a candidate `a/b` with the crossing point of its swap. -/
structure AlgState (n : ℕ) (K : Type*) where
  /-- The untrimmed indices. -/
  I : Finset (Fin n)
  /-- The sum of `y` over `I`. -/
  a : K
  /-- The sum of `x` over `I`. -/
  b : K
  /-- The recorded pairs `(Θ₁[k], Θ₂[k])`. -/
  out : List (K × K)

/-- Replace `i` by `j` in the untrimmed set, update `a` and `b`, and append `a/b` to `Θ₁` and the
crossing point `t` to `Θ₂`. -/
def AlgState.swap (s : AlgState n K) (x y : Fin n → K) (i j : Fin n) (t : K) : AlgState n K where
  I := insert j (s.I.erase i)
  a := s.a + y j - y i
  b := s.b + x j - x i
  out := s.out ++ [((s.a + y j - y i) / (s.b + x j - x i), t)]

/-- Step (iii) for one crossing `p = (i_k, j_k)`: (a) if `i_k ∈ I` and `j_k ∉ I`, swap `i_k` for
`j_k`; (b) if `j_k ∈ I` and `i_k ∉ I`, swap `j_k` for `i_k`; (c) otherwise continue. -/
def algStep (x y : Fin n → K) (s : AlgState n K) (p : Fin n × Fin n) : AlgState n K :=
  if p.1 ∈ s.I ∧ p.2 ∉ s.I then s.swap x y p.1 p.2 (crossing x y p)
  else if p.2 ∈ s.I ∧ p.1 ∉ s.I then s.swap x y p.2 p.1 (crossing x y p)
  else s

/-- Step (iv): with `∞` appended to `Θ₂`, keep `Θ₁[k]` if `Θ₂[k] ≤ Θ₁[k] ≤ Θ₂[k + 1]`. -/
def algOutput : List (K × K) → List K
  | [] => []
  | [(c, t)] => if t ≤ c then [c] else []
  | (c, t) :: (c', t') :: L =>
      (if t ≤ c ∧ c ≤ t' then [c] else []) ++ algOutput ((c', t') :: L)

/-- **Algorithm 1** of Appendix A.1, for pairs already in the order `x_1 < ... < x_n` of step (i).
Step (ii) starts from `I = {i : m < i ≤ n - m}` (1-based) with nothing recorded. The paper does
not say what to do when `b = 0`; here `a/0 = 0`. -/
def algorithm1 (x y : Fin n → K) (m : ℕ) : List K :=
  let I₀ : Finset (Fin n) := univ.filter fun i ↦ m ≤ i.val ∧ i.val < n - m
  algOutput ((crossingPairs x y).foldl (algStep x y) ⟨I₀, ∑ i ∈ I₀, y i, ∑ i ∈ I₀, x i, []⟩).out

omit [Field K] in
/-- An output of step (iv) is a recorded candidate that is at least its own crossing point. -/
theorem exists_mem_of_mem_algOutput {c : K} :
    ∀ {L : List (K × K)}, c ∈ algOutput L → ∃ t, (c, t) ∈ L ∧ t ≤ c
  | [], h => by simp [algOutput] at h
  | [(c₁, t₁)], h => by
      by_cases ht : t₁ ≤ c₁
      · simp only [algOutput, ht, ↓reduceIte, List.mem_singleton] at h
        subst h
        exact ⟨t₁, by simp, ht⟩
      · simp [algOutput, ht] at h
  | (c₁, t₁) :: (c₂, t₂) :: L, h => by
      rw [algOutput, List.mem_append] at h
      rcases h with h | h
      · by_cases ht : t₁ ≤ c₁ ∧ c₁ ≤ t₂
        · simp only [ht, and_self, ↓reduceIte, List.mem_singleton] at h
          subst h
          exact ⟨t₁, by simp, ht.1⟩
        · simp [ht] at h
      · obtain ⟨t, hmem, ht⟩ := exists_mem_of_mem_algOutput h
        exact ⟨t, List.mem_cons_of_mem _ hmem, ht⟩

omit [LinearOrder K] in
/-- Every crossing point recorded in `Θ₂` during the sweep is the crossing point of a swept
pair. -/
theorem exists_crossing_of_mem_out (x y : Fin n → K) {r : K × K} :
    ∀ (ps : List (Fin n × Fin n)) (s : AlgState n K),
      r ∈ (ps.foldl (algStep x y) s).out → r ∈ s.out ∨ ∃ p ∈ ps, r.2 = crossing x y p
  | [], s, h => Or.inl h
  | p :: ps, s, h => by
      rcases exists_crossing_of_mem_out x y ps (algStep x y s p) h with h | ⟨q, hq, hr⟩
      · have hstep : r ∈ s.out ∨ r.2 = crossing x y p := by
          unfold algStep at h
          split_ifs at h
          · simp only [AlgState.swap, List.mem_append, List.mem_singleton] at h
            exact h.imp_right fun h ↦ by rw [h]
          · simp only [AlgState.swap, List.mem_append, List.mem_singleton] at h
            exact h.imp_right fun h ↦ by rw [h]
          · exact Or.inl h
        exact hstep.imp_right fun h ↦ ⟨p, List.mem_cons_self, h⟩
      · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, hr⟩

/-- **Algorithm 1 never reports a value below every crossing point.** Each output is at least
`θ_{ij}` for some `i < j`. -/
theorem exists_crossing_le_of_mem_algorithm1 {x y : Fin n → K} {m : ℕ} {θ : K}
    (h : θ ∈ algorithm1 x y m) :
    ∃ i j : Fin n, i < j ∧ (y j - y i) / (x j - x i) ≤ θ := by
  obtain ⟨t, hmem, ht⟩ := exists_mem_of_mem_algOutput h
  rcases exists_crossing_of_mem_out x y _ _ hmem with h0 | ⟨p, hp, hpt⟩
  · simp at h0
  · refine ⟨p.1, p.2, ?_, ?_⟩
    · have := (List.mem_insertionSort _).mp hp
      simpa using (List.mem_filter.mp this).2
    · have hle : crossing x y p ≤ θ := hpt ▸ ht
      exact hle

end Algorithm

/-! ### The example -/

/-- The data of the Algorithm 1 example: `x = (1, 2, 3)`. -/
def exAlgX : Fin 3 → ℝ := ![1, 2, 3]

/-- The data of the Algorithm 1 example: `y = (0, 2, 10)`. -/
def exAlgY : Fin 3 → ℝ := ![0, 2, 10]

/-- **Algorithm 1 misses roots.** For `x = (1, 2, 3)`, `y = (0, 2, 10)` and `m = 1`, `θ = 1` is the
only root of (5.2), and Algorithm 1 does not output it: it lies below the crossing points 2, 5,
and 8, and the algorithm never reports a value below every crossing point. -/
theorem algorithm1_misses_root :
    (∀ θ, trimmedMean 1 (resid exAlgX exAlgY θ) = 0 ↔ θ = 1) ∧
      1 ∉ algorithm1 exAlgX exAlgY 1 := by
  constructor
  · intro θ
    rw [trimmedMean_three_eq_zero_iff]
    simp only [resid, exAlgX, exAlgY, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases a₁ : 0 - θ * 1 ≤ 0 <;> by_cases a₂ : 0 - θ * 1 < 0 <;>
        by_cases b₁ : 2 - θ * 2 ≤ 0 <;> by_cases b₂ : 2 - θ * 2 < 0 <;>
        by_cases c₁ : 10 - θ * 3 ≤ 0 <;> by_cases c₂ : 10 - θ * 3 < 0 <;>
        simp only [a₁, a₂, b₁, b₂, c₁, c₂, ↓reduceIte] at h1 h2 <;>
        first | omega | linarith
    · rintro rfl
      norm_num
  · intro h
    obtain ⟨i, j, hij, hle⟩ := exists_crossing_le_of_mem_algorithm1 h
    revert hle
    rw [imp_false, not_le]
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | norm_num [exAlgX, exAlgY]

private lemma filter_pairs_three :
    ((List.finRange 3 ×ˢ List.finRange 3).filter fun p ↦ p.1 < p.2) =
      [((0 : Fin 3), (1 : Fin 3)), (0, 2), (1, 2)] := by decide

/-- On the same data, Algorithm 1 outputs nothing at all. -/
theorem algorithm1_exAlg_eq_nil : algorithm1 exAlgX exAlgY 1 = [] := by
  have hp : crossingPairs exAlgX exAlgY = [(0, 1), (0, 2), (1, 2)] := by
    rw [crossingPairs, filter_pairs_three]
    simp only [List.insertionSort_cons, List.insertionSort_nil, List.orderedInsert_nil,
      List.orderedInsert_cons]
    norm_num [crossing, exAlgX, exAlgY]
  rw [algorithm1, hp, filter_mid_three]
  norm_num [algStep, AlgState.swap, algOutput, crossing, exAlgX, exAlgY, Finset.erase_eq_of_notMem]

/-- A run that does find a root: for `x = (1, 2, 3)`, `y = (0, 10, 12)` and `m = 1`, Algorithm 1
outputs the root 4, which lies in the cell `[2, 6]`. -/
theorem algorithm1_finds_root : algorithm1 exAlgX ![0, 10, 12] 1 = [4] := by
  have hp : crossingPairs exAlgX ![0, 10, 12] = [(1, 2), (0, 2), (0, 1)] := by
    rw [crossingPairs, filter_pairs_three]
    simp only [List.insertionSort_cons, List.insertionSort_nil, List.orderedInsert_nil,
      List.orderedInsert_cons]
    norm_num [crossing, exAlgX]
  rw [algorithm1, hp, filter_mid_three]
  norm_num [algStep, AlgState.swap, algOutput, crossing, exAlgX, Finset.erase_eq_of_notMem]

end ChenAu
end ExperimentLib
