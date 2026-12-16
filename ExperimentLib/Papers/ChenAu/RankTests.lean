module

public import ExperimentLib.Papers.ChenAu.Basic
public import Mathlib.Basic.Real.Sign

/-!
# Chen and Au (2022): Proposition 3, the sign and signed-rank statistics

Under Assumptions 0 and 1, `ε_i(θ*) = d_i A_i` with `d_i = Z_{i1} - Z_{i2}` (Proposition 2,
`prop2_eps_eq`). Proposition 3 of [chen2022] says that the sign statistic
`Σ_i (I(ε_i > 0) - 1/2)` and the Wilcoxon statistic `Σ_i sgn(ε_i) rank(|ε_i|)` at `θ*` have a
known law, symmetric about 0.

The Wilcoxon half holds for every `d`, with `sgn 0 = 0` and any rank rule that depends only on
the vector of `|ε_j|`. The sign half fails when some `d_i = 0` (a perfectly matched pair, which
the paper mentions on p. 9): such a pair adds `-1/2` on every assignment. It holds when every
`d_i ≠ 0`, and then the law is that of a centred Binomial(n, 1/2) whatever the `d_i`.

## Main definitions

- `effResid`: `ε(θ*)` as a function of the assignment, `d_i A_i`.
- `signStat`, `wilcoxonStat`: the two statistics of Section 4.

## Main results

- `prop3_sign_counterexample`: one pair with `d = 0`; the law is not symmetric about 0.
- `prop3_sign_law_eq`, `prop3_sign_symm`: the repaired sign statement, for `d_i ≠ 0`.
- `prop3_wilcoxon_symm`, `prop3_wilcoxon_law_eq`: the Wilcoxon statement, for every `d`.

## References

- [chen2022] A. Chen and T. C. Au, Ann. Appl. Stat. 16(1) (2022).
-/

@[expose] public section

open MeasureTheory Finset

namespace ExperimentLib
namespace ChenAu

variable {n : ℕ}

/-- The residuals at `θ*` as a function of the assignment: `ε_i(θ*) = d_i A_i`. -/
def effResid (d : Fin n → ℝ) (A : Fin n → Fin 2) : Fin n → ℝ := fun i ↦ d i * sgn2 (A i)

/-- The binomial sign statistic `Σ_i (I(ε_i > 0) - 1/2)` of Section 4. -/
noncomputable def signStat (e : Fin n → ℝ) : ℝ :=
  ∑ i, ((if 0 < e i then 1 else 0) - 1 / 2)

/-- The Wilcoxon signed-rank statistic `Σ_i sgn(ε_i) rank(|ε_i|)` of Section 4, for a rank rule
`rank` applied to the vector of absolute values (any rule for ties). -/
noncomputable def wilcoxonStat (rank : (Fin n → ℝ) → Fin n → ℝ) (e : Fin n → ℝ) : ℝ :=
  ∑ i, Real.sign (e i) * rank (fun j ↦ |e j|) i

theorem effResid_flipOn_univ (d : Fin n → ℝ) (A : Fin n → Fin 2) :
    effResid d (flipOn univ A) = -effResid d A := by
  funext i
  simp [effResid, flipOn, sgn2_rev]

/-- Flipping the pairs where `d_i < 0` turns `d_i A_i` into `|d_i| A_i`. -/
theorem effResid_flipOn_neg (d : Fin n → ℝ) (A : Fin n → Fin 2) :
    effResid d (flipOn (univ.filter fun i ↦ d i < 0) A) = fun i ↦ |d i| * sgn2 (A i) := by
  funext i
  simp only [effResid, flipOn, mem_filter, mem_univ, true_and]
  by_cases h : d i < 0
  · simp only [h, ↓reduceIte, sgn2_rev, abs_of_neg h]
    ring
  · simp only [h, ↓reduceIte, abs_of_nonneg (not_lt.mp h)]

theorem abs_effResid (d : Fin n → ℝ) (A : Fin n → Fin 2) (i : Fin n) :
    |effResid d A i| = |d i| := by
  simp [effResid, abs_mul, abs_sgn2]

/-- Pushing the design through the coordinate flip on `F` does not change it, so any statistic
has the same law as its composition with the flip. -/
theorem map_comp_flipOn (F : Finset (Fin n)) (f : (Fin n → Fin 2) → ℝ) :
    (assign n).map (fun A ↦ f (flipOn F A)) = (assign n).map f := by
  have : (fun A ↦ f (flipOn F A)) = f ∘ flipOn F := rfl
  rw [this, ← Measure.map_map (measurable_of_countable f) (measurable_of_countable _),
    map_flipOn_assign]

/-! ### The sign statistic -/

/-- **Proposition 3, sign test: counterexample.** With one pair and `d = 0` (a perfectly matched
pair), the sign statistic is `-1/2` on every assignment, so its law is not symmetric about 0. -/
theorem prop3_sign_counterexample :
    (assign 1).map (fun A ↦ -signStat (effResid (fun _ ↦ 0) A)) ≠
      (assign 1).map (fun A ↦ signStat (effResid (fun _ ↦ 0) A)) := by
  have hval : ∀ A : Fin 1 → Fin 2, signStat (effResid (fun _ ↦ 0) A) = -1 / 2 := by
    intro A
    simp [signStat, effResid]
    norm_num
  simp only [hval, Measure.map_const, measure_univ, one_smul]
  intro h
  have := congrArg (fun μ : Measure ℝ ↦ μ {-1 / 2}) h
  simp only [Measure.dirac_apply_of_mem (Set.mem_singleton _)] at this
  rw [Measure.dirac_apply' _ (measurableSet_singleton _)] at this
  norm_num at this

/-- **Proposition 3, sign test, the law.** When every `d_i ≠ 0`, the sign statistic at `θ*` has
the law of `Σ_i (I(A_i = 1) - 1/2)`, a centred Binomial(n, 1/2), whatever the `d_i`. -/
theorem prop3_sign_law_eq (d : Fin n → ℝ) (hd : ∀ i, d i ≠ 0) :
    (assign n).map (fun A ↦ signStat (effResid d A)) =
      (assign n).map (fun A ↦ ∑ i, ((if A i = 0 then 1 else 0) - 1 / 2 : ℝ)) := by
  rw [← map_comp_flipOn (univ.filter fun i ↦ d i < 0)]
  congr 1
  funext A
  rw [effResid_flipOn_neg]
  simp only [signStat]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpos : 0 < |d i| := abs_pos.mpr (hd i)
  congr 1
  rcases Fin.exists_fin_two.mp ⟨A i, rfl⟩ with h | h <;> simp [h, sgn2, hpos]

/-- **Proposition 3, sign test, symmetry.** When every `d_i ≠ 0`, the sign statistic at `θ*` is
symmetric about 0. -/
theorem prop3_sign_symm (d : Fin n → ℝ) (hd : ∀ i, d i ≠ 0) :
    (assign n).map (fun A ↦ -signStat (effResid d A)) =
      (assign n).map (fun A ↦ signStat (effResid d A)) := by
  refine map_neg_eq_of_flip fun A ↦ ?_
  rw [effResid_flipOn_univ]
  simp only [signStat, Pi.neg_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hne : effResid d A i ≠ 0 := by
    simp only [effResid]
    refine mul_ne_zero (hd i) ?_
    rcases Fin.exists_fin_two.mp ⟨A i, rfl⟩ with h | h <;> simp [h, sgn2]
  rcases hne.lt_or_gt with h | h
  · simp [h, not_lt.mpr h.le]
    norm_num
  · simp [h, not_lt.mpr (neg_nonpos.mpr h.le)]
    norm_num

/-! ### The Wilcoxon statistic -/

/-- **Proposition 3, Wilcoxon, symmetry.** For every `d` (zeros and ties allowed) and every rank
rule, the Wilcoxon statistic at `θ*` is symmetric about 0. -/
theorem prop3_wilcoxon_symm (rank : (Fin n → ℝ) → Fin n → ℝ) (d : Fin n → ℝ) :
    (assign n).map (fun A ↦ -wilcoxonStat rank (effResid d A)) =
      (assign n).map (fun A ↦ wilcoxonStat rank (effResid d A)) := by
  refine map_neg_eq_of_flip fun A ↦ ?_
  rw [effResid_flipOn_univ]
  simp only [wilcoxonStat, Pi.neg_apply, abs_neg, Real.sign_neg, neg_mul,
    Finset.sum_neg_distrib]

/-- **Proposition 3, Wilcoxon, the law.** The Wilcoxon statistic at `θ*` has the law of
`Σ_i r_i sgn|d_i| A_i`, where `r = rank |d|` are the ranks of the `|ε_i(θ*)| = |d_i|`. This
depends on `d` only through `|d|`, which the data reveal; when the `|d_i|` are nonzero and
distinct it is the standard signed-rank law. -/
theorem prop3_wilcoxon_law_eq (rank : (Fin n → ℝ) → Fin n → ℝ) (d : Fin n → ℝ) :
    (assign n).map (fun A ↦ wilcoxonStat rank (effResid d A)) =
      (assign n).map (fun A ↦
        ∑ i, rank (fun j ↦ |d j|) i * Real.sign |d i| * sgn2 (A i)) := by
  rw [← map_comp_flipOn (univ.filter fun i ↦ d i < 0)]
  congr 1
  funext A
  have habs : (fun j ↦ |effResid d (flipOn (univ.filter fun i ↦ d i < 0) A) j|) =
      fun j ↦ |d j| := funext (abs_effResid d _)
  simp only [wilcoxonStat, habs]
  rw [effResid_flipOn_neg]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases Fin.exists_fin_two.mp ⟨A i, rfl⟩ with h | h <;> simp [h, sgn2, Real.sign_neg] <;> ring

end ChenAu
end ExperimentLib
