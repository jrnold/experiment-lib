module

public import ExperimentLib.Statistics.Sequential.GroupSequential.Boundary
public import ExperimentLib.Statistics.Sequential.GroupSequential.Law

/-!
# O'Brien and Fleming (1979): the multiple testing procedure

O'Brien and Fleming [obrienfleming1979] test at most `N` times and reject at test `n` when
`(n / N) χ²(n) ≥ P(N, α)`, where `χ²(n) = Z_n²` is the Pearson statistic on all data so far. In
the normal approximation `Z_n = (U₁ + ⋯ + U_n) / √n` with `U_i` independent standard normals,
which is `Z` at equally spaced information times.

## Main results

* `obf_rule_iff`: `(n / N) Z_n² ≥ P` if and only if `|Z_n| ≥ √P √(N / n)`, the boundary shape
  of `obrienFlemingConstant`; `obf_rule_iff_partialSum`: if and only if `|B(n / N)| ≥ √P`.
* `T_eq`: `T_n = (U₁ + ⋯ + U_n)² / N` is `B(n / N)²`, so `max T_n` is `max B(n / N)²`.
* `max_T_eq_max_brownian`: `max T_n` has the law of `max W(n / N)²` for Brownian motion `W`.
* `obf_size`, `obf_unique`, `obf_pos`: the critical value with size `α` exists and is unique.
* `obf_nominal_le`: the final-look nominal level is at most `α`. This gives `P(N, α) ≥ χ²_{1,1-α}`;
  that last step is not stated in Lean.

## References

* [obrienfleming1979]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal
open ExperimentLib.Statistics.Sequential.GroupSequential

namespace ExperimentLib.OBrienFleming1979

variable {N : ℕ} {α : ℝ}

/-- The rejection rule `(n / N) Z_n² ≥ P` (looks numbered from `0`, so `n = k + 1`) is the
boundary `√P · √(N / n)` on `|Z_n|`. -/
theorem obf_rule_iff (k : Fin N) {P : ℝ} (hP : 0 ≤ P) (z : ℝ) :
    P ≤ ((k : ℝ) + 1) / N * z ^ 2 ↔ √P * obfShape N k ≤ |z| := by
  rw [obfShape_le_iff_sq k (Real.sqrt_nonneg P), Real.sq_sqrt hP]

/-- The same rule is the flat boundary `√P` for the partial sum `B(n / N)`. -/
theorem obf_rule_iff_partialSum (k : Fin N) {P : ℝ} (hP : 0 ≤ P) (ω : ℕ → ℝ) :
    P ≤ ((k : ℝ) + 1) / N * zStat (equalTimes N) k ω ^ 2 ↔
      √P ≤ |partialSum (equalTimes N) k ω| := by
  rw [obf_rule_iff k hP, obfShape_le_iff]

/-- `T_n = (U₁ + ⋯ + U_n)² / N` is the square of the partial sum `B(n / N)`. -/
theorem T_eq (k : ℕ) (ω : ℕ → ℝ) :
    (∑ i ∈ range (k + 1), ω i) ^ 2 / N = partialSum (equalTimes N) k ω ^ 2 := by
  rw [partialSum_equalTimes, div_pow, Real.sq_sqrt (Nat.cast_nonneg N)]

/-- **`max T_n` has the law of `max W(n / N)²`**, for `W` any process with the finite-dimensional
laws of Brownian motion, where `T_n = (U₁ + ⋯ + U_n)² / N` and the `U_i` are independent standard
normals. -/
theorem max_T_eq_max_brownian [NeZero N] {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) :
    stdNormalSeq.map (fun ω : ℕ → ℝ => univ.sup' univ_nonempty fun k : Fin N =>
        ((∑ i ∈ range ((k : ℕ) + 1), ω i) ^ 2 / N : ℝ)) =
      P.map (fun x => univ.sup' univ_nonempty fun k : Fin N =>
        W ((((k : ℕ) + 1 : ℕ) : ℝ≥0) / N) x ^ 2) := by
  have hN : 0 < N := Nat.pos_of_neZero N
  set G : (ℕ → ℝ) → ℝ := fun b => univ.sup' univ_nonempty fun k : Fin N => b k ^ 2
  have hG : Measurable G := by
    have h : Continuous G := Continuous.finset_sup'_apply univ_nonempty fun k _ => by fun_prop
    exact h.measurable
  have hS : Measurable fun (ω : ℕ → ℝ) (k : ℕ) => partialSum (equalTimes N) k ω :=
    Measurable.of_eval fun k => (continuous_partialSum _ k).measurable
  have hWm : AEMeasurable (fun x k => W (equalTimes N k).toNNReal x) P :=
    AEMeasurable.of_eval fun k => hW.aemeasurable _
  have ht : ∀ k : ℕ, (equalTimes N k).toNNReal = (((k + 1 : ℕ) : ℝ≥0) / N) := fun k => by
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (pos_of_isInfoTimes (isInfoTimes_equalTimes hN) k).le, equalTimes]
    push_cast
    rfl
  have h1 : (fun ω : ℕ → ℝ => univ.sup' univ_nonempty fun k : Fin N =>
      ((∑ i ∈ range ((k : ℕ) + 1), ω i) ^ 2 / N : ℝ)) =
      G ∘ fun ω k => partialSum (equalTimes N) k ω := by
    funext ω
    simp only [G, Function.comp_apply, T_eq]
  have h2 : (fun x => univ.sup' univ_nonempty fun k : Fin N =>
      W ((((k : ℕ) + 1 : ℕ) : ℝ≥0) / N) x ^ 2) =
      G ∘ fun x k => W (equalTimes N k).toNNReal x := by
    funext x
    simp only [G, Function.comp_apply, ht]
  rw [h1, h2, ← Measure.map_map hG hS,
    ← AEMeasurable.map_map_of_aemeasurable hG.aemeasurable hWm,
    map_brownian_eq hW (isInfoTimes_equalTimes hN)]

/-- O'Brien and Fleming's constant `√P(N, α)` has size `α`. -/
theorem obf_size (hN : 0 < N) (hα0 : 0 < α) (hα1 : α < 1) :
    crossingProb (equalTimes N) N (obfShape N) (obrienFlemingConstant N α) = α :=
  haveI : NeZero N := ⟨hN.ne'⟩
  crossingProb_boundaryConstant (isInfoTimes_equalTimes hN) obfShape_pos hα0 hα1

theorem obf_unique (hN : 0 < N) (hα0 : 0 < α) (hα1 : α < 1) {c : ℝ}
    (hc : crossingProb (equalTimes N) N (obfShape N) c = α) : c = obrienFlemingConstant N α :=
  haveI : NeZero N := ⟨hN.ne'⟩
  boundaryConstant_unique (isInfoTimes_equalTimes hN) obfShape_pos hα0 hα1 hc

theorem obf_pos (hN : 0 < N) (hα0 : 0 < α) (hα1 : α < 1) : 0 < obrienFlemingConstant N α :=
  haveI : NeZero N := ⟨hN.ne'⟩
  boundaryConstant_pos (isInfoTimes_equalTimes hN) obfShape_pos hα0 hα1

/-- The size is strictly decreasing in the constant on `[0, ∞)`. -/
theorem obf_strictAntiOn (hN : 0 < N) :
    StrictAntiOn (crossingProb (equalTimes N) N (obfShape N)) (Set.Ici 0) :=
  haveI : NeZero N := ⟨hN.ne'⟩
  crossingProb_strictAntiOn (isInfoTimes_equalTimes hN) obfShape_pos

/-- The final test alone rejects with probability `P(|N(0, 1)| ≥ √P(N, α))`, which is at most `α`.
By monotonicity of the normal tail (not a Lean step) this gives `P(N, α) ≥ χ²_{1, 1-α}`. -/
theorem obf_nominal_le (hN : 0 < N) (hα0 : 0 < α) (hα1 : α < 1) :
    nominalLevel (obrienFlemingConstant N α) ≤ α :=
  nominalLevel_obrienFlemingConstant_le hN hα0 hα1

end ExperimentLib.OBrienFleming1979
