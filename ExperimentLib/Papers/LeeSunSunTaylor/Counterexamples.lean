module

public import ExperimentLib.Statistics.Selective.Lasso
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Counterexamples to three printed statements of Lee, Sun, Sun & Taylor (2016)

* `lemma_4_1_false`: Lemma 4.1 prints the selection event as `{sign(w) = s, ‖u‖_∞ < 1}`.
  With `X = I₂`, `λ = 1` and `y = (1, 0)` the lasso selects `E = {0}`, `s = +1` (the KKT pair
  `β = 0`, `γ = (1, 0)`), yet `w = 0`. The correct event is `{sᵢwᵢ ≥ 0, ‖u‖_∞ < 1}`
  (`lassoSelects_iff`).
* `theorem_4_3_false`, `corollary_4_4_false`: Theorem 4.3 prints `{(Ê, ŝ) = (E, s)} = {Ay ≤ b}`
  and Corollary 4.4 the union of these closed polyhedra over `s`. At `y = (2, 1)` the closed
  polyhedron for `s = +1` holds, but the lasso solution is `β = (1, 0)`, `γ = (1, 1)`, whose
  equicorrelation set is `{0, 1}`. The correct event is `{A₁y ≤ b₁, A₀y < b₀}`
  (`lassoSelects_iff_polyhedron`).
* `theorem_5_3_false`: Theorem 5.3 truncates the pivot to `⋃ₛ [V⁻ₛ(z), V⁺ₛ(z)]`, dropping the
  condition `V⁰ₛ(z) ≥ 0`. Take `y ~ N(0, I₂)`, `η = e₀`, `P₁ = {y₀ ≤ 0}` and
  `P₂ = {y₀ ≥ 1, y₁ ≤ 0}`. Then `[V⁻₁, V⁺₁] = (-∞, 0]` and `[V⁻₂, V⁺₂] = [1, ∞)` for every `z`,
  while `V⁰₂(z) = -y₁`. The printed pivot `F^{(-∞,0] ∪ [1,∞)}(y₀)` is not uniform given
  `y ∈ P₁ ∪ P₂`: `P(y ∈ P₁ ∪ P₂, pivot ≤ 1/2) ≠ P(y ∈ P₁ ∪ P₂)/2`. The corrected statement is
  `union_pivot_uniform`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Matrix
open scoped ENNReal NNReal

namespace ExperimentLib
namespace LeeSunSunTaylor

open ExperimentLib.Probability ExperimentLib.Statistics.Regression
  ExperimentLib.Statistics.Selective

/-! ### The lasso examples: `X = I₂`, `λ = 1`, `E = {0}`, `s = +1` -/

/-- The design `X = I₂`. -/
def exX : Matrix (Fin 2) (Fin 2) ℝ := 1

/-- The model `E = {0}`. -/
def exE : Finset (Fin 2) := {0}

/-- The sign vector `s = +1`. -/
def exS : exE → ℝ := fun _ ↦ 1

theorem exE_val (i : exE) : (i : Fin 2) = 0 := Finset.mem_singleton.1 i.2

theorem exN_val (k : {i // i ∉ exE}) : (k : Fin 2) = 1 := by
  have := k.2
  simp only [exE, Finset.mem_singleton] at this
  omega

theorem exGram : activeGram exX exE = 1 := by
  ext i j
  have hij : i = j := Subtype.ext ((exE_val i).trans (exE_val j).symm)
  subst hij
  unfold activeGram
  rw [Matrix.mul_apply]
  simp [activeCols, exX, Fin.sum_univ_two]
  rw [exE_val i]; simp

theorem exGram_det : IsUnit (activeGram exX exE).det := by
  rw [exGram, det_one]; exact isUnit_one

theorem exW (y : Fin 2 → ℝ) (i : exE) : lassoW exX exE 1 exS y i = y 0 - 1 := by
  rw [lassoW, exGram, inv_one, one_mulVec]
  simp [mulVec, dotProduct, activeCols, exX, Fin.sum_univ_two, exE_val i, exS]
  rw [exE_val i]; simp

theorem exU (y : Fin 2 → ℝ) (k : {i // i ∉ exE}) : lassoU exX exE 1 exS y k = y 1 := by
  have hE : ∀ a : exE, (a : Fin 2) = 0 := exE_val
  simp only [lassoU, inv_one, one_smul]
  simp [mulVec, dotProduct, inactiveCols, activeCols, exX, Fin.sum_univ_two, hE]
  rw [exN_val k]; simp

theorem abs_exS (i : exE) : |exS i| = 1 := by simp [exS]

/-- **Lemma 4.1 of [leesunsuntaylor2016] is false as printed.** The lasso selects `E = {0}` with
sign `+1` at `y = (1, 0)`, but `s₀w₀ = 0`, so `sign(w) ≠ s`. -/
theorem lemma_4_1_false :
    ¬ ∀ y : Fin 2 → ℝ, LassoSelects exX 1 y exE exS ↔
      (∀ i, 0 < exS i * lassoW exX exE 1 exS y i) ∧ ∀ k, |lassoU exX exE 1 exS y k| < 1 := by
  intro h
  have hsel : LassoSelects exX 1 ![1, 0] exE exS := by
    rw [lassoSelects_iff exX exE one_pos exGram_det abs_exS]
    refine ⟨fun i ↦ ?_, fun k ↦ ?_⟩ <;> simp [exW, exU, exS]
  have := ((h _).1 hsel).1 ⟨0, by simp [exE]⟩
  simp [exW, exS] at this

/-- At `y = (2, 1)` the closed polyhedron `{Ay ≤ b}` for `E = {0}`, `s = +1` holds. -/
theorem exPoly : ∀ j, (lassoA exX exE 1 exS *ᵥ ![2, 1]) j ≤ lassoB exX exE 1 exS j := by
  rintro ((k | k) | i)
  · have := lassoA0_inl exX exE 1 one_ne_zero exS ![2, 1] k
    rw [exU] at this
    simp only [lassoA, lassoB, fromRows_mulVec, Sum.elim_inl]
    simp at this
    linarith
  · have := lassoA0_inr exX exE 1 one_ne_zero exS ![2, 1] k
    rw [exU] at this
    simp only [lassoA, lassoB, fromRows_mulVec, Sum.elim_inl]
    simp at this
    linarith
  · have := mul_lassoW_eq exX exE 1 exS ![2, 1] i
    rw [exW] at this
    simp only [lassoA, lassoB, fromRows_mulVec, Sum.elim_inr]
    simp [exS] at this
    linarith

/-- At `y = (2, 1)` the lasso does not select `E = {0}`: every KKT pair has `γ = (1, 1)`, so the
equicorrelation set is `{0, 1}`. -/
theorem not_exModel : ¬ LassoModel exX 1 ![2, 1] exE := by
  rintro ⟨β, γ, hkkt, hE⟩
  -- The KKT pair `β₀ = (1, 0)`, `γ₀ = (1, 1)`.
  have h₀ : IsLassoKKT exX 1 ![2, 1] ![1, 0] ![1, 1] := by
    refine ⟨?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · ext i; fin_cases i <;> norm_num [exX]
    · fin_cases i <;> simp
    · fin_cases i <;> simp
  have hγ := IsLassoKKT.subgrad_eq one_pos hkkt h₀
  have := (hE 1).1 (by rw [hγ]; simp)
  simp [exE] at this

/-- **Theorem 4.3 of [leesunsuntaylor2016] is false as printed.** At `y = (2, 1)` the closed
polyhedron `{Ay ≤ b}` holds but the lasso does not select `E = {0}` (its equicorrelation set
is `{0, 1}`). -/
theorem theorem_4_3_false :
    ¬ ∀ y : Fin 2 → ℝ, LassoSelects exX 1 y exE exS ↔
      ∀ j, (lassoA exX exE 1 exS *ᵥ y) j ≤ lassoB exX exE 1 exS j := by
  intro h
  obtain ⟨β, γ, hkkt, hE, -⟩ := (h _).2 exPoly
  exact not_exModel ⟨β, γ, hkkt, hE⟩

/-- **Corollary 4.4 of [leesunsuntaylor2016] is false as printed.** The printed
`{Ê = E} = ⋃ₛ {A(E, s)y ≤ b(E, s)}` with closed polyhedra fails at `y = (2, 1)` for the same
reason as Theorem 4.3: the polyhedron for `s = +1` contains `y`, but `Ê ≠ {0}`. -/
theorem corollary_4_4_false :
    ¬ ∀ y : Fin 2 → ℝ, LassoModel exX 1 y exE ↔
      ∃ s : exE → ℝ, (∀ i, |s i| = 1) ∧ ∀ j, (lassoA exX exE 1 s *ᵥ y) j ≤ lassoB exX exE 1 s j :=
  fun h ↦ not_exModel ((h _).2 ⟨exS, abs_exS, exPoly⟩)

/-! ### Theorem 5.3: the printed union pivot -/

/-- The standard normal law on `ℝ`. -/
noncomputable abbrev stdNormal : Measure ℝ := gaussianReal 0 1

/-- The selection region `P₁ ∪ P₂ = {y₀ ≤ 0} ∪ {y₀ ≥ 1, y₁ ≤ 0}`. -/
def exUnion : Set (ℝ × ℝ) := {p | p.1 ≤ 0} ∪ {p | 1 ≤ p.1 ∧ p.2 ≤ 0}

/-- The printed truncation set `⋃ₛ [V⁻ₛ, V⁺ₛ] = (-∞, 0] ∪ [1, ∞)`, which ignores `V⁰₂ = -y₁`. -/
def exTrunc : Set ℝ := Iic 0 ∪ Ici 1

private theorem stdNormal_Ioi_zero_eq : stdNormal (Ioi 0) = stdNormal (Iio 0) := by
  have h := gaussianReal_map_neg (μ := 0) (v := 1)
  rw [neg_zero] at h
  show gaussianReal 0 1 (Ioi 0) = gaussianReal 0 1 (Iio 0)
  conv_rhs => rw [← h]
  rw [Measure.map_apply (by fun_prop) measurableSet_Iio]
  congr 1
  ext x; simp

private theorem stdNormal_pos {a b : ℝ} (hab : a < b) : 0 < stdNormal (Ioo a b) := by
  have hac := gaussianReal_absolutelyContinuous' 0 (v := 1) one_ne_zero
  refine pos_iff_ne_zero.2 fun h ↦ ?_
  have := hac h
  simp [Real.volume_Ioo] at this
  linarith

private theorem stdNormal_Ici_one_lt : stdNormal (Ici 1) < stdNormal (Iic 0) := by
  have h1 : stdNormal (Ioi 0) = stdNormal (Ioo 0 1) + stdNormal (Ici 1) := by
    rw [← measure_union _ measurableSet_Ici]
    · congr 1; ext x; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
      constructor
      · intro hx; by_cases h : x < 1 <;> [left; right] <;> [exact ⟨hx, h⟩; linarith]
      · rintro (⟨hx, -⟩ | hx) <;> linarith
    · exact disjoint_left.2 fun x hx hx' ↦ by simp only [mem_Ioo, mem_Ici] at hx hx'; linarith
  have h2 : stdNormal (Iio 0) ≤ stdNormal (Iic 0) := measure_mono Iio_subset_Iic_self
  have hpos := stdNormal_pos (zero_lt_one' ℝ)
  have hfin : stdNormal (Ici 1) ≠ ∞ := measure_ne_top _ _
  calc stdNormal (Ici 1) < stdNormal (Ioo 0 1) + stdNormal (Ici 1) := by
        rw [add_comm]; exact ENNReal.lt_add_right hfin hpos.ne'
    _ = stdNormal (Ioi 0) := h1.symm
    _ = stdNormal (Iio 0) := stdNormal_Ioi_zero_eq
    _ ≤ stdNormal (Iic 0) := h2

/-- On the printed truncation set, the printed pivot is at most `1/2` only on `y₀ ≤ 0`. -/
private theorem le_zero_of_truncCdf_le {x : ℝ} (hx : x ∈ exTrunc)
    (h : truncCdf stdNormal exTrunc x ≤ 1 / 2) : x ≤ 0 := by
  rcases hx with hx | hx
  · exact hx
  exfalso
  have hx1 : (1 : ℝ) ≤ x := hx
  set a := stdNormal.real (Iic 0)
  set q := stdNormal.real (Ici 1)
  have hT : stdNormal.real exTrunc = a + q := by
    rw [exTrunc, measureReal_union _ measurableSet_Ici]
    exact disjoint_left.2 fun y hy hy' ↦ by simp only [mem_Iic, mem_Ici] at hy hy'; linarith
  have haq : q < a := by
    simp only [a, q, Measure.real]
    exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _)).2
      stdNormal_Ici_one_lt
  have hq : 0 ≤ q := measureReal_nonneg
  have hnum : a ≤ stdNormal.real (exTrunc ∩ Iic x) :=
    measureReal_mono (fun y hy ↦ ⟨Or.inl hy, by simp only [mem_Iic] at hy ⊢; linarith⟩)
  rw [truncCdf, hT, div_le_iff₀ (by linarith)] at h
  linarith

/-- **Theorem 5.3 of [leesunsuntaylor2016] is false as printed.** With `y ~ N(0, I₂)`, the
pivot truncated to `(-∞, 0] ∪ [1, ∞)` satisfies
`P(y ∈ P₁ ∪ P₂, pivot ≤ 1/2) ≠ (1/2) P(y ∈ P₁ ∪ P₂)`, so it is not uniform given the union. -/
theorem theorem_5_3_false :
    (stdNormal.prod stdNormal) {p | p ∈ exUnion ∧ truncCdf stdNormal exTrunc p.1 ≤ 1 / 2} ≠
      ENNReal.ofReal (1 / 2) * (stdNormal.prod stdNormal) exUnion := by
  have hT : MeasurableSet exTrunc := measurableSet_Iic.union measurableSet_Ici
  have : NullSingletonClass stdNormal := nullSingletonClass_gaussianReal one_ne_zero
  -- The event is a cylinder `{y₀ ∈ T', pivot ≤ 1/2} × ℝ`.
  have hset : {p : ℝ × ℝ | p ∈ exUnion ∧ truncCdf stdNormal exTrunc p.1 ≤ 1 / 2} =
      {x | x ∈ exTrunc ∧ truncCdf stdNormal exTrunc x ≤ 1 / 2} ×ˢ univ := by
    ext ⟨x, z⟩
    simp only [exUnion, mem_ofPred_eq, mem_union, mem_prod, mem_univ, and_true]
    constructor
    · rintro ⟨hU, h⟩
      refine ⟨?_, h⟩
      rcases hU with hU | hU
      · exact Or.inl hU
      · exact Or.inr hU.1
    · rintro ⟨hx, h⟩
      exact ⟨Or.inl (le_zero_of_truncCdf_le hx h), h⟩
  have hU : exUnion = Iic 0 ×ˢ univ ∪ Ici 1 ×ˢ Iic 0 := by
    ext ⟨x, z⟩; simp [exUnion]
  have hdisj : Disjoint (Iic (0 : ℝ) ×ˢ (univ : Set ℝ)) (Ici 1 ×ˢ Iic 0) :=
    disjoint_left.2 fun p hp hp' ↦ by
      simp only [mem_prod, mem_Iic, mem_Ici] at hp hp'; linarith [hp.1, hp'.1]
  set a := stdNormal (Iic 0)
  set q := stdNormal (Ici 1)
  have hPU : (stdNormal.prod stdNormal) exUnion = a + q * a := by
    rw [hU, measure_union hdisj (measurableSet_Ici.prod measurableSet_Iic), Measure.prod_prod,
      Measure.prod_prod, measure_univ, mul_one]
  have hPT : stdNormal exTrunc = a + q := by
    rw [exTrunc, measure_union _ measurableSet_Ici]
    exact disjoint_left.2 fun y hy hy' ↦ by simp only [mem_Iic, mem_Ici] at hy hy'; linarith
  rw [hset, Measure.prod_prod, measure_univ, mul_one,
    measure_truncCdf_le stdNormal hT (by norm_num) (by norm_num), hPT, hPU]
  -- `(a + q)/2 = (a + q a)/2` would force `q (1 - a) = 0`.
  intro h
  have ha1 : a < 1 := by
    have : a + stdNormal (Ioi 0) = 1 := by
      rw [← measure_union (disjoint_left.2 fun x hx hx' ↦ by
        simp only [mem_Iic, mem_Ioi] at hx hx'; linarith) measurableSet_Ioi, Iic_union_Ioi,
        measure_univ]
    have hpos : 0 < stdNormal (Ioi 0) :=
      (stdNormal_pos (zero_lt_one' ℝ)).trans_le (measure_mono Ioo_subset_Ioi_self)
    rw [← this]
    exact ENNReal.lt_add_right (measure_ne_top _ _) hpos.ne'
  have hq : 0 < q := (stdNormal_pos (by norm_num : (1 : ℝ) < 2)).trans_le
    (measure_mono fun x hx ↦ le_of_lt hx.1)
  have hfa : a ≠ ∞ := measure_ne_top _ _
  have hfq : q ≠ ∞ := measure_ne_top _ _
  have h2 : (ENNReal.ofReal (1 / 2)) ≠ 0 := by simp
  have h' := (ENNReal.mul_right_inj h2 ENNReal.ofReal_ne_top).1 h
  have h'' := (ENNReal.add_right_inj hfa).1 h'
  -- `q = q a` with `0 < q < ∞` forces `a = 1`.
  have h3 : q * 1 = q * a := by rw [mul_one]; exact h''
  have : a = 1 := ((ENNReal.mul_right_inj hq.ne' hfq).1 h3).symm
  exact ha1.ne this

end LeeSunSunTaylor
end ExperimentLib
