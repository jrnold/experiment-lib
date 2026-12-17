/-
M13b: the square-grid geometry of Leung (2022), Section 2.2 and Appendix A.

Units are points of `ℝ × ℝ`, whose `dist` is Mathlib's sup metric `max |x₁−y₁| |x₂−y₂|`, as in
the paper. Clusters are the half-open squares of side `2r` of a grid aligned with the origin
(the paper's partition of `Q(0, Rₙ)` into `mₙ` equal squares is such a grid, since `Rₙ` is a
multiple of `2rₙ`). Results:

* `card_cells_near_le_four` (Remark 3): a `κ`-neighborhood with `κ < r` meets at most 4
  clusters, so `p₁ᵢ ≥ p⁴` and `p₀ᵢ ≥ (1−p)⁴`.
* `card_cells_dep_le_sixteen` (proof of Theorem 1): the units whose `κ`-neighborhoods meet one
  of those clusters lie in at most 16 clusters.
* `dist_lt_of_dep` (proof of Theorem 3): dependent units are within `2κ + 2r = 3r`.
* `dep_dist_counterexample`: the upper kernel `1{ρ ≤ 2r + κ}` in eq. (A.1) of Section 7 is
  wrong; dependent units can be farther apart than `2r + κ`.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Int.ConditionallyCompleteOrder
public import Mathlib.Data.Int.Interval
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions

@[expose] public section

open scoped BigOperators
open Finset

namespace ExperimentLib.Leung

/-- The [grid cell](goal) of side `2r` containing [a point](hyp:x). -/
noncomputable def cell (r : ℝ) (x : ℝ × ℝ) : ℤ × ℤ := (⌊x.1 / (2 * r)⌋, ⌊x.2 / (2 * r)⌋)

/-- Two reals in the same cell of width `w` are less than `w` apart. -/
lemma abs_sub_lt_of_floor_eq {w a b : ℝ} (hw : 0 < w) (h : ⌊a / w⌋ = ⌊b / w⌋) :
    |a - b| < w := by
  have ha := Int.floor_le (a / w); have ha' := Int.lt_floor_add_one (a / w)
  have hb := Int.floor_le (b / w); have hb' := Int.lt_floor_add_one (b / w)
  rw [h] at ha ha'
  have h1 : a / w - b / w < 1 := by linarith
  have h2 : b / w - a / w < 1 := by linarith
  rw [abs_lt]; constructor
  · have := (div_lt_one hw).mp (by rw [sub_div]; linarith : (b - a) / w < 1); linarith
  · exact (div_lt_one hw).mp (by rw [sub_div]; linarith)

/-- Points in the same cell are less than `2r` apart (the cell's sup-metric diameter). -/
theorem dist_lt_of_cell_eq {r : ℝ} (hr : 0 < r) {x y : ℝ × ℝ} (h : cell r x = cell r y) :
    dist x y < 2 * r := by
  simp only [cell, Prod.mk.injEq] at h
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff]
  exact ⟨abs_sub_lt_of_floor_eq (by positivity) h.1, abs_sub_lt_of_floor_eq (by positivity) h.2⟩

/-- A real within `κ < w/2` of `c` has floor-cell index `⌊(c−κ)/w⌋` or `⌊(c−κ)/w⌋ + 1`. -/
lemma floor_mem_pair {w κ c y : ℝ} (hw : 0 < w) (hκ : 2 * κ < w) (hy : |y - c| ≤ κ) :
    ⌊y / w⌋ = ⌊(c - κ) / w⌋ ∨ ⌊y / w⌋ = ⌊(c - κ) / w⌋ + 1 := by
  have hlo : ⌊(c - κ) / w⌋ ≤ ⌊y / w⌋ :=
    Int.floor_le_floor (div_le_div_of_nonneg_right (by linarith [(abs_le.mp hy).1]) hw.le)
  have hhi : ⌊y / w⌋ ≤ ⌊(c - κ) / w⌋ + 1 := by
    rw [Int.floor_le_iff]  -- ⌊y/w⌋ < a + 2
    have h1 : y / w < (c - κ) / w + 1 := by
      rw [div_add_one hw.ne', div_lt_div_iff_of_pos_right hw]; linarith [(abs_le.mp hy).2]
    have h2 := Int.lt_floor_add_one ((c - κ) / w)
    push_cast; linarith
  omega

/-- **Remark 3.** If [`κ < r`](hyp:hκ), the units within `κ` of [a point `x`](hyp:x) lie in at
most 4 cells of side `2r`. Hence exposure probabilities are at least `p⁴` and `(1−p)⁴`. -/
theorem card_cells_near_le_four {r κ : ℝ} (hr : 0 < r) (hκ : κ < r) (x : ℝ × ℝ)
    (P : Finset (ℝ × ℝ)) (hP : ∀ y ∈ P, dist x y ≤ κ) :
    (P.image (cell r)).card ≤ 4 := by
  set a := ⌊(x.1 - κ) / (2 * r)⌋
  set b := ⌊(x.2 - κ) / (2 * r)⌋
  have hsub : P.image (cell r) ⊆ ({a, a + 1} : Finset ℤ) ×ˢ ({b, b + 1} : Finset ℤ) := by
    intro k hk
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hk
    have hd := hP y hy
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff] at hd
    have h1 := floor_mem_pair (w := 2 * r) (by positivity) (by linarith)
      (by rw [abs_sub_comm]; exact hd.1 : |y.1 - x.1| ≤ κ)
    have h2 := floor_mem_pair (w := 2 * r) (by positivity) (by linarith)
      (by rw [abs_sub_comm]; exact hd.2 : |y.2 - x.2| ≤ κ)
    simp only [cell, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨h1, h2⟩
  refine (Finset.card_le_card hsub).trans ?_
  rw [Finset.card_product]
  exact Nat.mul_le_mul (Finset.card_le_two) (Finset.card_le_two)

/-- **The 16-cluster bound.** If [`κ < r`](hyp:hκ) and [`j` is within `κ` of a point `y` whose
cell is within `κ`-reach of `x`](hyp:hy,hjy) — i.e. `j ∈ Λᵢ` — then `j`'s cell is one of 16
cells determined by `x`. -/
theorem cell_dep_mem {r κ : ℝ} (hr : 0 < r) (hκ : κ < r) (x y y' j : ℝ × ℝ)
    (hy : dist x y ≤ κ) (hcell : cell r y = cell r y') (hjy : dist j y' ≤ κ) :
    let a := ⌊(x.1 - κ) / (2 * r)⌋
    let b := ⌊(x.2 - κ) / (2 * r)⌋
    cell r j ∈ (Finset.Icc (a - 1) (a + 2)) ×ˢ (Finset.Icc (b - 1) (b + 2)) := by
  intro a b
  have hw : (0 : ℝ) < 2 * r := by positivity
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff] at hy hjy
  simp only [cell, Prod.mk.injEq] at hcell
  have hy1 := floor_mem_pair (w := 2 * r) hw (by linarith)
    (by rw [abs_sub_comm]; exact hy.1 : |y.1 - x.1| ≤ κ)
  have hy2 := floor_mem_pair (w := 2 * r) hw (by linarith)
    (by rw [abs_sub_comm]; exact hy.2 : |y.2 - x.2| ≤ κ)
  -- j's coordinate is within κ < 2r of y', so its floor index is within 1 of y''s.
  have near : ∀ {u v : ℝ}, |u - v| ≤ κ → ⌊v / (2 * r)⌋ - 1 ≤ ⌊u / (2 * r)⌋ ∧
      ⌊u / (2 * r)⌋ ≤ ⌊v / (2 * r)⌋ + 1 := by
    intro u v huv
    have := floor_mem_pair (w := 2 * r) hw (by linarith) huv
    have h1 : ⌊(v - κ) / (2 * r)⌋ ≥ ⌊v / (2 * r)⌋ - 1 := by
      have : (v - κ) / (2 * r) ≥ v / (2 * r) - 1 := by
        rw [sub_div, ge_iff_le, sub_le_sub_iff_left, div_le_one hw]; linarith
      have := Int.floor_le_floor this
      have e : ⌊v / (2 * r) - 1⌋ = ⌊v / (2 * r)⌋ - 1 := by
        rw [Int.floor_sub_one]
      omega
    have h2 : ⌊(v - κ) / (2 * r)⌋ ≤ ⌊v / (2 * r)⌋ :=
      Int.floor_le_floor (div_le_div_of_nonneg_right (by linarith [abs_nonneg (u - v)]) hw.le)
    omega
  have hj1 := near hjy.1
  have hj2 := near hjy.2
  rw [← hcell.1] at hj1; rw [← hcell.2] at hj2
  simp only [cell, Finset.mem_product, Finset.mem_Icc]
  omega

theorem card_cells_dep_le_sixteen (r κ : ℝ) (x : ℝ × ℝ) :
    ((Finset.Icc (⌊(x.1 - κ) / (2 * r)⌋ - 1) (⌊(x.1 - κ) / (2 * r)⌋ + 2)) ×ˢ
      (Finset.Icc (⌊(x.2 - κ) / (2 * r)⌋ - 1) (⌊(x.2 - κ) / (2 * r)⌋ + 2))).card = 16 := by
  rw [Finset.card_product, Int.card_Icc, Int.card_Icc]
  have h : ∀ e : ℤ, (e + 2 + 1 - (e - 1)).toNat = 4 := fun e => by omega
  rw [h, h]

/-- **Dependent units are within `3r`** (as used in the proof of Theorem 3): if [`i` and `j` are
within `κ` of points of a common cell](hyp:hi,hj,hcell), then `ρ(i, j) < 2κ + 2r`. -/
theorem dist_lt_of_dep {r κ : ℝ} (hr : 0 < r) (i j y y' : ℝ × ℝ) (hi : dist i y ≤ κ)
    (hj : dist j y' ≤ κ) (hcell : cell r y = cell r y') :
    dist i j < 2 * κ + 2 * r := by
  have := dist_lt_of_cell_eq hr hcell
  calc dist i j ≤ dist i y + dist y y' + dist y' j := dist_triangle4 _ _ _ _
    _ < κ + 2 * r + κ := by rw [dist_comm y' j]; linarith
    _ = _ := by ring

/-- **Eq. (A.1) of Section 7 is wrong.** With `r = 4` and `κ = r/2 = 2`, the units
`i = (−1.5, 4)` and `j = (9.5, 4)` are within `κ` of the points `(0.1, 4)` and `(7.9, 4)` of the
cell `[0, 8)²`, so `A_ij = 1`, yet `ρ(i, j) = 11 > 2r + κ = 10`. The correct bandwidth is
`2r + 2κ = 3r` (`dist_lt_of_dep`). -/
theorem dep_dist_counterexample :
    let r : ℝ := 4
    let κ : ℝ := 2
    let i : ℝ × ℝ := (-1.5, 4)
    let j : ℝ × ℝ := (9.5, 4)
    let y : ℝ × ℝ := (0.1, 4)
    let y' : ℝ × ℝ := (7.9, 4)
    dist i y ≤ κ ∧ dist j y' ≤ κ ∧ cell r y = cell r y' ∧ 2 * r + κ < dist i j := by
  intro r κ i j y y'
  simp only [Prod.dist_eq, Real.dist_eq, cell, r, κ, i, j, y, y', Prod.mk.injEq]
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · norm_num [abs_of_neg, abs_of_nonneg]
  · norm_num [abs_of_neg, abs_of_nonneg]
  · rw [show (0.1 : ℝ) / (2 * 4) = 1 / 80 by norm_num, show (7.9 : ℝ) / (2 * 4) = 79 / 80 by
    norm_num]
    rw [Int.floor_eq_zero_iff.mpr (by norm_num), Int.floor_eq_zero_iff.mpr (by norm_num)]
  · trivial
  · norm_num [abs_of_neg, abs_of_nonneg]

end ExperimentLib.Leung
