/-
Packing bounds for minimally separated points in `ℝ²` with the sup metric.

Leung (2022, "Rate-optimal cluster-randomized designs for spatial interference",
Assumption 2) places units in `ℝ²` with the sup metric and assumes they are minimally
separated: `ρ(i, j) ≥ ρ₀ > 0` for distinct units. The rate proofs repeatedly use
Lemma A.1 of Jenish & Prucha (2009): a ball of radius `r` holds `O(r²)` units and a
unit-width annulus of radius `a` holds `O(a + 1)` units, with constants depending only on
`ρ₀`. This file proves both with explicit constants.

Points are elements of `ℝ × ℝ`, whose Mathlib `dist` is already the sup metric
`max |x₁ - y₁| |x₂ - y₂|`. The proofs are a pigeonhole argument: each point goes to its
grid cell of side `ρ₀`, and two distinct separated points cannot share a cell.
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Constructions

@[expose] public section

open Finset

namespace ExperimentLib.Deps

/-- A finite set of points in `ℝ²` is `ρ₀`-separated if distinct points are at sup
distance at least `ρ₀` (Leung 2022, Assumption 2). -/
def IsSeparated (ρ₀ : ℝ) (S : Finset (ℝ × ℝ)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ρ₀ ≤ dist x y

/-- Subsets of separated sets are separated. -/
lemma IsSeparated.mono {ρ₀ : ℝ} {S T : Finset (ℝ × ℝ)} (h : IsSeparated ρ₀ S)
    (hTS : T ⊆ S) : IsSeparated ρ₀ T :=
  fun x hx y hy hxy => h x (hTS hx) y (hTS hy) hxy

/-- Two nonnegative reals with the same natural floor differ by less than one. -/
lemma abs_sub_lt_one_of_floor_eq {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : ⌊u⌋₊ = ⌊v⌋₊) : |u - v| < 1 := by
  have h1 := Nat.floor_le hu
  have h2 := Nat.floor_le hv
  have h3 := Nat.lt_floor_add_one u
  have h4 := Nat.lt_floor_add_one v
  rw [h] at h1 h3
  rw [abs_sub_lt_iff]; constructor <;> linarith

/-- Two coordinates `≥ a` in the same grid cell of side `ρ₀` are less than `ρ₀` apart. -/
lemma dist_lt_of_floor_eq {ρ₀ a s t : ℝ} (hρ : 0 < ρ₀) (hs : a ≤ s) (ht : a ≤ t)
    (h : ⌊(s - a) / ρ₀⌋₊ = ⌊(t - a) / ρ₀⌋₊) : dist s t < ρ₀ := by
  have := abs_sub_lt_one_of_floor_eq (div_nonneg (sub_nonneg.2 hs) hρ.le)
    (div_nonneg (sub_nonneg.2 ht) hρ.le) h
  rw [← sub_div, abs_div, abs_of_pos hρ, div_lt_one hρ] at this
  rwa [Real.dist_eq, show s - t = s - a - (t - a) by ring]

/-- **Rectangle packing bound.** A `ρ₀`-separated set inside the closed axis-parallel
rectangle `[a₁, a₁ + w] × [a₂, a₂ + h]` has at most `(⌊w/ρ₀⌋₊ + 1)(⌊h/ρ₀⌋₊ + 1)` points.
Half-open rectangles are covered since they are subsets of the closed one. -/
theorem card_rect_le {ρ₀ : ℝ} (hρ : 0 < ρ₀) {S : Finset (ℝ × ℝ)} (hS : IsSeparated ρ₀ S)
    {a₁ a₂ w h : ℝ}
    (hrect : ∀ p ∈ S, p.1 ∈ Set.Icc a₁ (a₁ + w) ∧ p.2 ∈ Set.Icc a₂ (a₂ + h)) :
    S.card ≤ (⌊w / ρ₀⌋₊ + 1) * (⌊h / ρ₀⌋₊ + 1) := by
  classical
  let f : ℝ × ℝ → ℕ × ℕ := fun p => (⌊(p.1 - a₁) / ρ₀⌋₊, ⌊(p.2 - a₂) / ρ₀⌋₊)
  have hmaps : ∀ p ∈ S, f p ∈ range (⌊w / ρ₀⌋₊ + 1) ×ˢ range (⌊h / ρ₀⌋₊ + 1) := by
    intro p hp
    obtain ⟨⟨_, h2⟩, ⟨_, h4⟩⟩ := hrect p hp
    simp only [f, mem_product, mem_range, Nat.lt_succ_iff]
    constructor <;> apply Nat.floor_le_floor <;> gcongr <;> linarith
  have hinj : Set.InjOn f S := by
    intro p hp q hq hpq
    by_contra hne
    obtain ⟨⟨h1, _⟩, ⟨h3, _⟩⟩ := hrect p hp
    obtain ⟨⟨h1', _⟩, ⟨h3', _⟩⟩ := hrect q hq
    simp only [f, Prod.mk.injEq] at hpq
    have d1 := dist_lt_of_floor_eq hρ h1 h1' hpq.1
    have d2 := dist_lt_of_floor_eq hρ h3 h3' hpq.2
    have hsep := hS p hp q hq hne
    rw [Prod.dist_eq] at hsep
    exact absurd hsep (not_le.2 (max_lt d1 d2))
  calc S.card ≤ (range (⌊w / ρ₀⌋₊ + 1) ×ˢ range (⌊h / ρ₀⌋₊ + 1)).card :=
        card_le_card_of_injOn f hmaps hinj
    _ = _ := by simp

/-- **Rectangle packing bound, real form.** For `w, h ≥ 0`, a `ρ₀`-separated set inside
`[a₁, a₁ + w] × [a₂, a₂ + h]` has at most `(w/ρ₀ + 1)(h/ρ₀ + 1)` points. -/
theorem card_rect_le_real {ρ₀ : ℝ} (hρ : 0 < ρ₀) {S : Finset (ℝ × ℝ)}
    (hS : IsSeparated ρ₀ S) {a₁ a₂ w h : ℝ} (hw : 0 ≤ w) (hh : 0 ≤ h)
    (hrect : ∀ p ∈ S, p.1 ∈ Set.Icc a₁ (a₁ + w) ∧ p.2 ∈ Set.Icc a₂ (a₂ + h)) :
    (S.card : ℝ) ≤ (w / ρ₀ + 1) * (h / ρ₀ + 1) := by
  have hc := card_rect_le hρ hS hrect
  have e1 := Nat.floor_le (div_nonneg hw hρ.le)
  have e2 := Nat.floor_le (div_nonneg hh hρ.le)
  calc (S.card : ℝ) ≤ (((⌊w / ρ₀⌋₊ + 1) * (⌊h / ρ₀⌋₊ + 1) : ℕ) : ℝ) := by exact_mod_cast hc
    _ = ((⌊w / ρ₀⌋₊ : ℝ) + 1) * ((⌊h / ρ₀⌋₊ : ℝ) + 1) := by push_cast; ring
    _ ≤ _ := by gcongr

/-- Points of a sup-metric closed ball `closedBall x r` lie in the square
`[x₁ - r, x₁ - r + 2r] × [x₂ - r, x₂ - r + 2r]`. -/
lemma mem_square_of_mem_closedBall {x p : ℝ × ℝ} {r : ℝ}
    (hp : p ∈ Metric.closedBall x r) :
    p.1 ∈ Set.Icc (x.1 - r) (x.1 - r + 2 * r) ∧ p.2 ∈ Set.Icc (x.2 - r) (x.2 - r + 2 * r) := by
  rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq,
    abs_le, abs_le] at hp
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hp
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

/-- **Ball packing bound, floor form.** A `ρ₀`-separated set inside the sup-metric closed
ball of radius `r` has at most `(⌊2r/ρ₀⌋₊ + 1)²` points. -/
theorem card_ball_le_nat {ρ₀ r : ℝ} (hρ : 0 < ρ₀) {S : Finset (ℝ × ℝ)}
    (hS : IsSeparated ρ₀ S) {x : ℝ × ℝ} (hball : (S : Set (ℝ × ℝ)) ⊆ Metric.closedBall x r) :
    S.card ≤ (⌊2 * r / ρ₀⌋₊ + 1) ^ 2 := by
  rw [sq]
  exact card_rect_le hρ hS fun p hp => mem_square_of_mem_closedBall (hball hp)

/-- **Ball packing bound (Jenish–Prucha Lemma A.1, ball part).** For `r ≥ 0`, a
`ρ₀`-separated set inside the sup-metric closed ball of radius `r` has at most
`(2r/ρ₀ + 1)²` points. -/
theorem card_ball_le {ρ₀ r : ℝ} (hρ : 0 < ρ₀) (hr : 0 ≤ r) {S : Finset (ℝ × ℝ)}
    (hS : IsSeparated ρ₀ S) {x : ℝ × ℝ} (hball : (S : Set (ℝ × ℝ)) ⊆ Metric.closedBall x r) :
    (S.card : ℝ) ≤ (2 * r / ρ₀ + 1) ^ 2 := by
  rw [sq]
  have h2r : 0 ≤ 2 * r := by linarith
  exact card_rect_le_real hρ hS h2r h2r fun p hp => mem_square_of_mem_closedBall (hball hp)

/-- **Ball packing bound, `C · max(r, 1)²` form.** For `r ≥ 0`, a `ρ₀`-separated set
inside the sup-metric closed ball of radius `r` has at most `C · max(r, 1)²` points with
`C = (2/ρ₀ + 1)²`. -/
theorem card_ball_le_const {ρ₀ r : ℝ} (hρ : 0 < ρ₀) (hr : 0 ≤ r) {S : Finset (ℝ × ℝ)}
    (hS : IsSeparated ρ₀ S) {x : ℝ × ℝ} (hball : (S : Set (ℝ × ℝ)) ⊆ Metric.closedBall x r) :
    (S.card : ℝ) ≤ (2 / ρ₀ + 1) ^ 2 * max r 1 ^ 2 := by
  refine (card_ball_le hρ hr hS hball).trans ?_
  rw [← mul_pow]
  have hm1 : 1 ≤ max r 1 := le_max_right r 1
  have hmr : r ≤ max r 1 := le_max_left r 1
  have hlin : 2 * r / ρ₀ + 1 ≤ (2 / ρ₀ + 1) * max r 1 := by
    have : 2 * r / ρ₀ ≤ 2 * max r 1 / ρ₀ := by gcongr
    have e : (2 / ρ₀ + 1) * max r 1 = 2 * max r 1 / ρ₀ + max r 1 := by ring
    rw [e]; linarith
  have h0 : 0 ≤ 2 * r / ρ₀ + 1 := by positivity
  gcongr

/-- **Annulus packing bound, rectangle form.** For `a ≥ 0`, a `ρ₀`-separated set inside
the sup-metric annulus `{p | a ≤ dist x p < a + 1}` has at most
`4 (1/ρ₀ + 1)(2(a + 1)/ρ₀ + 1)` points: the annulus is covered by four `1 × 2(a + 1)`
rectangles. -/
theorem card_annulus_le_rect {ρ₀ a : ℝ} (hρ : 0 < ρ₀) (ha : 0 ≤ a) {S : Finset (ℝ × ℝ)}
    (hS : IsSeparated ρ₀ S) {x : ℝ × ℝ}
    (hann : ∀ p ∈ S, a ≤ dist x p ∧ dist x p < a + 1) :
    (S.card : ℝ) ≤ 4 * ((1 / ρ₀ + 1) * (2 * (a + 1) / ρ₀ + 1)) := by
  classical
  -- Coordinate bounds for every point of the annulus.
  have key : ∀ p ∈ S, |p.1 - x.1| < a + 1 ∧ |p.2 - x.2| < a + 1 := by
    intro p hp
    have := (hann p hp).2
    rw [dist_comm, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at this
    exact this
  let R := S.filter fun p => a ≤ p.1 - x.1
  let L := S.filter fun p => a ≤ x.1 - p.1
  let T := S.filter fun p => a ≤ p.2 - x.2
  let B := S.filter fun p => a ≤ x.2 - p.2
  have hcover : S ⊆ R ∪ L ∪ T ∪ B := by
    intro p hp
    have := (hann p hp).1
    rw [Prod.dist_eq, le_max_iff, Real.dist_eq, Real.dist_eq, le_abs, le_abs] at this
    simp only [R, L, T, B, mem_union, mem_filter]
    rcases this with (h | h) | (h | h)
    · exact Or.inl (Or.inl (Or.inr ⟨hp, by linarith⟩))
    · exact Or.inl (Or.inl (Or.inl ⟨hp, by linarith⟩))
    · exact Or.inr ⟨hp, by linarith⟩
    · exact Or.inl (Or.inr ⟨hp, by linarith⟩)
  have hcard : S.card ≤ R.card + L.card + T.card + B.card := by
    refine (card_le_card hcover).trans ?_
    refine (card_union_le _ _).trans ?_
    gcongr
    refine (card_union_le _ _).trans ?_
    gcongr
    exact card_union_le _ _
  have h1 : (0 : ℝ) ≤ 1 := zero_le_one
  have h2 : (0 : ℝ) ≤ 2 * (a + 1) := by linarith
  have hR : (R.card : ℝ) ≤ (1 / ρ₀ + 1) * (2 * (a + 1) / ρ₀ + 1) := by
    refine card_rect_le_real (a₁ := x.1 + a) (a₂ := x.2 - (a + 1)) hρ
      (hS.mono (filter_subset _ _)) h1 h2 fun p hp => ?_
    rw [mem_filter] at hp
    obtain ⟨k1, k2⟩ := key p hp.1
    rw [abs_lt] at k1 k2
    have := hp.2
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
  have hL : (L.card : ℝ) ≤ (1 / ρ₀ + 1) * (2 * (a + 1) / ρ₀ + 1) := by
    refine card_rect_le_real (a₁ := x.1 - a - 1) (a₂ := x.2 - (a + 1)) hρ
      (hS.mono (filter_subset _ _)) h1 h2 fun p hp => ?_
    rw [mem_filter] at hp
    obtain ⟨k1, k2⟩ := key p hp.1
    rw [abs_lt] at k1 k2
    have := hp.2
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
  have hT : (T.card : ℝ) ≤ (2 * (a + 1) / ρ₀ + 1) * (1 / ρ₀ + 1) := by
    refine card_rect_le_real (a₁ := x.1 - (a + 1)) (a₂ := x.2 + a) hρ
      (hS.mono (filter_subset _ _)) h2 h1 fun p hp => ?_
    rw [mem_filter] at hp
    obtain ⟨k1, k2⟩ := key p hp.1
    rw [abs_lt] at k1 k2
    have := hp.2
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
  have hB : (B.card : ℝ) ≤ (2 * (a + 1) / ρ₀ + 1) * (1 / ρ₀ + 1) := by
    refine card_rect_le_real (a₁ := x.1 - (a + 1)) (a₂ := x.2 - a - 1) hρ
      (hS.mono (filter_subset _ _)) h2 h1 fun p hp => ?_
    rw [mem_filter] at hp
    obtain ⟨k1, k2⟩ := key p hp.1
    rw [abs_lt] at k1 k2
    have := hp.2
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
  have hcardR : (S.card : ℝ) ≤ R.card + L.card + T.card + B.card := by exact_mod_cast hcard
  linarith

/-- **Annulus packing bound (Jenish–Prucha Lemma A.1, contour part).** For `a ≥ 0`, a
`ρ₀`-separated set inside the sup-metric annulus `{p | a ≤ dist x p < a + 1}` has at most
`C · (a + 1)` points with `C = 4 (1/ρ₀ + 1)(2/ρ₀ + 1)`, a constant depending only on `ρ₀`. -/
theorem card_annulus_le {ρ₀ a : ℝ} (hρ : 0 < ρ₀) (ha : 0 ≤ a) {S : Finset (ℝ × ℝ)}
    (hS : IsSeparated ρ₀ S) {x : ℝ × ℝ}
    (hann : ∀ p ∈ S, a ≤ dist x p ∧ dist x p < a + 1) :
    (S.card : ℝ) ≤ 4 * (1 / ρ₀ + 1) * (2 / ρ₀ + 1) * (a + 1) := by
  refine (card_annulus_le_rect hρ ha hS hann).trans ?_
  have hlin : 2 * (a + 1) / ρ₀ + 1 ≤ (2 / ρ₀ + 1) * (a + 1) := by
    have e : (2 / ρ₀ + 1) * (a + 1) = 2 * (a + 1) / ρ₀ + (a + 1) := by ring
    rw [e]; linarith
  have hpos : 0 ≤ 1 / ρ₀ + 1 := by positivity
  calc 4 * ((1 / ρ₀ + 1) * (2 * (a + 1) / ρ₀ + 1))
      ≤ 4 * ((1 / ρ₀ + 1) * ((2 / ρ₀ + 1) * (a + 1))) := by gcongr
    _ = 4 * (1 / ρ₀ + 1) * (2 / ρ₀ + 1) * (a + 1) := by ring

/-- Points with integer coordinates are `1`-separated in the sup metric, so the bounds
above apply to the lattice `ℤ²` (Leung 2022, Remark 1) with `ρ₀ = 1`. -/
theorem isSeparated_int_lattice {S : Finset (ℝ × ℝ)}
    (hZ : ∀ p ∈ S, ∃ m n : ℤ, p = ((m : ℝ), (n : ℝ))) : IsSeparated 1 S := by
  intro p hp q hq hne
  obtain ⟨m, n, rfl⟩ := hZ p hp
  obtain ⟨m', n', rfl⟩ := hZ q hq
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  by_cases hm : m = m'
  · have hn : n ≠ n' := by rintro rfl; exact hne (by rw [hm])
    have : (1 : ℝ) ≤ |(n : ℝ) - n'| := by
      rw [← Int.cast_sub, ← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hn)
    exact this.trans (le_max_right _ _)
  · have : (1 : ℝ) ≤ |(m : ℝ) - m'| := by
      rw [← Int.cast_sub, ← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hm)
    exact this.trans (le_max_left _ _)

end ExperimentLib.Deps
