/-
M13c (continued): Theorem 1 of Leung (2022) on the square grid, with explicit constants.

Units are `ρ₀`-separated points of `ℝ × ℝ` (Assumption 2, increasing domain); clusters are the
grid cells of side `2r`; the exposure radius is `κ = r/2`. Combining the finite-sample variance
inequality (`var_expHat_le_count`) with the packing counts (`Deps/Packing.lean`) and the grid
geometry (`LeungGeometry.lean`) gives

  `|E θ̂ − θ| ≤ 2 ψ(r/2)`   and   `Var(θ̂) ≤ (A · (6r/ρ₀ + 1)² + B · Sψ) / n`,

where `Sψ` bounds `∑ₛ (s+1) ψ(s/6)` and `A, B` depend only on `p`, `Ymax`, `ψ(0)`, `ρ₀`.
Since `r² = Rₙ²/mₙ ≍ n/mₙ`, this is Theorem 1: bias `≲ ψ(rₙ/2)` and variance `≲ 1/mₙ`
(`leung_theorem1_rate`).
-/
module

public import ExperimentLib.Papers.Leung2022.LeungVariance
public import ExperimentLib.Papers.Leung2022.LeungGeometry
public import ExperimentLib.Core.Probability.Packing
@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib.Leung

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The [finite set of grid cells occupied by units](goal), used as the cluster type. -/
noncomputable def cells (r : ℝ) (pos : U → ℝ × ℝ) : Finset (ℤ × ℤ) :=
  Finset.univ.image fun i => cell r (pos i)

/-- The [grid clustering](goal): each unit's cluster is its cell of side `2r`. -/
noncomputable def gridClus (r : ℝ) (pos : U → ℝ × ℝ) (i : U) : cells r pos :=
  ⟨cell r (pos i), Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩

/-- The [clusters watched by unit `i`](goal): those of the units within `r/2`. -/
noncomputable def gridΓ (r : ℝ) (pos : U → ℝ × ℝ) (i : U) : Finset (cells r pos) :=
  ballC (gridClus r pos) pos i (r / 2)

omit [Fintype U] [DecidableEq U] in
lemma card_image_pos (pos : U → ℝ × ℝ) (hinj : Function.Injective pos) (F : Finset U) :
    (F.image pos).card = F.card := Finset.card_image_of_injective _ hinj

omit [Fintype U] [DecidableEq U] in
/-- Separated positions are injective. -/
lemma injective_of_sep {ρ₀ : ℝ} (hρ : 0 < ρ₀) (pos : U → ℝ × ℝ)
    (hsep : ∀ i j, i ≠ j → ρ₀ ≤ dist (pos i) (pos j)) : Function.Injective pos := by
  intro i j h
  by_contra hij
  have := hsep i j hij
  rw [h, dist_self] at this
  linarith

omit [Fintype U] [DecidableEq U] in
lemma sep_image {ρ₀ : ℝ} (pos : U → ℝ × ℝ)
    (hsep : ∀ i j, i ≠ j → ρ₀ ≤ dist (pos i) (pos j)) (F : Finset U) :
    ExperimentLib.Deps.IsSeparated ρ₀ (F.image pos) := by
  intro x hx y hy hxy
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
  exact hsep i j fun h => hxy (h ▸ rfl)

omit [DecidableEq U] in
/-- **Remark 3 on the grid.** Each unit watches at most four clusters. -/
theorem card_gridΓ_le (r : ℝ) (hr : 0 < r) (pos : U → ℝ × ℝ) (i : U) :
    (gridΓ r pos i).card ≤ 4 := by
  have h : ((gridΓ r pos i).image Subtype.val)
    = ((ballU pos i (r / 2)).image pos).image (cell r) := by
    simp only [gridΓ, ballC, Finset.image_image]
    rfl
  rw [← Finset.card_image_of_injective _ Subtype.val_injective, h]
  refine card_cells_near_le_four (κ := r / 2) hr (by linarith) (pos i) _ fun y hy => ?_
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
  exact (Finset.mem_filter.mp hj).2

omit [DecidableEq U] in
lemma gridClus_diam (r : ℝ) (hr : 0 < r) (pos : U → ℝ × ℝ) (j k : U)
    (h : gridClus r pos j = gridClus r pos k) : dist (pos j) (pos k) < 2 * r :=
  dist_lt_of_cell_eq hr (congrArg Subtype.val h)

omit [DecidableEq U] in
/-- Near neighbors: at most `(6r/ρ₀ + 1)²` units lie within `3r` of any unit. -/
theorem card_near_le {ρ₀ : ℝ} (hρ : 0 < ρ₀) (r : ℝ) (hr : 0 < r) (pos : U → ℝ × ℝ)
    (hsep : ∀ i j, i ≠ j → ρ₀ ≤ dist (pos i) (pos j)) (i : U) :
    ((Finset.univ.filter fun j => dist (pos i) (pos j) < 2 * (r / 2) + 2 * r).card : ℝ)
      ≤ (2 * (3 * r) / ρ₀ + 1) ^ 2 := by
  set F := Finset.univ.filter fun j => dist (pos i) (pos j) < 2 * (r / 2) + 2 * r
  rw [← card_image_pos pos (injective_of_sep hρ pos hsep) F]
  refine ExperimentLib.Deps.card_ball_le (x := pos i) hρ (by linarith) (sep_image pos hsep F) ?_
  intro y hy
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
  rw [Metric.mem_closedBall, dist_comm]
  have := (Finset.mem_filter.mp hj).2
  linarith

omit [DecidableEq U] in
/-- Far pairs: with `ψ` nonincreasing and nonnegative, the far interference sum of a unit is at
most `c · ∑ₛ (s+1) ψ(s/6)`, with `c = 4(1/ρ₀ + 1)(2/ρ₀ + 1)` from the annulus count. -/
theorem far_sum_le {ρ₀ : ℝ} (hρ : 0 < ρ₀) (r : ℝ) (pos : U → ℝ × ℝ)
    (hsep : ∀ i j, i ≠ j → ρ₀ ≤ dist (pos i) (pos j)) (ψ : ℝ → ℝ) (hψ0 : ∀ s, 0 ≤ ψ s)
    (hanti : Antitone ψ) (Sψ : ℝ)
    (hS : ∀ N : ℕ, ∑ s ∈ Finset.range N, ((s : ℝ) + 1) * ψ (s / 6) ≤ Sψ) (i : U) :
    ∑ j ∈ Finset.univ.filter (fun j => ¬ dist (pos i) (pos j) < 2 * (r / 2) + 2 * r),
        ψ ((dist (pos i) (pos j) - 2 * r) / 2)
      ≤ 4 * (1 / ρ₀ + 1) * (2 / ρ₀ + 1) * Sψ := by
  set c := 4 * (1 / ρ₀ + 1) * (2 / ρ₀ + 1)
  have hc : 0 ≤ c := by positivity
  set ring : U → ℕ := fun j => ⌊dist (pos i) (pos j)⌋₊
  set N := (Finset.univ.sup ring) + 1
  -- step 1: far terms are bounded by ψ(⌊ρ⌋/6)
  have h1 : ∑ j ∈ Finset.univ.filter (fun j => ¬ dist (pos i) (pos j) < 2 * (r / 2) + 2 * r),
      ψ ((dist (pos i) (pos j) - 2 * r) / 2) ≤ ∑ j, ψ ((ring j : ℝ) / 6) := by
    refine (Finset.sum_le_sum fun j hj => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ => hψ0 _)
    have hfar := (Finset.mem_filter.mp hj).2
    push Not at hfar
    apply hanti
    have hfl : (ring j : ℝ) ≤ dist (pos i) (pos j) := Nat.floor_le dist_nonneg
    linarith
  -- step 2: group by ring index
  have h2 : ∑ j, ψ ((ring j : ℝ) / 6)
      = ∑ s ∈ Finset.range N, ((Finset.univ.filter fun j => ring j = s).card : ℝ) * ψ (s / 6) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range N) (g := ring)
      (fun j _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ j))))]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
  -- step 3: annulus counts
  have h3 : ∀ s : ℕ, ((Finset.univ.filter fun j => ring j = s).card : ℝ) ≤ c * ((s : ℝ) + 1) := by
    intro s
    set F := Finset.univ.filter fun j => ring j = s
    rw [← card_image_pos pos (injective_of_sep hρ pos hsep) F]
    refine ExperimentLib.Deps.card_annulus_le (x := pos i) hρ (Nat.cast_nonneg s)
      (sep_image pos hsep F) ?_
    intro y hy
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    have hs := (Finset.mem_filter.mp hj).2
    have hd : 0 ≤ dist (pos i) (pos j) := dist_nonneg
    constructor
    · rw [← hs]; exact Nat.floor_le hd
    · rw [← hs]; exact Nat.lt_floor_add_one _
  rw [h2] at h1
  refine h1.trans ?_
  calc ∑ s ∈ Finset.range N, ((Finset.univ.filter fun j => ring j = s).card : ℝ) * ψ (s / 6)
      ≤ ∑ s ∈ Finset.range N, c * ((s : ℝ) + 1) * ψ (s / 6) :=
        Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (h3 s) (hψ0 _)
    _ = c * ∑ s ∈ Finset.range N, ((s : ℝ) + 1) * ψ (s / 6) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
    _ ≤ c * Sψ := mul_le_mul_of_nonneg_left (hS N) hc

omit [DecidableEq U] in
/-- **Theorem 1 on the grid, explicit.** Let [units be `ρ₀`-separated in the plane](hyp:hsep),
clusters the grid cells of side `2r`, exposure radius `r/2`, [outcomes bounded](hyp:hY) and
[Assumption 3 hold with `ψ` nonnegative, nonincreasing, `ψ ≤ Ψ₀` and
`∑ₛ (s+1) ψ(s/6) ≤ Sψ`](hyp:hψ,hψ0,hanti,hψmax,hS). Then for [`p ∈ (0,1)`](hyp:hp0,hp1)
the bias is at most `2ψ(r/2)` and
`Var(θ̂) ≤ (2(W₄Y)² (6r/ρ₀+1)² + 2W₄²(2Y+Ψ₀) · 4(1/ρ₀+1)(2/ρ₀+1) Sψ) / n`. -/
theorem expHat_bias_var_le {ρ₀ : ℝ} (hρ : 0 < ρ₀) (r : ℝ) (hr : 0 < r) (pos : U → ℝ × ℝ)
    (hsep : ∀ i j, i ≠ j → ρ₀ ≤ dist (pos i) (pos j))
    (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (μ : U → (U → Bool) → ℝ) (Ymax : ℝ) (hY0 : 0 ≤ Ymax) (hY : ∀ k d, |μ k d| ≤ Ymax)
    (ψ : ℝ → ℝ) (Ψ₀ : ℝ) (hψ0 : ∀ s, 0 ≤ ψ s) (hψmax : ∀ s, ψ s ≤ Ψ₀) (hanti : Antitone ψ)
    (hψ : ∀ i (s : ℝ) (d d' : U → Bool), (∀ j ∈ ballU pos i s, d j = d' j) →
      |μ i d - μ i d'| ≤ ψ s)
    (Sψ : ℝ) (hS : ∀ N : ℕ, ∑ s ∈ Finset.range N, ((s : ℝ) + 1) * ψ (s / 6) ≤ Sψ) :
    let W := 1 / p ^ 4 + 1 / (1 - p) ^ 4
    let D := design (C := cells r pos) p hp0.le hp1.le
    |D.E (expHat p (gridClus r pos) (gridΓ r pos) μ) - gate μ| ≤ 2 * ψ (r / 2) ∧
    D.Var (expHat p (gridClus r pos) (gridΓ r pos) μ)
      ≤ (1 / (Fintype.card U : ℝ)) * (2 * (W * Ymax) ^ 2 * (2 * (3 * r) / ρ₀ + 1) ^ 2
          + 2 * W ^ 2 * (2 * Ymax + Ψ₀) * (4 * (1 / ρ₀ + 1) * (2 / ρ₀ + 1) * Sψ)) := by
  intro W D
  constructor
  · -- bias
    have h := abs_bias_expHat_le p hp0 hp1 (gridClus r pos) (gridΓ r pos)
      (fun i => ballU pos i (r / 2)) (fun i j hj => Finset.mem_image_of_mem _ hj) μ
      (fun _ => ψ (r / 2)) (fun i => hψ i (r / 2))
    refine h.trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos (Fintype.card U) with h0 | h0
    · simp [h0]; linarith [hψ0 (r / 2)]
    · exact le_of_eq (by field_simp)
  · exact var_expHat_le_count p hp0 hp1 (gridClus r pos) pos (r / 2) (2 * r) (gridΓ r pos)
      (fun i => le_rfl) (card_gridΓ_le r hr pos) (gridClus_diam r hr pos) μ Ymax hY0 hY ψ Ψ₀
      hψ0 hψmax hψ _ _ (card_near_le hρ r hr pos hsep)
      (far_sum_le hρ r pos hsep ψ hψ0 hanti Sψ hS)

/-- Leung's condition `∑ s ψ(s) < ∞` (Assumption 3), for [`ψ` nonnegative and
nonincreasing](hyp:hψ0,hanti), bounds the partial sums used by `expHat_bias_var_le`:
`∑_{s<N} (s+1) ψ(s/6) ≤ 36 (2 ∑ₛ s ψ(s) + ψ(0))`. -/
theorem partial_sum_le_of_summable (ψ : ℝ → ℝ) (hψ0 : ∀ s, 0 ≤ ψ s) (hanti : Antitone ψ)
    (hsum : Summable (fun s : ℕ => (s : ℝ) * ψ s)) (N : ℕ) :
    ∑ s ∈ Finset.range N, ((s : ℝ) + 1) * ψ (s / 6)
      ≤ 36 * (2 * ∑' s : ℕ, (s : ℝ) * ψ s + ψ 0) := by
  set g : ℕ → ℝ := fun u => ((u : ℝ) + 1) * ψ u
  have hg0 : ∀ u, 0 ≤ g u := fun u => mul_nonneg (by positivity) (hψ0 _)
  -- termwise: (s+1) ψ(s/6) ≤ 6 g(s/6)
  have hterm : ∀ s : ℕ, ((s : ℝ) + 1) * ψ (s / 6) ≤ 6 * g (s / 6) := by
    intro s
    have hdiv : ((s / 6 : ℕ) : ℝ) ≤ (s : ℝ) / 6 := by
      rw [le_div_iff₀ (by norm_num)]; exact_mod_cast Nat.div_mul_le_self s 6
    have hlt : (s : ℝ) + 1 ≤ 6 * (((s / 6 : ℕ) : ℝ) + 1) := by
      have : s < 6 * (s / 6 + 1) := by omega
      have : (s : ℝ) + 1 ≤ ((6 * (s / 6 + 1) : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at this; linarith
    calc ((s : ℝ) + 1) * ψ (s / 6) ≤ (6 * (((s / 6 : ℕ) : ℝ) + 1)) * ψ ((s / 6 : ℕ) : ℝ) :=
          mul_le_mul hlt (hanti hdiv) (hψ0 _) (by positivity)
      _ = 6 * g (s / 6) := by simp only [g]; ring
  -- fibers of s ↦ s/6 have at most 6 elements
  have hfib : ∑ s ∈ Finset.range N, g (s / 6) ≤ 6 * ∑ u ∈ Finset.range N, g u := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.range N) (t := Finset.range N)
      (g := fun s => s / 6) (fun s hs => Finset.mem_range.mpr
        (lt_of_le_of_lt (Nat.div_le_self s 6) (Finset.mem_range.mp hs)))]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [Finset.sum_congr rfl (fun s hs => by rw [(Finset.mem_filter.mp hs).2]),
      Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hg0 u)
    have hsub : (Finset.range N).filter (fun s => s / 6 = u) ⊆ Finset.Ico (6 * u) (6 * u + 6) := by
      intro s hs
      have := (Finset.mem_filter.mp hs).2
      rw [Finset.mem_Ico]; omega
    have := Finset.card_le_card hsub
    rw [Nat.card_Ico] at this
    exact_mod_cast (show _ ≤ 6 by omega)
  -- ∑ g ≤ 2 ∑ s ψ(s) + ψ(0)
  have hgsum : ∑ u ∈ Finset.range N, g u ≤ 2 * ∑' s : ℕ, (s : ℝ) * ψ s + ψ 0 := by
    have hle : ∀ u : ℕ, g u ≤ 2 * ((u : ℝ) * ψ u) + (if u = 0 then ψ 0 else 0) := by
      intro u
      rcases Nat.eq_zero_or_pos u with rfl | hu
      · simp [g]
      · have : (1 : ℝ) ≤ u := by exact_mod_cast hu
        simp only [g, if_neg hu.ne']
        nlinarith [hψ0 u]
    refine (Finset.sum_le_sum fun u _ => hle u).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    refine add_le_add (mul_le_mul_of_nonneg_left
      (hsum.sum_le_tsum _ fun s _ => mul_nonneg (Nat.cast_nonneg s) (hψ0 s)) (by norm_num)) ?_
    rw [Finset.sum_ite_eq']
    split_ifs <;> simp [hψ0 0]
  calc ∑ s ∈ Finset.range N, ((s : ℝ) + 1) * ψ (s / 6)
      ≤ ∑ s ∈ Finset.range N, 6 * g (s / 6) := Finset.sum_le_sum fun s _ => hterm s
    _ = 6 * ∑ s ∈ Finset.range N, g (s / 6) := by rw [Finset.mul_sum]
    _ ≤ 6 * (6 * ∑ u ∈ Finset.range N, g u) := by gcongr
    _ ≤ 36 * (2 * ∑' s : ℕ, (s : ℝ) * ψ s + ψ 0) := by linarith

/-- **Theorem 1, rate form.** If the explicit bound of `expHat_bias_var_le` holds with constants
`A, B ≥ 0`, [the cluster radius satisfies `r² ≤ c n/m`](hyp:hr2) (the grid of `m` equal squares
over a region of area `≍ n`), and [`0 < m ≤ n`](hyp:hm,hmn), then the bound is at most
`(72 A c/ρ₀² + 2A + B)/m`: `Var(θ̂) ≲ 1/mₙ`. -/
theorem rate_of_bound {ρ₀ r n m c A B : ℝ} (hρ : 0 < ρ₀) (hm : 0 < m)
    (hmn : m ≤ n) (hA : 0 ≤ A) (hB : 0 ≤ B) (hr2 : r ^ 2 ≤ c * n / m) :
    (1 / n) * (A * (2 * (3 * r) / ρ₀ + 1) ^ 2 + B) ≤ (72 * A * c / ρ₀ ^ 2 + 2 * A + B) / m := by
  have hn : 0 < n := lt_of_lt_of_le hm hmn
  have hsq : (2 * (3 * r) / ρ₀ + 1) ^ 2 ≤ 72 * r ^ 2 / ρ₀ ^ 2 + 2 := by
    have := sq_nonneg (6 * r / ρ₀ - 1)
    have e : (2 * (3 * r) / ρ₀ + 1) ^ 2 = (6 * r / ρ₀) ^ 2 + 2 * (6 * r / ρ₀) + 1 := by ring
    have e2 : 72 * r ^ 2 / ρ₀ ^ 2 = 2 * (6 * r / ρ₀) ^ 2 := by field_simp; ring
    nlinarith
  have hr2' : 72 * r ^ 2 / ρ₀ ^ 2 ≤ 72 * c * n / (m * ρ₀ ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hr2m : r ^ 2 * m ≤ c * n := (le_div_iff₀ hm).mp hr2
    nlinarith [mul_le_mul_of_nonneg_right hr2m (sq_nonneg ρ₀)]
  calc (1 / n) * (A * (2 * (3 * r) / ρ₀ + 1) ^ 2 + B)
      ≤ (1 / n) * (A * (72 * c * n / (m * ρ₀ ^ 2) + 2) + B) := by gcongr; linarith
    _ = 72 * A * c / (m * ρ₀ ^ 2) + (2 * A + B) / n := by field_simp; ring
    _ ≤ 72 * A * c / (m * ρ₀ ^ 2) + (2 * A + B) / m := by gcongr
    _ = _ := by field_simp; ring

end ExperimentLib.Leung

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.Leung

@[deprecated (since := "2026-12-13")] alias leung_theorem1 := expHat_bias_var_le

end ExperimentLib.Leung
