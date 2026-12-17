/-
M13h (continued): **Theorem SA(a) is false as stated.** Leung's Theorem SA assumes only
`mₙ → ∞`; part (a), `E σ̃̂² → σ̃²`, also needs the kernel's reach `κₙ = rₙ/2` to diverge
(`mₙ = o(n)` on the grid). This file gives a counterexample with `mₙ → ∞` and bounded clusters.

**The model at stage `q`.**
* Units are the lattice points `(x + ½, y + ½)`, `0 ≤ x, y < Lq = 16·2^q`, so `n = Lq²` and the
  units are `1`-separated (Assumption 2).
* Clusters are the grid cells of side `4` (`r = 2`, `κ = 1`). There are `mq = (4·2^q)² = 4^{q+2}`
  of them (`card_cells_two`), so `mq → ∞` and `mq ≤ n`, and `rₙ = 2 > 1`.
* Potential outcomes are random: one fair coin `ω` per unit, and
  `Yᵢ(d) = 1[dᵢ] · 1[ω(rep i)]`, where `rep` pairs the columns `x` and `x + 8` inside each
  block of 16 columns. The conditional means are `Z̃ᵢ = 1[ω(rep i)]` (`condMean_direct`), with
  common mean `ν = 1/2` (SA.2(a)).
* Two units share a coin only if they are partners at distance exactly `8`, so sets of units
  at cross distance `> 8` are independent (`indep_sets`): SA.1 holds with `α̂(r) = 0` for
  `r > 8`.

**The failure.** `Var(n^{-1/2} ∑ Z̃ᵢ) = 1/2` at every stage (SA.2(b) with `σ̃² = 1/2`), but
partners are `8 ≥ 3r = 6` apart, so `A` never links them (`depA_partner`) and
`E σ̃̂² = 1/4` at every stage. Hence `E σ̃̂² ↛ σ̃²` (`hac_unbiased_fails_of_fixed_kappa`).

The repair is `tendsto_integral_hac_of_mixing` (`κₙ → ∞`); on this same model with `r_q → ∞` its
hypotheses hold (`WitnessSuperpopMixing.lean`), and there `E σ̃̂² → 1/2`.
-/
module

public import ExperimentLib.Papers.Leung2022.LeungSuperpop
public import Causalean.Stat.FiniteDesign.MeasureBridge
public import Causalean.Stat.FiniteDesign.ProductMeasure

@[expose] public section

open scoped BigOperators
open Finset MeasureTheory ProbabilityTheory Filter Topology
open Causalean.Experimentation.DesignBased

namespace ExperimentLib.Leung

/-! ### Conditional means of direct-effect outcomes -/

section Direct

variable {U C : Type*} [Fintype C] [DecidableEq C] {Ω : Type*}

/-- If [unit `i` watches its own cluster](hyp:hmem) and its outcome is
`Yᵢ(d) = 1[dᵢ] · f(ω)ᵢ` for [a random effect `f`](hyp:f), the conditional mean of its exposure
contrast is `Z̃ᵢ = f(ω)ᵢ`. -/
lemma condMean_direct (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (clus : U → C) (Γ : U → Finset C)
    (f : Ω → U → ℝ) (i : U) (hmem : clus i ∈ Γ i) (ω : Ω) :
    condMean p hp0 hp1 clus Γ (fun ω k d => if d k then f ω k else 0) i ω = f ω i := by
  unfold condMean
  have hpt : expZ p clus Γ ((fun ω k d => if d k then f ω k else 0) ω) i
      = fun z => f ω i / p ^ (Γ i).card * T1 (Γ i) z := by
    funext z
    unfold expZ
    simp only [lift]
    by_cases hz : z (clus i) = true
    · have h0 : T0 (Γ i) z = 0 := Finset.prod_eq_zero hmem (by simp [hz])
      simp only [hz, h0, ↓reduceIte, zero_div, sub_zero]
      ring
    · have h1 : T1 (Γ i) z = 0 := Finset.prod_eq_zero hmem (by simp [hz])
      simp [hz, h1]
  rw [hpt, FiniteDesign.E_const_mul, E_T1]
  have : (0 : ℝ) < p ^ (Γ i).card := pow_pos hp0 _
  field_simp

end Direct

namespace Reach

/-! ### The lattice and the pairing -/

/-- The [side length](goal) `Lq = 16 · 2^q` of the lattice at [stage `q`](hyp:q). -/
def side (q : ℕ) : ℕ := 16 * 2 ^ q

/-- The [units at stage `q`](goal): lattice points `(x, y)`, `0 ≤ x, y < Lq`. -/
abbrev Pt (q : ℕ) := Fin (side q) × Fin (side q)

/-- The [position](goal) `(x + ½, y + ½)` of [unit `i`](hyp:i); no unit sits on a cell
boundary. -/
noncomputable def pos (q : ℕ) (i : Pt q) : ℝ × ℝ := ((i.1 : ℝ) + 1 / 2, (i.2 : ℝ) + 1 / 2)

lemma side_eq (q : ℕ) : side q = 16 * 2 ^ q := rfl

/-- The [representative column](goal) of [column `x`](hyp:x): columns `x` and `x + 8` in a
block of 16 share a coin. -/
def repX (q : ℕ) (x : Fin (side q)) : Fin (side q) :=
  ⟨(x : ℕ) / 16 * 16 + (x : ℕ) % 8, by have := x.2; have hs := side_eq q; omega⟩

/-- The [partner column](goal) of [column `x`](hyp:x), `8` columns away within its block. -/
def partX (q : ℕ) (x : Fin (side q)) : Fin (side q) :=
  ⟨if (x : ℕ) % 16 < 8 then (x : ℕ) + 8 else (x : ℕ) - 8, by
    have := x.2; have hs := side_eq q; split_ifs <;> omega⟩

/-- The [coin index](goal) of [unit `i`](hyp:i). -/
def rep (q : ℕ) (i : Pt q) : Pt q := (repX q i.1, i.2)

/-- The [partner](goal) of [unit `i`](hyp:i): the other unit on its coin. -/
def partner (q : ℕ) (i : Pt q) : Pt q := (partX q i.1, i.2)

lemma partner_ne (q : ℕ) (i : Pt q) : partner q i ≠ i := by
  intro h
  have := congrArg (fun j : Pt q => (j.1 : ℕ)) h
  simp only [partner, partX] at this
  split_ifs at this <;> omega

lemma rep_eq_iff (q : ℕ) (i j : Pt q) : rep q i = rep q j ↔ j = i ∨ j = partner q i := by
  obtain ⟨⟨x, hx⟩, y⟩ := i
  obtain ⟨⟨x', hx'⟩, y'⟩ := j
  simp only [rep, partner, repX, partX, Prod.mk.injEq, Fin.mk.injEq]
  constructor
  · rintro ⟨h1, rfl⟩
    by_cases hxy : x' = x
    · exact Or.inl ⟨hxy, rfl⟩
    · right; refine ⟨?_, rfl⟩; split_ifs <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨h, rfl⟩)
    · exact ⟨rfl, rfl⟩
    · refine ⟨?_, rfl⟩; split_ifs at h <;> omega

lemma rep_partner (q : ℕ) (i : Pt q) : rep q (partner q i) = rep q i :=
  ((rep_eq_iff q i (partner q i)).mpr (Or.inr rfl)).symm

/-! ### Distances -/

lemma dist_pos_eq (q : ℕ) (i j : Pt q) :
    dist (pos q i) (pos q j) = max |(i.1 : ℝ) - j.1| |(i.2 : ℝ) - j.2| := by
  simp only [pos, Prod.dist_eq, Real.dist_eq]
  congr 1 <;> congr 1 <;> ring

lemma abs_natCast_sub_ge_one {a b : ℕ} (h : a ≠ b) : (1 : ℝ) ≤ |(a : ℝ) - b| := by
  rcases Nat.lt_or_gt_of_ne h with h1 | h1
  · have : (a : ℝ) + 1 ≤ b := by exact_mod_cast h1
    rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
  · have : (b : ℝ) + 1 ≤ a := by exact_mod_cast h1
    exact le_trans (by linarith) (le_abs_self _)

/-- **Assumption 2.** The units are `1`-separated. -/
lemma sep (q : ℕ) (i j : Pt q) (h : i ≠ j) : 1 ≤ dist (pos q i) (pos q j) := by
  rw [dist_pos_eq]
  by_cases h1 : (i.1 : ℕ) = j.1
  · have h2 : (i.2 : ℕ) ≠ j.2 := fun h2 => h (Prod.ext (Fin.ext h1) (Fin.ext h2))
    exact le_trans (abs_natCast_sub_ge_one h2) (le_max_right _ _)
  · exact le_trans (abs_natCast_sub_ge_one h1) (le_max_left _ _)

lemma abs_partX (q : ℕ) (x : Fin (side q)) : |(x : ℝ) - (partX q x : ℕ)| = 8 := by
  simp only [partX]
  split_ifs with h
  · push_cast; rw [show (x : ℝ) - (x + 8) = -8 by ring]; norm_num
  · have h8 : 8 ≤ (x : ℕ) := by omega
    rw [Nat.cast_sub h8]; push_cast
    rw [show (x : ℝ) - (x - 8) = 8 by ring]; norm_num

/-- Partners are exactly `8` apart. -/
lemma dist_partner (q : ℕ) (i : Pt q) : dist (pos q i) (pos q (partner q i)) = 8 := by
  rw [dist_pos_eq]
  simp only [partner, sub_self, abs_zero, abs_partX]
  norm_num

/-- Units sharing a coin are at most `8` apart. -/
lemma dist_le_of_rep_eq (q : ℕ) (i j : Pt q) (h : rep q i = rep q j) :
    dist (pos q i) (pos q j) ≤ 8 := by
  rcases (rep_eq_iff q i j).mp h with rfl | rfl
  · simp
  · rw [dist_partner]

/-! ### Grid cells: `r = 2` gives `m = (4 · 2^q)²` clusters -/

lemma floor_quarter (x : ℕ) : ⌊((x : ℝ) + 1 / 2) / (2 * 2)⌋ = ((x / 4 : ℕ) : ℤ) := by
  rw [Int.floor_eq_iff, Int.cast_natCast]
  have h1 : 4 * (x / 4) ≤ x := Nat.mul_div_le x 4
  have h2 : x + 1 ≤ 4 * (x / 4) + 4 := by omega
  have h1' : (4 : ℝ) * ((x / 4 : ℕ) : ℝ) ≤ x := by exact_mod_cast h1
  have h2' : (x : ℝ) + 1 ≤ 4 * ((x / 4 : ℕ) : ℝ) + 4 := by exact_mod_cast h2
  constructor
  · rw [le_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

lemma cell_two_pos (q : ℕ) (i : Pt q) :
    cell 2 (pos q i) = ((((i.1 : ℕ) / 4 : ℕ) : ℤ), (((i.2 : ℕ) / 4 : ℕ) : ℤ)) := by
  simp only [cell, pos, floor_quarter]

/-- **The number of clusters.** With cells of side `4` there are `m_q = (4 · 2^q)²` occupied
clusters, so `m_q → ∞`. -/
theorem card_cells_two (q : ℕ) : (cells 2 (pos q)).card = (4 * 2 ^ q) ^ 2 := by
  have himg : cells 2 (pos q) = ((Finset.range (4 * 2 ^ q)).image (fun a : ℕ => (a : ℤ))) ×ˢ
      ((Finset.range (4 * 2 ^ q)).image (fun a : ℕ => (a : ℤ))) := by
    have hs := side_eq q
    ext ⟨a, b⟩
    constructor
    · intro h
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h
      rw [cell_two_pos] at hi
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hi
      have hx := i.1.isLt
      have hy := i.2.isLt
      exact Finset.mem_product.mpr
        ⟨Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr (by omega), rfl⟩,
          Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr (by omega), rfl⟩⟩
    · intro h
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp h
      obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
      rw [Finset.mem_range] at ha' hb'
      refine Finset.mem_image.mpr ⟨(⟨4 * a', by omega⟩, ⟨4 * b', by omega⟩), Finset.mem_univ _, ?_⟩
      rw [cell_two_pos]
      simp only [Nat.mul_div_cancel_left _ (by norm_num : 0 < 4)]
  rw [himg, Finset.card_product, Finset.card_image_of_injective _ Nat.cast_injective,
    Finset.card_range, sq]

lemma card_pt (q : ℕ) : Fintype.card (Pt q) = (16 * 2 ^ q) ^ 2 := by
  rw [Fintype.card_eq_nat_card]
  simp [Pt, side, sq]

/-- With `r = 2`, partners are never linked by the kernel: they are `8 ≥ 3r` apart. -/
lemma depA_partner (q : ℕ) (i : Pt q) : depA (gridΓ 2 (pos q)) i (partner q i) = 0 := by
  have hdis : Disjoint (gridΓ 2 (pos q) i) (gridΓ 2 (pos q) (partner q i)) := by
    rw [Finset.disjoint_left]
    intro c hci hcj
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hci
    obtain ⟨y', hy', hyc⟩ := Finset.mem_image.mp hcj
    have hd1 := (Finset.mem_filter.mp hy).2
    have hd2 := (Finset.mem_filter.mp hy').2
    have hcell : cell 2 (pos q y') = cell 2 (pos q y) := congrArg Subtype.val hyc
    have := dist_lt_of_dep (r := 2) (κ := 2 / 2) (by norm_num) (pos q i) (pos q (partner q i))
      (pos q y) (pos q y') hd1 hd2 hcell.symm
    rw [dist_partner] at this
    norm_num at this
  unfold depA
  simp only [hdis, ↓reduceIte]

/-! ### The coins and the conditional means -/

/-- The [fair-coin superpopulation](goal) at [stage `q`](hyp:q): one coin per unit. -/
noncomputable abbrev coins (q : ℕ) : FiniteDesign (Pt q → Bool) :=
  design (C := Pt q) (1 / 2) (by norm_num) (by norm_num)

/-- The [random potential outcomes](goal) `Yᵢ(d) = 1[dᵢ] · 1[ω(rep i)]`. -/
noncomputable def μR (q : ℕ) (ω : Pt q → Bool) (i : Pt q) (d : Pt q → Bool) : ℝ :=
  if d i then (if ω (rep q i) then 1 else 0) else 0

lemma gridClus_mem (r : ℝ) (hr : 0 ≤ r) (q : ℕ) (i : Pt q) :
    gridClus r (pos q) i ∈ gridΓ r (pos q) i :=
  Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; linarith⟩)

/-- The [conditional mean](goal) of unit `i` is its coin, `Z̃ᵢ = 1[ω(rep i)]`, for any grid
radius [`r ≥ 0`](hyp:hr). -/
lemma condMean_R (r : ℝ) (hr : 0 ≤ r) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (q : ℕ)
    (i : Pt q) (ω : Pt q → Bool) :
    condMean p hp0 hp1 (gridClus r (pos q)) (gridΓ r (pos q)) (μR q) i ω
      = if ω (rep q i) then 1 else 0 := by
  have h := condMean_direct p hp0 hp1 (gridClus r (pos q)) (gridΓ r (pos q))
    (fun ω k => if ω (rep q k) then (1 : ℝ) else 0) i (gridClus_mem r hr q i) ω
  exact h

/-- The centered coin `Xᵢ = 1[ω(rep i)] − 1/2`. -/
noncomputable def cX (q : ℕ) (i : Pt q) (ω : Pt q → Bool) : ℝ :=
  (if ω (rep q i) then 1 else 0) - 1 / 2

lemma E_cX (q : ℕ) (i : Pt q) : (coins q).E (cX q i) = 0 := by
  unfold cX
  rw [FiniteDesign.E_sub, FiniteDesign.E_const, E_ind]
  norm_num

lemma cX_dep (q : ℕ) (i : Pt q) (w w' : Pt q → Bool) (h : ∀ c ∈ ({rep q i} : Finset (Pt q)),
    w c = w' c) : cX q i w = cX q i w' := by
  unfold cX; rw [h _ (Finset.mem_singleton_self _)]

/-- **Second moments.** `E[XᵢXⱼ] = 1/4` if `i` and `j` share a coin, `0` otherwise. -/
lemma E_cX_mul (q : ℕ) (i j : Pt q) :
    (coins q).E (fun ω => cX q i ω * cX q j ω) = if rep q i = rep q j then 1 / 4 else 0 := by
  split_ifs with h
  · have hpt : ∀ ω, cX q i ω * cX q j ω = 1 / 4 := fun ω => by
      unfold cX; rw [← h]; split_ifs <;> norm_num
    rw [(coins q).E_congr hpt, FiniteDesign.E_const]
  · have hd : Disjoint ({rep q i} : Finset (Pt q)) {rep q j} := Finset.disjoint_singleton.mpr h
    have hcov : (coins q).Cov (cX q i) (cX q j) = 0 := by
      unfold coins design clusterDesign bernoulliDesign
      exact FiniteDesign.Cov_prod_disjoint_zero _ _ _ hd _ _ (cX_dep q i) (cX_dep q j)
    rw [FiniteDesign.Cov_eq, E_cX, E_cX] at hcov
    linarith

/-- Summing against the coin-sharing indicator picks out `i` and its partner. -/
lemma sum_rep_eq (q : ℕ) (i : Pt q) (w : Pt q → ℝ) :
    ∑ j, (if rep q i = rep q j then w j else 0) = w i + w (partner q i) := by
  rw [← Finset.sum_filter]
  have hf : univ.filter (fun j => rep q i = rep q j) = {i, partner q i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, rep_eq_iff]
  rw [hf, Finset.sum_pair (partner_ne q i).symm]

/-! ### Mixing -/

/-- **Finite-range dependence (SA.1 with `α̂(r) = 0` for `r > 8`).** For any
[sets of units `V`, `W` at cross distance `> 8`](hyp:h), the conditional means on `V` and on
`W` are independent. -/
theorem indep_sets (r : ℝ) (hr : 0 ≤ r) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (q : ℕ)
    (V W : Finset (Pt q)) (h : ∀ i ∈ V, ∀ k ∈ W, 8 < dist (pos q i) (pos q k)) :
    IndepFun (fun ω (i : V) => condMean p hp0 hp1 (gridClus r (pos q)) (gridΓ r (pos q)) (μR q)
        i ω)
      (fun ω (k : W) => condMean p hp0 hp1 (gridClus r (pos q)) (gridΓ r (pos q)) (μR q) k ω)
      (coins q).toMeasure := by
  have hd : Disjoint (V.image (rep q)) (W.image (rep q)) := by
    rw [Finset.disjoint_left]
    intro c hcV hcW
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hcV
    obtain ⟨k, hk, hik⟩ := Finset.mem_image.mp hcW
    have := dist_le_of_rep_eq q i k hik.symm
    linarith [h i hi k hk]
  unfold coins design clusterDesign bernoulliDesign
  refine indepFun_prodDesign_of_depends_on_disjoint_blocks _ hd _ _ (fun w w' hw => ?_)
    (fun w w' hw => ?_)
  · funext i
    simp only [condMean_R r hr]
    rw [hw _ (Finset.mem_image_of_mem _ i.2)]
  · funext k
    simp only [condMean_R r hr]
    rw [hw _ (Finset.mem_image_of_mem _ k.2)]

/-- Single units farther than `8` apart are independent. -/
theorem indep_units (r : ℝ) (hr : 0 ≤ r) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (q : ℕ)
    (i k : Pt q) (h : 8 < dist (pos q i) (pos q k)) :
    IndepFun (condMean p hp0 hp1 (gridClus r (pos q)) (gridΓ r (pos q)) (μR q) i)
      (condMean p hp0 hp1 (gridClus r (pos q)) (gridΓ r (pos q)) (μR q) k)
      (coins q).toMeasure := by
  have hd : Disjoint ({rep q i} : Finset (Pt q)) {rep q k} := by
    rw [Finset.disjoint_singleton]
    intro hik
    have := dist_le_of_rep_eq q i k hik
    linarith
  unfold coins design clusterDesign bernoulliDesign
  refine indepFun_prodDesign_of_depends_on_disjoint_blocks _ hd _ _ (fun w w' hw => ?_)
    (fun w w' hw => ?_)
  · simp only [condMean_R r hr]; rw [hw _ (Finset.mem_singleton_self _)]
  · simp only [condMean_R r hr]; rw [hw _ (Finset.mem_singleton_self _)]

/-- The [mixing coefficient](goal) `α̃(s) = 1[s ≤ 8]` of the model. -/
noncomputable def αR (s : ℝ) : ℝ := if s ≤ 8 then 1 else 0

lemma αR_nonneg (s : ℝ) : 0 ≤ αR s := by unfold αR; split_ifs <;> norm_num

lemma αR_anti : Antitone αR := by
  intro a b hab
  unfold αR
  by_cases hb : b ≤ 8
  · simp [hb, hab.trans hb]
  · simp only [hb, ↓reduceIte]; exact αR_nonneg a

lemma αR_sum (N : ℕ) : ∑ s ∈ Finset.range N, ((s : ℝ) + 1) * αR s ≤ 45 := by
  have e : ∀ s : ℕ, ((s : ℝ) + 1) * αR s = if s < 9 then (s : ℝ) + 1 else 0 := fun s => by
    unfold αR
    by_cases hs : s < 9
    · have : (s : ℝ) ≤ 8 := by exact_mod_cast Nat.lt_succ_iff.mp hs
      simp only [this, hs, ↓reduceIte, mul_one]
    · have : ¬ (s : ℝ) ≤ 8 := by
        push Not; exact_mod_cast (show 8 < s by omega)
      simp only [this, hs, ↓reduceIte, mul_zero]
  simp only [e]
  rw [← Finset.sum_filter]
  calc ∑ s ∈ (Finset.range N).filter (fun s => s < 9), ((s : ℝ) + 1)
      ≤ ∑ s ∈ Finset.range 9, ((s : ℝ) + 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun s hs => Finset.mem_range.mpr (Finset.mem_filter.mp hs).2)
          fun s _ _ => by positivity
    _ = 45 := by simp [Finset.sum_range_succ]; norm_num

/-- **Single-unit α-mixing.** `|P(Z̃ᵢ ∈ S, Z̃ₖ ∈ T) − P(Z̃ᵢ ∈ S) P(Z̃ₖ ∈ T)| ≤ α̃(ρᵢₖ)`. -/
theorem hmix_R (r : ℝ) (hr : 0 ≤ r) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (q : ℕ) (i k : Pt q)
    (S T : Set ℝ) (hS : MeasurableSet S) (hT : MeasurableSet T) :
    |(coins q).toMeasure.real
        (condMean p hp0 hp1 (gridClus r (pos q)) (gridΓ r (pos q)) (μR q) i ⁻¹' S
          ∩ condMean p hp0 hp1 (gridClus r (pos q)) (gridΓ r (pos q)) (μR q) k ⁻¹' T)
      - (coins q).toMeasure.real
          (condMean p hp0 hp1 (gridClus r (pos q)) (gridΓ r (pos q)) (μR q) i ⁻¹' S)
        * (coins q).toMeasure.real
          (condMean p hp0 hp1 (gridClus r (pos q)) (gridΓ r (pos q)) (μR q) k ⁻¹' T)|
      ≤ αR (dist (pos q i) (pos q k)) := by
  set Zi := condMean p hp0 hp1 (gridClus r (pos q)) (gridΓ r (pos q)) (μR q) i
  set Zk := condMean p hp0 hp1 (gridClus r (pos q)) (gridΓ r (pos q)) (μR q) k
  by_cases hd : dist (pos q i) (pos q k) ≤ 8
  · rw [αR]; simp only [hd, ↓reduceIte]; rw [abs_le]
    have h1 := measureReal_nonneg (μ := (coins q).toMeasure) (s := Zi ⁻¹' S ∩ Zk ⁻¹' T)
    have h2 := measureReal_le_one (μ := (coins q).toMeasure) (s := Zi ⁻¹' S ∩ Zk ⁻¹' T)
    have h3 := measureReal_nonneg (μ := (coins q).toMeasure) (s := Zi ⁻¹' S)
    have h4 := measureReal_le_one (μ := (coins q).toMeasure) (s := Zi ⁻¹' S)
    have h5 := measureReal_nonneg (μ := (coins q).toMeasure) (s := Zk ⁻¹' T)
    have h6 := measureReal_le_one (μ := (coins q).toMeasure) (s := Zk ⁻¹' T)
    constructor <;> nlinarith
  · push Not at hd
    rw [αR]; simp only [not_le.mpr hd, ↓reduceIte]
    have hind : IndepFun Zi Zk (coins q).toMeasure := indep_units r hr p hp0 hp1 q i k hd
    rw [measureReal_def, measureReal_def, measureReal_def,
      hind.measure_inter_preimage_eq_mul S T hS hT, ENNReal.toReal_mul, sub_self, abs_zero]

/-! ### The two moments -/

/-- The integrand of `E σ̃̂²` in the model, as a function of the coins. -/
lemma integral_kernel_R (r : ℝ) (hr : 0 ≤ r) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (q : ℕ) :
    ∫ ω, 1 / (Fintype.card (Pt q) : ℝ) * ∑ i, ∑ j, depA (gridΓ r (pos q)) i j *
        ((condMean p hp0 hp1 (gridClus r (pos q)) (gridΓ r (pos q)) (μR q) i ω - 1 / 2)
          * (condMean p hp0 hp1 (gridClus r (pos q)) (gridΓ r (pos q)) (μR q) j ω - 1 / 2))
        ∂(coins q).toMeasure
      = 1 / (Fintype.card (Pt q) : ℝ) * ∑ i, (1 + depA (gridΓ r (pos q)) i (partner q i)) / 4 := by
  simp only [condMean_R r hr]
  rw [← FiniteDesign.E_eq_integral, FiniteDesign.E_const_mul]
  congr 1
  rw [FiniteDesign.E_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [FiniteDesign.E_sum]
  have h : ∀ j, (coins q).E (fun ω => depA (gridΓ r (pos q)) i j *
      (((if ω (rep q i) then (1 : ℝ) else 0) - 1 / 2) * ((if ω (rep q j) then 1 else 0) - 1 / 2)))
      = if rep q i = rep q j then depA (gridΓ r (pos q)) i j * (1 / 4) else 0 := fun j => by
    rw [FiniteDesign.E_const_mul]
    have := E_cX_mul q i j
    simp only [cX] at this
    rw [this]; split_ifs <;> simp
  simp only [h]
  rw [sum_rep_eq q i (fun j => depA (gridΓ r (pos q)) i j * (1 / 4))]
  have hii : depA (gridΓ r (pos q)) i i = 1 := by
    unfold depA
    have : ¬ Disjoint (gridΓ r (pos q) i) (gridΓ r (pos q) i) :=
      Finset.not_disjoint_iff.mpr ⟨_, gridClus_mem r hr q i, gridClus_mem r hr q i⟩
    simp only [this, ↓reduceIte]
  rw [hii]; ring

/-- **SA.2(b) in the model.** `Var(n^{-1/2} ∑ Z̃ᵢ) = E[(1/n)(∑ (Z̃ᵢ − 1/2))²] = 1/2` at every
stage. -/
lemma integral_var_R (r : ℝ) (hr : 0 ≤ r) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (q : ℕ) :
    ∫ ω, 1 / (Fintype.card (Pt q) : ℝ) *
        (∑ i, (condMean p hp0 hp1 (gridClus r (pos q)) (gridΓ r (pos q)) (μR q) i ω - 1 / 2)) ^ 2
        ∂(coins q).toMeasure = 1 / 2 := by
  simp only [condMean_R r hr]
  rw [← FiniteDesign.E_eq_integral, FiniteDesign.E_const_mul]
  have hsq : ∀ ω : Pt q → Bool, (∑ i, ((if ω (rep q i) then (1 : ℝ) else 0) - 1 / 2)) ^ 2
      = ∑ i, ∑ j, cX q i ω * cX q j ω := fun ω => by
    rw [sq, Finset.sum_mul_sum]; rfl
  rw [(coins q).E_congr hsq, FiniteDesign.E_sum]
  simp only [FiniteDesign.E_sum, E_cX_mul]
  simp only [sum_rep_eq q _ (fun _ => (1 : ℝ) / 4)]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hn : (0 : ℝ) < Fintype.card (Pt q) := by rw [card_pt]; positivity
  field_simp
  ring

/-- **SA.2(a) in the model.** Every conditional mean has mean `1/2`. -/
lemma integral_condMean_R (r : ℝ) (hr : 0 ≤ r) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (q : ℕ)
    (i : Pt q) :
    ∫ ω, condMean p hp0 hp1 (gridClus r (pos q)) (gridΓ r (pos q)) (μR q) i ω
        ∂(coins q).toMeasure = 1 / 2 := by
  simp only [condMean_R r hr]
  rw [← FiniteDesign.E_eq_integral, E_ind]

lemma abs_μR_le (q : ℕ) (ω : Pt q → Bool) (k : Pt q) (d : Pt q → Bool) : |μR q ω k d| ≤ 1 := by
  unfold μR; split_ifs <;> simp

lemma measurable_μR (q : ℕ) (i : Pt q) (d : Pt q → Bool) :
    Measurable fun ω => μR q ω i d := measurable_of_countable _

/-- **The population region.** Units lie in the sup-ball of radius `Rₙ = side/2` about
`(side/2, side/2)`. -/
lemma pos_mem_region (q : ℕ) (i : Pt q) :
    dist (pos q i) (((side q : ℝ) / 2, (side q : ℝ) / 2)) ≤ (side q : ℝ) / 2 := by
  have hx' : (i.1 : ℕ) + 1 ≤ side q := i.1.isLt
  have hy' : (i.2 : ℕ) + 1 ≤ side q := i.2.isLt
  have hx : ((i.1 : ℕ) : ℝ) + 1 ≤ side q := by exact_mod_cast hx'
  have hy : ((i.2 : ℕ) : ℝ) + 1 ≤ side q := by exact_mod_cast hy'
  have h0x : (0 : ℝ) ≤ (i.1 : ℕ) := Nat.cast_nonneg _
  have h0y : (0 : ℝ) ≤ (i.2 : ℕ) := Nat.cast_nonneg _
  simp only [pos, Prod.dist_eq, Real.dist_eq]
  refine max_le ?_ ?_ <;> rw [abs_le] <;> constructor <;> linarith

/-- `√n` is the side length, so `Rₙ/√n = 1/2`. -/
lemma region_ratio (q : ℕ) :
    ((side q : ℝ) / 2) / Real.sqrt (Fintype.card (Pt q)) = 1 / 2 := by
  have hs : (0 : ℝ) < side q := by exact_mod_cast (show 0 < side q by rw [side_eq]; positivity)
  have hsq : Real.sqrt (Fintype.card (Pt q)) = side q := by
    rw [card_pt, ← side_eq]; push_cast; exact Real.sqrt_sq hs.le
  rw [hsq]; field_simp

end Reach

open Reach in
/-- **Counterexample to Theorem SA(a) as stated (Leung 2022, Section 7).** In the paired-coin
model with grid radius `r = 2` (cells of side 4, `κ = 1`), every hypothesis of Theorem SA
holds at every stage `q`:
* bounded outcomes `|Yᵢ(d)| ≤ 1` (Assumption 1) and `1`-separated units (Assumption 2);
* SA.1: sets of units at cross distance `> 8` are independent, so `ᾱ(u, v, r) = 0` for `r > 8`;
* SA.2(a): common mean `1/2`; SA.2(b): `Var(n^{-1/2} ∑ Z̃ᵢ) = 1/2 → σ̃² = 1/2`;
* the units lie in a sup-ball of radius `Rₙ` with `Rₙ/√n = 1/2`;
* `m_q = (4 · 2^q)² → ∞` clusters, `m_q ≤ n_q = (16 · 2^q)²`, `r = 2 > 1`.

Yet `E σ̃̂² = 1/4` at every stage, so `E σ̃̂² ↛ σ̃²`. The kernel `A` reaches only `3r = 6`,
while the model's dependence reaches `8`.

**Where the paper's proof breaks.** The proof of Theorem SA(a) uses Step 2 of Jenish's (2016)
Theorem 4 and claims that `a_{r,n} = max_{ρ(i,j) ∈ [r, r+1]} |Aᵢⱼ − 1|` "is in fact exactly zero
for `n` sufficiently large due to (Asw)". The lower kernel bound in (Asw) is `1{ρ(i,j) ≤ κₙ}`,
so that step needs `κₙ → ∞`. Here `κₙ = 1` and `a_{8,n} = 1` at every stage. This is an
omitted hypothesis: the paper evidently intends `mₙ = o(n)`, which Theorem 4 assumes and
which gives `κₙ → ∞` on the grid, and adding that one hypothesis repairs the theorem
(`tendsto_integral_hac_of_mixing`). -/
theorem hac_unbiased_fails_of_fixed_kappa (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    let Z := fun q => condMean p hp0 hp1 (gridClus 2 (pos q)) (gridΓ 2 (pos q)) (μR q)
    (∀ q ω k d, |μR q ω k d| ≤ 1)
    ∧ (∀ q (i j : Pt q), i ≠ j → 1 ≤ dist (pos q i) (pos q j))
    ∧ (∀ q (i : Pt q), dist (pos q i) (((side q : ℝ) / 2, (side q : ℝ) / 2)) ≤ (side q : ℝ) / 2)
    ∧ (∀ q, ((side q : ℝ) / 2) / Real.sqrt (Fintype.card (Pt q)) = 1 / 2)
    ∧ (1 : ℝ) < 2
    ∧ (∀ q (V W : Finset (Pt q)), (∀ i ∈ V, ∀ k ∈ W, 8 < dist (pos q i) (pos q k)) →
        IndepFun (fun ω (i : V) => Z q i ω) (fun ω (k : W) => Z q k ω) (coins q).toMeasure)
    ∧ (∀ q i, ∫ ω, Z q i ω ∂(coins q).toMeasure = 1 / 2)
    ∧ (∀ q, ∫ ω, 1 / (Fintype.card (Pt q) : ℝ) * (∑ i, (Z q i ω - 1 / 2)) ^ 2
        ∂(coins q).toMeasure = 1 / 2)
    ∧ (∀ q, (cells 2 (pos q)).card = (4 * 2 ^ q) ^ 2 ∧ Fintype.card (Pt q) = (16 * 2 ^ q) ^ 2)
    ∧ (∀ q, ∫ ω, 1 / (Fintype.card (Pt q) : ℝ) * ∑ i, ∑ j, depA (gridΓ 2 (pos q)) i j *
        ((Z q i ω - 1 / 2) * (Z q j ω - 1 / 2)) ∂(coins q).toMeasure = 1 / 4)
    ∧ ¬ Tendsto (fun q => ∫ ω, 1 / (Fintype.card (Pt q) : ℝ) * ∑ i, ∑ j,
        depA (gridΓ 2 (pos q)) i j * ((Z q i ω - 1 / 2) * (Z q j ω - 1 / 2))
        ∂(coins q).toMeasure) atTop (𝓝 (1 / 2)) := by
  intro Z
  have hE : ∀ q, ∫ ω, 1 / (Fintype.card (Pt q) : ℝ) * ∑ i, ∑ j, depA (gridΓ 2 (pos q)) i j *
      ((Z q i ω - 1 / 2) * (Z q j ω - 1 / 2)) ∂(coins q).toMeasure = 1 / 4 := by
    intro q
    simp only [Z]
    rw [integral_kernel_R 2 (by norm_num) p hp0 hp1 q]
    simp only [depA_partner, add_zero]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hn : (0 : ℝ) < Fintype.card (Pt q) := by rw [card_pt]; positivity
    field_simp
  refine ⟨abs_μR_le, sep, pos_mem_region, region_ratio, by norm_num, fun q V W h =>
    indep_sets 2 (by norm_num) p hp0 hp1 q V W h,
    fun q i => integral_condMean_R 2 (by norm_num) p hp0 hp1 q i,
    fun q => integral_var_R 2 (by norm_num) p hp0 hp1 q,
    fun q => ⟨card_cells_two q, card_pt q⟩, hE, ?_⟩
  intro hT
  have h14 : Tendsto (fun q => ∫ ω, 1 / (Fintype.card (Pt q) : ℝ) * ∑ i, ∑ j,
      depA (gridΓ 2 (pos q)) i j * ((Z q i ω - 1 / 2) * (Z q j ω - 1 / 2))
      ∂(coins q).toMeasure) atTop (𝓝 (1 / 4)) := by
    simp only [hE]; exact tendsto_const_nhds
  have := tendsto_nhds_unique hT h14
  norm_num at this

end ExperimentLib.Leung

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.Leung

@[deprecated (since := "2026-12-13")]
alias leung_theoremSA_a_counterexample := hac_unbiased_fails_of_fixed_kappa

end ExperimentLib.Leung
