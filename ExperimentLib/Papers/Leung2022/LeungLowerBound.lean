/-
M13d: a repaired proof of Theorem 2 (the lower bound) of Leung (2022), "Rate-optimal
cluster-randomized designs for spatial interference", Annals of Statistics 50(5), arXiv 2111.04219.

The supplement's construction gates the outcome on the whole `rₙ/2`-ball being treated,
`Yᵢ(d) = (∏_{j ∈ Q(i, rₙ/2)} dⱼ) · ∑ₛ |ψ'(s)| shareₛ(d)`, so flipping one unit inside the ball
moves `Yᵢ` by an `O(1)` amount and Assumption 3 fails at every `s < rₙ/2`
(`gate_interference_lower` in `ExperimentLib/Papers/Leung2022/Leung.lean`). Here the gate is dropped
and the outcome is linear, `Yᵢ(d) = 1 + ε ∑ⱼ Bᵢⱼ dⱼ`, with the *ring weights*

  `Bᵢⱼ = (ψ(t) − ψ(t+1)) / #{k : ρ(i,k) = t}`,  `t = ρ(i,j) = ⌈dist(i,j)⌉`.

Ring `t` carries total mass `ψ(t) − ψ(t+1)`, so the mass beyond radius `s` telescopes to at most
`ψ(⌈s⌉) ≤ ψ(s)`: Assumption 3 holds with `ψ` itself (`interference_ringB`). Results:

* (A) `interference_ringB`, `abs_ringOut_sub_le`, `abs_ringOut_le`: the repaired outcome is
  bounded and satisfies Assumption 3 with `ψ`, for any positions in the plane.
* (B) `abs_bias_ringOut_ge`: on the lattice `{0,…,L−1}²`, `L = 2rk`, with Leung's grid design
  (cells of side `2r`, `κ = r/2`), `|bias| ≥ (ε/4) (ψ(2r − ⌊r/2⌋) − ψ(rk + 1))`. A quarter of
  the units are *interior* (their `r/2`-ball stays in their cell), and every interior unit loses
  all rings from `2r − ⌊r/2⌋ ≤ ⌊3r/2⌋ + 1` out to `rk = L/2`.
* (C) `var_const_ge`: for `Y ≡ 1` every covariance `Cov(Zᵢ, Zⱼ)` is nonnegative (Harris) and
  interior units of a common cell have identical summands, so `Var(θ̂) ≥ 1/(16 k² p(1−p))`.
  `var_add_ge` (`Var(X + εL) ≥ Var X / 2 − ε² Var L`) and Theorem 1 (`expHat_bias_var_le`) for the
  linear part then give `Var(θ̂) ≥ 1/(64 m p(1−p))` for small explicit `ε`.
* `ringOut_bias_var_ge`: there are outcomes satisfying Assumptions 1 and 3 whose bias is at least
  `c₁ (ψ(2r − ⌊r/2⌋) − ψ(rk+1))` and whose variance is at least `c₂/m`, `m = k²` clusters,
  with explicit `c₁, c₂ > 0` depending only on `p`, `ψ(0)` and a bound on `∑ₛ (s+1) ψ(s/6)`.
-/
module

public import ExperimentLib.Papers.Leung2022.LeungGrid
public import ExperimentLib.Core.Probability.Harris
@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib.Leung

/-! ### (A) The ring-weight construction satisfies Assumption 3 -/

section Rings

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The [ring index](goal) `⌈dist(i, j)⌉` of [unit `j`](hyp:j) seen from [unit `i`](hyp:i).
On an integer lattice it is the sup-distance itself. -/
noncomputable def ringIdx (pos : U → ℝ × ℝ) (i j : U) : ℕ := ⌈dist (pos i) (pos j)⌉₊

/-- The [mass of ring `t`](goal), `ψ(t) − ψ(t+1)`. -/
def ringW (ψ : ℝ → ℝ) (t : ℕ) : ℝ := ψ t - ψ ((t : ℝ) + 1)

/-- The [repaired interference matrix](goal): ring `t` of unit `i` shares the mass
`ψ(t) − ψ(t+1)` equally among its units. -/
noncomputable def ringB (ψ : ℝ → ℝ) (pos : U → ℝ × ℝ) (i j : U) : ℝ :=
  ringW ψ (ringIdx pos i j) / ((univ.filter fun k => ringIdx pos i k = ringIdx pos i j).card : ℝ)

/-- The [repaired Theorem 2 outcome](goal) `Yᵢ(d) = 1 + ε ∑ⱼ Bᵢⱼ dⱼ` with [a scale
`ε`](hyp:ε). -/
noncomputable def ringOut (ψ : ℝ → ℝ) (pos : U → ℝ × ℝ) (ε : ℝ) : U → (U → Bool) → ℝ :=
  linB (fun _ => 1) (fun i j => ε * ringB ψ pos i j)

lemma ringW_nonneg {ψ : ℝ → ℝ} (hanti : Antitone ψ) (t : ℕ) : 0 ≤ ringW ψ t :=
  sub_nonneg.mpr (hanti (by linarith))

omit [DecidableEq U] in
lemma ringB_nonneg {ψ : ℝ → ℝ} (hanti : Antitone ψ) (pos : U → ℝ × ℝ) (i j : U) :
    0 ≤ ringB ψ pos i j :=
  div_nonneg (ringW_nonneg hanti _) (Nat.cast_nonneg _)

/-- Ring masses telescope: `∑_{a ≤ t < b} (ψ(t) − ψ(t+1)) = ψ(a) − ψ(b)`. -/
lemma sum_Ico_ringW (ψ : ℝ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ t ∈ Ico a b, ringW ψ t = ψ a - ψ b := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, Finset.sum_Ico_succ_top (by omega), ih (by omega), ringW]
    push_cast; ring

omit [DecidableEq U] in
/-- The mass of the units whose ring index satisfies [a predicate `P`](hyp:P) is the sum of the
ring masses over the occupied rings satisfying `P`. -/
lemma sum_filter_ringB (ψ : ℝ → ℝ) (pos : U → ℝ × ℝ) (i : U) (P : ℕ → Prop)
    [DecidablePred P] :
    ∑ j ∈ univ.filter (fun j => P (ringIdx pos i j)), ringB ψ pos i j
      = ∑ t ∈ (univ.image (ringIdx pos i)).filter P, ringW ψ t := by
  rw [Finset.filter_image, Finset.sum_image' (fun j => ringB ψ pos i j)]
  intro c hc
  have hPc := (Finset.mem_filter.mp hc).2
  have hset : ((univ.filter fun j => P (ringIdx pos i j)).filter
      fun x => ringIdx pos i x = ringIdx pos i c)
      = univ.filter fun x => ringIdx pos i x = ringIdx pos i c := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro h; rw [h]; exact hPc
  rw [hset, Finset.sum_congr rfl (fun x hx => by
    rw [ringB, (Finset.mem_filter.mp hx).2]), Finset.sum_const, nsmul_eq_mul]
  have hne : ((univ.filter fun x => ringIdx pos i x = ringIdx pos i c).card : ℝ) ≠ 0 := by
    have : 0 < (univ.filter fun x => ringIdx pos i x = ringIdx pos i c).card :=
      Finset.card_pos.mpr ⟨c, by simp⟩
    positivity
  field_simp

omit [DecidableEq U] in
/-- **Tail mass.** The units at ring index at least [`T`](hyp:T) carry total mass at most
`ψ(T)`, for [`ψ` nonnegative and nonincreasing](hyp:hψ0,hanti). -/
theorem tail_ringB_le {ψ : ℝ → ℝ} (hψ0 : ∀ s, 0 ≤ ψ s) (hanti : Antitone ψ)
    (pos : U → ℝ × ℝ) (i : U) (T : ℕ) :
    ∑ j ∈ univ.filter (fun j => T ≤ ringIdx pos i j), ringB ψ pos i j ≤ ψ T := by
  rw [sum_filter_ringB]
  set M := univ.sup (ringIdx pos i)
  have hsub : (univ.image (ringIdx pos i)).filter (T ≤ ·) ⊆ Ico T (M + 1) := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht1
    exact Finset.mem_Ico.mpr ⟨ht2, Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ j))⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ => ringW_nonneg hanti t).trans ?_
  by_cases hT : T ≤ M + 1
  · rw [sum_Ico_ringW ψ hT]; linarith [hψ0 ((M + 1 : ℕ) : ℝ)]
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]; exact hψ0 _

omit [DecidableEq U] in
/-- **Ring mass lower bound.** If [every ring `a ≤ t < b` around `i` is
occupied](hyp:hocc), the units at ring index at least `a` carry mass at least `ψ(a) − ψ(b)`. -/
theorem tail_ringB_ge {ψ : ℝ → ℝ} (hanti : Antitone ψ) (pos : U → ℝ × ℝ) (i : U) (a b : ℕ)
    (hocc : ∀ t, a ≤ t → t < b → ∃ j, ringIdx pos i j = t) :
    ψ a - ψ b ≤ ∑ j ∈ univ.filter (fun j => a ≤ ringIdx pos i j), ringB ψ pos i j := by
  have h0 : 0 ≤ ∑ j ∈ univ.filter (fun j => a ≤ ringIdx pos i j), ringB ψ pos i j :=
    Finset.sum_nonneg fun j _ => ringB_nonneg hanti pos i j
  by_cases hab : a ≤ b
  · rw [sum_filter_ringB, ← sum_Ico_ringW ψ hab]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => ?_)
      fun t _ _ => ringW_nonneg hanti t
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp ht
    obtain ⟨j, hj⟩ := hocc t h1 h2
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩, h1⟩
  · have : ψ a ≤ ψ b := hanti (by exact_mod_cast (by omega : b ≤ a))
    linarith

omit [DecidableEq U] in
/-- Each unit's total interference mass is at most `ψ(0)`. -/
theorem sum_ringB_le {ψ : ℝ → ℝ} (hψ0 : ∀ s, 0 ≤ ψ s) (hanti : Antitone ψ)
    (pos : U → ℝ × ℝ) (i : U) : ∑ j, ringB ψ pos i j ≤ ψ 0 := by
  have h := tail_ringB_le hψ0 hanti pos i 0
  rw [Finset.filter_true_of_mem (fun j _ => Nat.zero_le _)] at h
  simpa using h

/-- **Assumption 3 for the ring weights.** For [`ψ` nonnegative and
nonincreasing](hyp:hψ0,hanti), [a scale `ε ≥ 0`](hyp:hε) and any baseline, if [two assignments
agree on the units within `s` of `i`](hyp:hd), the linear outcome with interference matrix
`ε B` moves by at most `ε ψ(⌈s⌉)`. -/
theorem interference_ringB {ψ : ℝ → ℝ} (hψ0 : ∀ s, 0 ≤ ψ s) (hanti : Antitone ψ)
    (pos : U → ℝ × ℝ) (a : U → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (i : U) (s : ℝ) (d d' : U → Bool)
    (hd : ∀ j ∈ ballU pos i s, d j = d' j) :
    |linB a (fun i j => ε * ringB ψ pos i j) i d - linB a (fun i j => ε * ringB ψ pos i j) i d'|
      ≤ ε * ψ (⌈s⌉₊ : ℝ) := by
  refine (interference_linB a _ i _ d d' hd).trans ?_
  have hle : (∑ j, if j ∈ ballU pos i s then 0 else |ε * ringB ψ pos i j|)
      ≤ ∑ j, if ⌈s⌉₊ ≤ ringIdx pos i j then ε * ringB ψ pos i j else 0 := by
    refine Finset.sum_le_sum fun j _ => ?_
    have hB := mul_nonneg hε (ringB_nonneg hanti pos i j)
    by_cases hj : j ∈ ballU pos i s
    · rw [if_pos hj]; split_ifs <;> linarith
    · have hfar : s < dist (pos i) (pos j) := by
        simp only [ballU, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hj; exact hj
      rw [if_neg hj, if_pos (show ⌈s⌉₊ ≤ ringIdx pos i j from Nat.ceil_mono hfar.le),
        abs_of_nonneg hB]
  refine hle.trans ?_
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (tail_ringB_le hψ0 hanti pos i _) hε

/-- **(A) Assumption 3 with `ψ` itself.** For [`0 ≤ ε ≤ 1`](hyp:hε0,hε1), the repaired
outcome `1 + ε ∑ⱼ Bᵢⱼ dⱼ` satisfies Leung's Assumption 3 with the given `ψ`, at every radius. -/
theorem abs_ringOut_sub_le {ψ : ℝ → ℝ} (hψ0 : ∀ s, 0 ≤ ψ s) (hanti : Antitone ψ)
    (pos : U → ℝ × ℝ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (i : U) (s : ℝ) (d d' : U → Bool)
    (hd : ∀ j ∈ ballU pos i s, d j = d' j) :
    |ringOut ψ pos ε i d - ringOut ψ pos ε i d'| ≤ ψ s := by
  refine (interference_ringB hψ0 hanti pos _ hε0 i s d d' hd).trans ?_
  have h1 : ψ (⌈s⌉₊ : ℝ) ≤ ψ s := hanti (Nat.le_ceil s)
  have h2 := hψ0 (⌈s⌉₊ : ℝ)
  nlinarith

omit [DecidableEq U] in
/-- The linear part `∑ⱼ Bᵢⱼ dⱼ` lies in `[0, ψ(0)]`. -/
lemma linB_ringB_mem {ψ : ℝ → ℝ} (hψ0 : ∀ s, 0 ≤ ψ s) (hanti : Antitone ψ)
    (pos : U → ℝ × ℝ) (i : U) (d : U → Bool) :
    0 ≤ ∑ j, ringB ψ pos i j * (if d j then (1 : ℝ) else 0) ∧
      ∑ j, ringB ψ pos i j * (if d j then (1 : ℝ) else 0) ≤ ψ 0 := by
  constructor
  · exact Finset.sum_nonneg fun j _ =>
      mul_nonneg (ringB_nonneg hanti pos i j) (by split_ifs <;> norm_num)
  · refine le_trans (Finset.sum_le_sum fun j _ => ?_) (sum_ringB_le hψ0 hanti pos i)
    have := ringB_nonneg hanti pos i j
    split_ifs <;> linarith

omit [DecidableEq U] in
/-- **(A) Assumption 1.** For [`0 ≤ ε ≤ 1`](hyp:hε0,hε1) the repaired outcome lies in
`[1, 1 + ψ(0)]`. -/
theorem abs_ringOut_le {ψ : ℝ → ℝ} (hψ0 : ∀ s, 0 ≤ ψ s) (hanti : Antitone ψ)
    (pos : U → ℝ × ℝ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (i : U) (d : U → Bool) :
    |ringOut ψ pos ε i d| ≤ 1 + ψ 0 := by
  obtain ⟨h0, h1⟩ := linB_ringB_mem hψ0 hanti pos i d
  have e : ringOut ψ pos ε i d = 1 + ε * ∑ j, ringB ψ pos i j * (if d j then (1 : ℝ) else 0) := by
    simp only [ringOut, linB, Finset.mul_sum, mul_assoc]
  rw [e, abs_of_nonneg (by positivity)]
  have := hψ0 0
  nlinarith

end Rings

/-! ### (B) The lattice population and the bias lower bound -/

section Lattice

/-- The [lattice population](goal) `{0,…,L−1}²`. -/
abbrev Lat (L : ℕ) := Fin L × Fin L

/-- The [plane position](goal) of a lattice unit. -/
def latPos (L : ℕ) (u : Lat L) : ℝ × ℝ := (((u.1 : ℕ) : ℝ), ((u.2 : ℕ) : ℝ))

/-- The [sup-distance between two lattice units](goal), as a natural number. -/
def latD (L : ℕ) (u v : Lat L) : ℕ :=
  max (((u.1 : ℕ) : ℤ) - ((v.1 : ℕ) : ℤ)).natAbs (((u.2 : ℕ) : ℤ) - ((v.2 : ℕ) : ℤ)).natAbs

lemma dist_latPos (L : ℕ) (u v : Lat L) :
    dist (latPos L u) (latPos L v) = (latD L u v : ℝ) := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  simp only [latPos, latD, Nat.cast_max, Nat.cast_natAbs, Int.cast_abs, Int.cast_sub,
    Int.cast_natCast]

/-- On the lattice the ring index is the sup-distance. -/
lemma ringIdx_lat (L : ℕ) (u v : Lat L) : ringIdx (latPos L) u v = latD L u v := by
  rw [ringIdx, dist_latPos, Nat.ceil_natCast]

lemma floor_natCast_div' (a N : ℕ) (hN : 0 < N) :
    ⌊(a : ℝ) / (N : ℝ)⌋ = ((a / N : ℕ) : ℤ) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [Int.floor_eq_iff]
  constructor
  · rw [le_div_iff₀ hN']
    have : a / N * N ≤ a := Nat.div_mul_le_self a N
    exact_mod_cast this
  · rw [div_lt_iff₀ hN']
    have : a < (a / N + 1) * N := by
      rw [add_mul, one_mul]
      have := Nat.div_add_mod' a N
      have := Nat.mod_lt a hN
      omega
    exact_mod_cast this

/-- The grid cell of a lattice unit is given by integer division of its coordinates. -/
lemma cell_latPos (L r : ℕ) (hr : 0 < r) (u : Lat L) :
    cell (r : ℝ) (latPos L u)
      = ((((u.1 : ℕ) / (2 * r) : ℕ) : ℤ), (((u.2 : ℕ) / (2 * r) : ℕ) : ℤ)) := by
  have h2 : (2 * (r : ℝ)) = ((2 * r : ℕ) : ℝ) := by push_cast; ring
  simp only [cell, latPos, h2, floor_natCast_div' _ _ (by omega : 0 < 2 * r)]

lemma gridClus_lat_eq (L r : ℕ) (hr : 0 < r) (u v : Lat L) :
    gridClus (r : ℝ) (latPos L) u = gridClus (r : ℝ) (latPos L) v ↔
      (u.1 : ℕ) / (2 * r) = (v.1 : ℕ) / (2 * r) ∧ (u.2 : ℕ) / (2 * r) = (v.2 : ℕ) / (2 * r) := by
  rw [Subtype.ext_iff]
  show cell (r : ℝ) (latPos L u) = cell (r : ℝ) (latPos L v) ↔ _
  rw [cell_latPos L r hr, cell_latPos L r hr, Prod.mk.injEq, Nat.cast_inj, Nat.cast_inj]

/-- An [interior coordinate](goal): its offset in its block of width `2r` is at least `⌊r/2⌋`
from both ends, so the `r/2`-neighborhood stays in the block. -/
abbrev intC (r a : ℕ) : Prop := r / 2 ≤ a % (2 * r) ∧ a % (2 * r) + r / 2 < 2 * r

lemma div_eq_of_near {r a a' : ℕ} (ha : intC r a) (h : ((a' : ℤ) - a).natAbs ≤ r / 2) :
    a' / (2 * r) = a / (2 * r) := by
  have h1 := Nat.div_add_mod' a (2 * r)
  obtain ⟨ha1, ha2⟩ := ha
  apply Nat.div_eq_of_lt_le
  · omega
  · rw [add_mul, one_mul]; omega

lemma natAbs_le_of_div_eq {r a a' : ℕ} (hr : 0 < r) (ha : intC r a)
    (h : a' / (2 * r) = a / (2 * r)) : ((a' : ℤ) - a).natAbs ≤ 2 * r - 1 - r / 2 := by
  have h1 := Nat.div_add_mod' a (2 * r)
  have h2 := Nat.div_add_mod' a' (2 * r)
  have h3 := Nat.mod_lt a' (by omega : 0 < 2 * r)
  rw [h] at h2
  obtain ⟨ha1, ha2⟩ := ha
  omega

/-- Every ring of radius `t ≤ L/2` around any lattice unit is occupied. -/
lemma exists_latD (L : ℕ) (u : Lat L) (t : ℕ) (ht : 2 * t ≤ L) : ∃ v, latD L u v = t := by
  have hu := u.1.isLt
  by_cases hlt : (u.1 : ℕ) + t < L
  · exact ⟨(⟨(u.1 : ℕ) + t, hlt⟩, u.2), by simp only [latD]; omega⟩
  · exact ⟨(⟨(u.1 : ℕ) - t, by omega⟩, u.2), by simp only [latD]; omega⟩

/-- An interior unit (both coordinates interior) watches only its own cluster. -/
lemma gridΓ_interior (r k : ℕ) (hr : 0 < r) (i : Lat (2 * r * k))
    (hi : intC r i.1 ∧ intC r i.2) :
    gridΓ (r : ℝ) (latPos (2 * r * k)) i = {gridClus (r : ℝ) (latPos (2 * r * k)) i} := by
  unfold gridΓ ballC
  rw [Finset.eq_singleton_iff_unique_mem]
  refine ⟨Finset.mem_image_of_mem _ ?_, fun c hc => ?_⟩
  · simp only [ballU, Finset.mem_filter, Finset.mem_univ, true_and, dist_self]; positivity
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hc
    have hd : dist (latPos (2 * r * k) i) (latPos (2 * r * k) u) ≤ (r : ℝ) / 2 :=
      (Finset.mem_filter.mp hu).2
    rw [dist_latPos] at hd
    have hd2 : 2 * latD (2 * r * k) i u ≤ r := by
      have : ((2 * latD (2 * r * k) i u : ℕ) : ℝ) ≤ r := by push_cast; linarith
      exact_mod_cast this
    rw [gridClus_lat_eq _ r hr]
    simp only [latD] at hd2
    exact ⟨div_eq_of_near hi.1 (by omega), div_eq_of_near hi.2 (by omega)⟩

/-- An interior unit does not watch the cluster of any unit at sup-distance at least
`2r − ⌊r/2⌋`. -/
lemma not_mem_gridΓ (r k : ℕ) (hr : 0 < r) (i : Lat (2 * r * k))
    (hi : intC r i.1 ∧ intC r i.2) (j : Lat (2 * r * k))
    (hj : 2 * r - r / 2 ≤ latD (2 * r * k) i j) :
    gridClus (r : ℝ) (latPos (2 * r * k)) j ∉ gridΓ (r : ℝ) (latPos (2 * r * k)) i := by
  rw [gridΓ_interior r k hr i hi, Finset.mem_singleton, gridClus_lat_eq _ r hr]
  rintro ⟨h1, h2⟩
  have e1 := natAbs_le_of_div_eq hr hi.1 h1
  have e2 := natAbs_le_of_div_eq hr hi.2 h2
  simp only [latD] at hj
  omega

/-- Each block of width `2r` contains at least `r` interior coordinates. -/
lemma card_block (r k q : ℕ) (hr : 0 < r) (hq : q < k) :
    r ≤ (univ.filter (fun a : Fin (2 * r * k) => intC r a ∧ (a : ℕ) / (2 * r) = q)).card := by
  have hL : 0 < 2 * r * k := Nat.mul_pos (by omega) (by omega)
  have hmul : 2 * r * q + 2 * r ≤ 2 * r * k := by
    have := Nat.mul_le_mul_left (2 * r) (show q + 1 ≤ k by omega)
    rw [mul_add, mul_one] at this; exact this
  let f : ℕ → Fin (2 * r * k) := fun s => ⟨(r / 2 + s + 2 * r * q) % (2 * r * k), Nat.mod_lt _ hL⟩
  have hval : ∀ s, s < 2 * r - 2 * (r / 2) → ((f s : Fin _) : ℕ) = r / 2 + s + 2 * r * q := by
    intro s hs; exact Nat.mod_eq_of_lt (by omega)
  calc r ≤ (range (2 * r - 2 * (r / 2))).card := by rw [card_range]; omega
    _ ≤ _ := by
      refine Finset.card_le_card_of_injOn f (fun s hs => ?_) (fun s hs s' hs' h => ?_)
      · have hs2 : s < 2 * r - 2 * (r / 2) := Finset.mem_range.mp (Finset.mem_coe.mp hs)
        rw [Finset.mem_coe, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [hval s hs2]
        have hlt : r / 2 + s < 2 * r := by omega
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]; omega
        · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]; omega
        · rw [Nat.add_mul_div_left _ _ (by omega : 0 < 2 * r), Nat.div_eq_of_lt hlt, zero_add]
      · have e := congrArg Fin.val h
        rw [hval s (Finset.mem_range.mp (Finset.mem_coe.mp hs)),
          hval s' (Finset.mem_range.mp (Finset.mem_coe.mp hs'))] at e
        omega

/-- At least `k r` of the `2 r k` coordinates are interior. -/
lemma card_int (r k : ℕ) (hr : 0 < r) :
    k * r ≤ (univ.filter (fun a : Fin (2 * r * k) => intC r a)).card := by
  have hmaps : Set.MapsTo (fun a : Fin (2 * r * k) => (a : ℕ) / (2 * r))
      ↑(univ.filter (fun a : Fin (2 * r * k) => intC r a)) ↑(range k) := by
    intro a _
    rw [Finset.mem_coe, Finset.mem_range]
    exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [Nat.mul_comm k (2 * r)]; exact a.isLt)
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  calc k * r = ∑ _q ∈ range k, r := by rw [sum_const, card_range, smul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum fun q hq => by
        rw [Finset.filter_filter]; exact card_block r k q hr (Finset.mem_range.mp hq)

/-- The [interior units](goal): both coordinates interior. -/
def intSet (r k : ℕ) : Finset (Lat (2 * r * k)) := univ.filter fun u => intC r u.1 ∧ intC r u.2

/-- The [interior units in the cell of `i`](goal). -/
def cellSet (r k : ℕ) (i : Lat (2 * r * k)) : Finset (Lat (2 * r * k)) :=
  univ.filter fun v => (intC r v.1 ∧ (v.1 : ℕ) / (2 * r) = (i.1 : ℕ) / (2 * r)) ∧
    (intC r v.2 ∧ (v.2 : ℕ) / (2 * r) = (i.2 : ℕ) / (2 * r))

/-- At least a quarter of the units are interior: `#interior ≥ (k r)² = n/4`. -/
lemma card_intSet (r k : ℕ) (hr : 0 < r) : (k * r) ^ 2 ≤ (intSet r k).card := by
  have : intSet r k = (univ.filter fun a : Fin (2 * r * k) => intC r a) ×ˢ
      (univ.filter fun a : Fin (2 * r * k) => intC r a) := by
    ext u
    simp only [intSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
  rw [this, card_product, sq]
  exact Nat.mul_le_mul (card_int r k hr) (card_int r k hr)

/-- Each cell holds at least `r²` interior units. -/
lemma card_cellSet (r k : ℕ) (hr : 0 < r) (i : Lat (2 * r * k)) :
    r ^ 2 ≤ (cellSet r k i).card := by
  have hq : ∀ a : Fin (2 * r * k), (a : ℕ) / (2 * r) < k := fun a =>
    (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [Nat.mul_comm k (2 * r)]; exact a.isLt)
  have : cellSet r k i =
      (univ.filter fun a : Fin (2 * r * k) => intC r a ∧ (a : ℕ) / (2 * r) = (i.1 : ℕ) / (2 * r)) ×ˢ
      (univ.filter fun a : Fin (2 * r * k) =>
      intC r a ∧ (a : ℕ) / (2 * r) = (i.2 : ℕ) / (2 * r)) := by
    ext u
    simp only [cellSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
  rw [this, card_product, sq]
  exact Nat.mul_le_mul (card_block r k _ hr (hq i.1)) (card_block r k _ hr (hq i.2))

lemma card_lat (L : ℕ) : (Fintype.card (Lat L) : ℝ) = (L : ℝ) ^ 2 := by
  simp [Fintype.card_prod, Fintype.card_fin, sq]

/-- **(B) Bias lower bound.** On the lattice `{0,…,2rk−1}²` with Leung's grid design (cells of
side `2r`, exposure radius `r/2`), [`r ≥ 1`, `k ≥ 1`](hyp:hr,hk), [`p ∈ (0,1)`](hyp:hp0,hp1),
[`ψ` nonincreasing](hyp:hanti) and [`ε ≥ 0`](hyp:hε), the repaired outcome
has absolute bias at least `(ε/4) (ψ(2r − ⌊r/2⌋) − ψ(rk + 1))`. Note
`2r − ⌊r/2⌋ = ⌈3r/2⌉ ≤ ⌊3r/2⌋ + 1`. -/
theorem abs_bias_ringOut_ge (r k : ℕ) (hr : 0 < r) (hk : 0 < k) (p : ℝ) (hp0 : 0 < p)
    (hp1 : p < 1) {ψ : ℝ → ℝ} (hanti : Antitone ψ) {ε : ℝ} (hε : 0 ≤ ε) :
    ε / 4 * (ψ ((2 * r - r / 2 : ℕ) : ℝ) - ψ ((r * k + 1 : ℕ) : ℝ))
      ≤ |(design (C := cells (r : ℝ) (latPos (2 * r * k))) p hp0.le hp1.le).E
          (expHat p (gridClus (r : ℝ) (latPos (2 * r * k))) (gridΓ (r : ℝ) (latPos (2 * r * k)))
            (ringOut ψ (latPos (2 * r * k)) ε)) - gate (ringOut ψ (latPos (2 * r * k)) ε)| := by
  have hS0 : ∀ i : Lat (2 * r * k), 0 ≤ ∑ j, (if gridClus (r : ℝ) (latPos (2 * r * k)) j ∈
      gridΓ (r : ℝ) (latPos (2 * r * k)) i then 0 else ε * ringB ψ (latPos (2 * r * k)) i j) :=
    fun i => Finset.sum_nonneg fun j _ => by
      split_ifs
      · exact le_rfl
      · exact mul_nonneg hε (ringB_nonneg hanti _ i j)
  have hSI : ∀ i ∈ intSet r k,
      ε * (ψ ((2 * r - r / 2 : ℕ) : ℝ) - ψ ((r * k + 1 : ℕ) : ℝ))
        ≤ ∑ j, (if gridClus (r : ℝ) (latPos (2 * r * k)) j ∈
          gridΓ (r : ℝ) (latPos (2 * r * k)) i then 0 else ε
            * ringB ψ (latPos (2 * r * k)) i j) := by
    intro i hi
    have hi' : intC r i.1 ∧ intC r i.2 := (Finset.mem_filter.mp hi).2
    have hocc : ∀ t, 2 * r - r / 2 ≤ t → t < r * k + 1 →
        ∃ j, ringIdx (latPos (2 * r * k)) i j = t := by
      intro t _ ht
      obtain ⟨j, hj⟩ := exists_latD (2 * r * k) i t (by rw [Nat.mul_assoc]; omega)
      exact ⟨j, by rw [ringIdx_lat]; exact hj⟩
    have hlow := tail_ringB_ge hanti (latPos (2 * r * k)) i _ _ hocc
    calc ε * (ψ ((2 * r - r / 2 : ℕ) : ℝ) - ψ ((r * k + 1 : ℕ) : ℝ))
        ≤ ε * ∑ j ∈ univ.filter (fun j => 2 * r - r / 2 ≤ ringIdx (latPos (2 * r * k)) i j),
            ringB ψ (latPos (2 * r * k)) i j := mul_le_mul_of_nonneg_left hlow hε
      _ = ∑ j, if 2 * r - r / 2 ≤ ringIdx (latPos (2 * r * k)) i j
            then ε * ringB ψ (latPos (2 * r * k)) i j else 0 := by
          rw [Finset.mul_sum, Finset.sum_filter]
      _ ≤ _ := Finset.sum_le_sum fun j _ => by
          by_cases hj : 2 * r - r / 2 ≤ ringIdx (latPos (2 * r * k)) i j
          · rw [if_pos hj, if_neg (not_mem_gridΓ r k hr i hi' j (by rwa [ringIdx_lat] at hj))]
          · rw [if_neg hj]
            split_ifs
            · exact le_rfl
            · exact mul_nonneg hε (ringB_nonneg hanti _ i j)
  have hsum : ((intSet r k).card : ℝ) * (ε
    * (ψ ((2 * r - r / 2 : ℕ) : ℝ) - ψ ((r * k + 1 : ℕ) : ℝ)))
      ≤ ∑ i, ∑ j, (if gridClus (r : ℝ) (latPos (2 * r * k)) j ∈
          gridΓ (r : ℝ) (latPos (2 * r * k)) i then 0 else ε
            * ringB ψ (latPos (2 * r * k)) i j) := by
    calc _ = ∑ i ∈ intSet r k, ε * (ψ ((2 * r - r / 2 : ℕ) : ℝ) - ψ ((r * k + 1 : ℕ) : ℝ)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum hSI
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hS0 i
  rw [ringOut, bias_expHat_linB p hp0 hp1, abs_mul, abs_neg,
    abs_of_nonneg (Finset.sum_nonneg fun i _ => hS0 i), card_lat,
    abs_of_nonneg (by positivity)]
  set Δ := ψ ((2 * r - r / 2 : ℕ) : ℝ) - ψ ((r * k + 1 : ℕ) : ℝ)
  by_cases hΔ : Δ ≤ 0
  · have h1 : ε / 4 * Δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hΔ
    have h2 : 0 ≤ 1 / ((2 * r * k : ℕ) : ℝ) ^ 2 * ∑ i, ∑ j,
      (if gridClus (r : ℝ) (latPos (2 * r * k)) j ∈
          gridΓ (r : ℝ) (latPos (2 * r * k)) i then 0 else ε * ringB ψ (latPos (2 * r * k)) i j) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hS0 i)
    exact h1.trans h2
  · have hεΔ : 0 ≤ ε * Δ := mul_nonneg hε (by linarith)
    have hI : (((k * r) ^ 2 : ℕ) : ℝ) ≤ (intSet r k).card := by exact_mod_cast card_intSet r k hr
    have hr' : (0 : ℝ) < r := by exact_mod_cast hr
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    calc ε / 4 * Δ = 1 / ((2 * r * k : ℕ) : ℝ) ^ 2 * ((((k * r) ^ 2 : ℕ) : ℝ) * (ε * Δ)) := by
          push_cast; field_simp; ring
      _ ≤ 1 / ((2 * r * k : ℕ) : ℝ) ^ 2 * ((intSet r k).card * (ε * Δ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hI hεΔ) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)

end Lattice

/-! ### (C) The variance lower bound -/

section Variance

/-- **A variance can't drop much under a small perturbation.**
`Var(X + εL) ≥ Var(X)/2 − ε² Var(L)`, from `(u − v)² ≤ 2u² + 2v²`. This replaces the
triangle inequality for standard deviations. -/
theorem var_add_ge {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω) (X L : Ω → ℝ) (ε : ℝ) :
    D.Var X / 2 - ε ^ 2 * D.Var L ≤ D.Var (fun z => X z + ε * L z) := by
  have hEA : D.E (fun z => X z + ε * L z) = D.E X + ε * D.E L := by
    rw [FiniteDesign.E_add, FiniteDesign.E_const_mul]
  have key : D.Var X ≤ 2 * D.Var (fun z => X z + ε * L z) + 2 * ε ^ 2 * D.Var L := by
    simp only [FiniteDesign.Var]
    rw [hEA]
    calc D.E (fun z => (X z - D.E X) ^ 2)
        ≤ D.E (fun z => 2 * (X z + ε * L z - (D.E X + ε * D.E L)) ^ 2
            + 2 * ε ^ 2 * (L z - D.E L) ^ 2) :=
          FiniteDesign.E_mono D fun z => by
            nlinarith [sq_nonneg (X z - D.E X + 2 * ε * (L z - D.E L))]
      _ = 2 * D.E (fun z => (X z + ε * L z - (D.E X + ε * D.E L)) ^ 2)
            + 2 * ε ^ 2 * D.E (fun z => (L z - D.E L) ^ 2) := by
          rw [FiniteDesign.E_add, FiniteDesign.E_const_mul, FiniteDesign.E_const_mul]
  linarith

/-- The Horvitz–Thompson summand of a unit watching the single cluster `c` under `Y ≡ 1`,
`1{z_c}/p − 1{¬z_c}/(1−p)`, has variance `1/p + 1/(1−p) = 1/(p(1−p))`. -/
theorem var_singleton {C : Type*} [Fintype C] [DecidableEq C] (p : ℝ) (hp0 : 0 < p)
    (hp1 : p < 1) (c : C) :
    (design (C := C) p hp0.le hp1.le).Var
      (fun z => T1 {c} z / p ^ 1 - T0 {c} z / (1 - p) ^ 1) = 1 / p + 1 / (1 - p) := by
  have hp : p ≠ 0 := hp0.ne'
  have h1p : 1 - p ≠ 0 := by linarith
  have hX : ∀ z : C → Bool, T1 {c} z / p ^ 1 - T0 {c} z / (1 - p) ^ 1
      = (1 / p + 1 / (1 - p)) * (if z c then (1 : ℝ) else 0) - 1 / (1 - p) := by
    intro z
    simp only [T1, T0, Finset.prod_singleton, pow_one]
    cases z c <;> simp
  have hX2 : ∀ z : C → Bool, (T1 {c} z / p ^ 1 - T0 {c} z / (1 - p) ^ 1) ^ 2
      = ((1 / p) ^ 2 - (1 / (1 - p)) ^ 2) * (if z c then (1 : ℝ) else 0)
        + (1 / (1 - p)) ^ 2 := by
    intro z
    simp only [T1, T0, Finset.prod_singleton, pow_one]
    cases z c <;> simp
  rw [FiniteDesign.Var_eq, FiniteDesign.E_congr _ hX2, FiniteDesign.E_congr _ hX]
  simp only [FiniteDesign.E_sub, FiniteDesign.E_add, FiniteDesign.E_const_mul,
    FiniteDesign.E_const, ExperimentLib.E_ind]
  field_simp
  ring

/-- Under `Y ≡ 1` each unit's summand is monotone in the cluster assignment. -/
lemma monotone_expZ_one {U C : Type*} (p : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) (clus : U → C) (Γ : U → Finset C) (i : U) :
    Monotone (expZ p clus Γ (fun _ _ => (1 : ℝ)) i) := by
  intro z z' hzz
  have h1 : T1 (Γ i) z ≤ T1 (Γ i) z' := ExperimentLib.Deps.monotone_allTreated (Γ i) hzz
  have h0 : T0 (Γ i) z' ≤ T0 (Γ i) z := ExperimentLib.Deps.antitone_allControl (Γ i) hzz
  have hk1 : 0 < p ^ (Γ i).card := pow_pos hp0 _
  have hk0 : 0 < (1 - p) ^ (Γ i).card := pow_pos (by linarith) _
  simp only [expZ, mul_one]
  have := div_le_div_of_nonneg_right h1 hk1.le
  have := div_le_div_of_nonneg_right h0 hk0.le
  linarith

/-- **(C) Variance lower bound for `Y ≡ 1`.** On the lattice with [`r, k ≥ 1`](hyp:hr,hk) and
[`p ∈ (0,1)`](hyp:hp0,hp1), Leung's estimator of the constant outcome has
`Var(θ̂) ≥ (1/p + 1/(1−p)) / (16 k²)`: all summand covariances are nonnegative (Harris), and
the `≥ r²` interior units of each cell share one summand of variance `1/(p(1−p))`. -/
theorem var_const_ge (r k : ℕ) (hr : 0 < r) (hk : 0 < k) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    (1 / p + 1 / (1 - p)) / (16 * (k : ℝ) ^ 2)
      ≤ (design (C := cells (r : ℝ) (latPos (2 * r * k))) p hp0.le hp1.le).Var
          (expHat p (gridClus (r : ℝ) (latPos (2 * r * k))) (gridΓ (r : ℝ) (latPos (2 * r * k)))
            (fun _ _ => 1)) := by
  have hsum : expHat p (gridClus (r : ℝ) (latPos (2 * r * k))) (gridΓ (r : ℝ) (latPos (2 * r * k)))
      (fun _ _ => (1 : ℝ)) = fun z => ∑ i, (1 / (Fintype.card (Lat (2 * r * k)) : ℝ)) *
        expZ p (gridClus (r : ℝ) (latPos (2 * r * k))) (gridΓ (r : ℝ) (latPos (2 * r * k)))
          (fun _ _ => (1 : ℝ)) i z := by
    funext z; unfold expHat expZ; rw [Finset.mul_sum]
  rw [hsum, FiniteDesign.Var_linear_comb, card_lat]
  have hcov0 : ∀ i j, 0 ≤ (design (C := cells (r : ℝ) (latPos (2 * r * k))) p hp0.le hp1.le).Cov
      (expZ p (gridClus (r : ℝ) (latPos (2 * r * k))) (gridΓ (r : ℝ) (latPos (2 * r * k)))
        (fun _ _ => (1 : ℝ)) i)
      (expZ p (gridClus (r : ℝ) (latPos (2 * r * k))) (gridΓ (r : ℝ) (latPos (2 * r * k)))
        (fun _ _ => (1 : ℝ)) j) := fun i j =>
    ExperimentLib.Deps.cov_nonneg_of_monotone (fun _ => p) (fun _ => hp0.le) (fun _ => hp1.le)
      (monotone_expZ_one p hp0 hp1 _ _ i) (monotone_expZ_one p hp0 hp1 _ _ j)
  have hZ : ∀ (l : Lat (2 * r * k)) (c : cells (r : ℝ) (latPos (2 * r * k))),
      gridΓ (r : ℝ) (latPos (2 * r * k)) l = {c} →
      expZ p (gridClus (r : ℝ) (latPos (2 * r * k))) (gridΓ (r : ℝ) (latPos (2 * r * k)))
        (fun _ _ => (1 : ℝ)) l = fun z => T1 {c} z / p ^ 1 - T0 {c} z / (1 - p) ^ 1 := by
    intro l c hl; funext z; simp only [expZ, hl, Finset.card_singleton, mul_one]
  have hcovV : ∀ i ∈ intSet r k, ∀ j ∈ cellSet r k i,
      (design (C := cells (r : ℝ) (latPos (2 * r * k))) p hp0.le hp1.le).Cov
        (expZ p (gridClus (r : ℝ) (latPos (2 * r * k))) (gridΓ (r : ℝ) (latPos (2 * r * k)))
          (fun _ _ => (1 : ℝ)) i)
        (expZ p (gridClus (r : ℝ) (latPos (2 * r * k))) (gridΓ (r : ℝ) (latPos (2 * r * k)))
          (fun _ _ => (1 : ℝ)) j) = 1 / p + 1 / (1 - p) := by
    intro i hi j hj
    have hi' : intC r i.1 ∧ intC r i.2 := (Finset.mem_filter.mp hi).2
    obtain ⟨⟨hj1, hq1⟩, ⟨hj2, hq2⟩⟩ := (Finset.mem_filter.mp hj).2
    have hcl : gridClus (r : ℝ) (latPos (2 * r * k)) j = gridClus (r : ℝ) (latPos (2 * r * k)) i :=
      (gridClus_lat_eq _ r hr j i).mpr ⟨hq1, hq2⟩
    have hΓj : gridΓ (r : ℝ) (latPos (2 * r * k)) j
      = {gridClus (r : ℝ) (latPos (2 * r * k)) i} := by
      rw [gridΓ_interior r k hr j ⟨hj1, hj2⟩, hcl]
    rw [hZ i _ (gridΓ_interior r k hr i hi'), hZ j _ hΓj, FiniteDesign.Cov_self,
      var_singleton p hp0 hp1]
  set V := 1 / p + 1 / (1 - p) with hV
  have hV0 : 0 < V := by
    have : 0 < 1 - p := by linarith
    positivity
  set c := 1 / ((2 * r * k : ℕ) : ℝ) ^ 2 with hc
  have hc0 : 0 ≤ c := by positivity
  have hI : (((k * r) ^ 2 : ℕ) : ℝ) ≤ (intSet r k).card := by exact_mod_cast card_intSet r k hr
  have hJ : ∀ i, ((r ^ 2 : ℕ) : ℝ) ≤ (cellSet r k i).card := fun i => by
    exact_mod_cast card_cellSet r k hr i
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  calc V / (16 * (k : ℝ) ^ 2)
      = (((k * r) ^ 2 : ℕ) : ℝ) * (((r ^ 2 : ℕ) : ℝ) * (c * c * V)) := by
        rw [hc]; push_cast; field_simp; ring
    _ ≤ ∑ i ∈ intSet r k, ((r ^ 2 : ℕ) : ℝ) * (c * c * V) := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hI (by positivity)
    _ ≤ ∑ i ∈ intSet r k, ∑ j ∈ cellSet r k i, c * c * V := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hJ i) (by positivity)
    _ = ∑ i ∈ intSet r k, ∑ j ∈ cellSet r k i, c * c *
          (design (C := cells (r : ℝ) (latPos (2 * r * k))) p hp0.le hp1.le).Cov
            (expZ p (gridClus (r : ℝ) (latPos (2 * r * k))) (gridΓ (r : ℝ) (latPos (2 * r * k)))
              (fun _ _ => (1 : ℝ)) i)
            (expZ p (gridClus (r : ℝ) (latPos (2 * r * k))) (gridΓ (r : ℝ) (latPos (2 * r * k)))
              (fun _ _ => (1 : ℝ)) j) :=
        Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by rw [hcovV i hi j hj]
    _ ≤ ∑ i ∈ intSet r k, ∑ j, c * c *
          (design (C := cells (r : ℝ) (latPos (2 * r * k))) p hp0.le hp1.le).Cov
            (expZ p (gridClus (r : ℝ) (latPos (2 * r * k))) (gridΓ (r : ℝ) (latPos (2 * r * k)))
              (fun _ _ => (1 : ℝ)) i)
            (expZ p (gridClus (r : ℝ) (latPos (2 * r * k))) (gridΓ (r : ℝ) (latPos (2 * r * k)))
              (fun _ _ => (1 : ℝ)) j) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun j _ _ => mul_nonneg (mul_nonneg hc0 hc0) (hcov0 i j)
    _ ≤ _ := by
        rw [hc]
        push_cast
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => ?_
        exact Finset.sum_nonneg fun j _ =>
          mul_nonneg (by positivity) (hcov0 i j)

/-- The [constant `K`](goal) in the variance bound for the linear part,
`(98 W² ψ(0)² + 144 W² ψ(0) Sψ)/4` with `W = 1/p⁴ + 1/(1−p)⁴`: Theorem 1's explicit bound with
`ρ₀ = 1`, `(6r+1)² ≤ 49 r²`. -/
noncomputable def linearVarConst (p ψ0 Sψ : ℝ) : ℝ :=
  (98 * (1 / p ^ 4 + 1 / (1 - p) ^ 4) ^ 2 * ψ0 ^ 2
    + 144 * (1 / p ^ 4 + 1 / (1 - p) ^ 4) ^ 2 * ψ0 * Sψ) / 4

/-- The [perturbation size](goal) `ε = min(1, V/(64(K+1)))`, `V = 1/p + 1/(1−p)`. -/
noncomputable def perturbSize (p ψ0 Sψ : ℝ) : ℝ :=
  min 1 ((1 / p + 1 / (1 - p)) / (64 * (linearVarConst p ψ0 Sψ + 1)))

/-- **Variance of the linear part (upper bound, via Theorem 1).** For the ring-weight outcome
`∑ⱼ Bᵢⱼ dⱼ` on the lattice, `Var(θ̂) ≤ K / k²`. -/
theorem var_linear_le (r k : ℕ) (hr : 0 < r) (hk : 0 < k) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    {ψ : ℝ → ℝ} (hψ0 : ∀ s, 0 ≤ ψ s) (hanti : Antitone ψ) (Sψ : ℝ)
    (hS : ∀ N : ℕ, ∑ s ∈ Finset.range N, ((s : ℝ) + 1) * ψ (s / 6) ≤ Sψ) :
    (design (C := cells (r : ℝ) (latPos (2 * r * k))) p hp0.le hp1.le).Var
        (expHat p (gridClus (r : ℝ) (latPos (2 * r * k))) (gridΓ (r : ℝ) (latPos (2 * r * k)))
          (linB (fun _ => 0) (fun i j => 1 * ringB ψ (latPos (2 * r * k)) i j)))
      ≤ linearVarConst p (ψ 0) Sψ / (k : ℝ) ^ 2 := by
  have hsep : ∀ i j : Lat (2 * r * k), i ≠ j → 1 ≤ dist (latPos _ i) (latPos _ j) := by
    intro i j hij
    rw [dist_latPos]
    have : 1 ≤ latD (2 * r * k) i j := by
      by_contra h
      apply hij
      simp only [latD] at h
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    exact_mod_cast this
  have hY : ∀ (i : Lat (2 * r * k)) d,
      |linB (fun _ => 0) (fun i j => 1 * ringB ψ (latPos (2 * r * k)) i j) i d| ≤ ψ 0 := by
    intro i d
    obtain ⟨h0, h1⟩ := linB_ringB_mem hψ0 hanti (latPos (2 * r * k)) i d
    simp only [linB, zero_add, one_mul]
    rw [abs_of_nonneg h0]; exact h1
  have hA : ∀ (i : Lat (2 * r * k)) (s : ℝ) (d d' : Lat (2 * r * k) → Bool),
      (∀ j ∈ ballU (latPos (2 * r * k)) i s, d j = d' j) →
      |linB (fun _ => 0) (fun i j => 1 * ringB ψ (latPos (2 * r * k)) i j) i d
        - linB (fun _ => 0) (fun i j => 1 * ringB ψ (latPos (2 * r * k)) i j) i d'|
        ≤ (fun s => ψ (max s 0)) s := by
    intro i s d d' hd
    refine (interference_ringB hψ0 hanti _ _ zero_le_one i s d d' hd).trans ?_
    rw [one_mul]
    exact hanti (max_le (Nat.le_ceil s) (Nat.cast_nonneg _))
  have hS' : ∀ N : ℕ, ∑ s ∈ Finset.range N, ((s : ℝ) + 1) * (fun s => ψ (max s 0)) (s / 6)
      ≤ Sψ := by
    intro N
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun s _ => ?_)) (hS N)
    show ((s : ℝ) + 1) * ψ (max ((s : ℝ) / 6) 0) = ((s : ℝ) + 1) * ψ ((s : ℝ) / 6)
    rw [max_eq_left (by positivity)]
  have hvar := (expHat_bias_var_le (ρ₀ := 1) one_pos (r : ℝ) (by exact_mod_cast hr)
    (latPos (2 * r * k)) hsep p hp0 hp1
    (linB (fun _ => 0) (fun i j => 1 * ringB ψ (latPos (2 * r * k)) i j)) (ψ 0) (hψ0 0) hY
    (fun s => ψ (max s 0)) (ψ 0) (fun s => hψ0 _) (fun s => hanti (le_max_right s 0))
    (fun a b hab => hanti (max_le_max hab le_rfl)) hA Sψ hS').2
  refine hvar.trans ?_
  rw [card_lat]
  have hS0 : 0 ≤ Sψ := by
    have := hS 1
    simp at this
    linarith [hψ0 0]
  have hψ00 := hψ0 0
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  set W := 1 / p ^ 4 + 1 / (1 - p) ^ 4
  have h49 : (2 * (3 * (r : ℝ)) / 1 + 1) ^ 2 ≤ 49 * (r : ℝ) ^ 2 := by
    rw [div_one]; nlinarith
  have hr2 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
  have ha : 0 ≤ W ^ 2 * ψ 0 ^ 2 := by positivity
  have hb : 0 ≤ W ^ 2 * ψ 0 * Sψ := by positivity
  have H : 2 * (W * ψ 0) ^ 2 * (2 * (3 * (r : ℝ)) / 1 + 1) ^ 2
      + 2 * W ^ 2 * (2 * ψ 0 + ψ 0) * (4 * (1 / 1 + 1) * (2 / 1 + 1) * Sψ)
      ≤ (98 * W ^ 2 * ψ 0 ^ 2 + 144 * W ^ 2 * ψ 0 * Sψ) * (r : ℝ) ^ 2 := by
    calc _ = 2 * (W ^ 2 * ψ 0 ^ 2) * (2 * (3 * (r : ℝ)) / 1 + 1) ^ 2
            + 144 * (W ^ 2 * ψ 0 * Sψ) := by ring
      _ ≤ 2 * (W ^ 2 * ψ 0 ^ 2) * (49 * (r : ℝ) ^ 2) + 144 * (W ^ 2 * ψ 0 * Sψ) * (r : ℝ) ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left h49 (by positivity))
            (le_mul_of_one_le_right (by positivity) hr2)
      _ = _ := by ring
  calc _ ≤ 1 / ((2 * r * k : ℕ) : ℝ) ^ 2
        * ((98 * W ^ 2 * ψ 0 ^ 2 + 144 * W ^ 2 * ψ 0 * Sψ) * (r : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left H (by positivity)
    _ = _ := by
        rw [show linearVarConst p (ψ 0) Sψ =
            (98 * W ^ 2 * ψ 0 ^ 2 + 144 * W ^ 2 * ψ 0 * Sψ) / 4 from rfl]
        push_cast
        field_simp
        ring

/-- **(C) Variance lower bound for the repaired outcome.** If [`ε ≥ 0`](hyp:hε0) and
[`ε² K ≤ V/64`](hyp:hεK), `V = 1/p + 1/(1−p)`, then `Var(θ̂) ≥ V / (64 k²)`. -/
theorem var_ringOut_ge (r k : ℕ) (hr : 0 < r) (hk : 0 < k) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    {ψ : ℝ → ℝ} (hψ0 : ∀ s, 0 ≤ ψ s) (hanti : Antitone ψ) (Sψ : ℝ)
    (hS : ∀ N : ℕ, ∑ s ∈ Finset.range N, ((s : ℝ) + 1) * ψ (s / 6) ≤ Sψ) {ε : ℝ}
    (hεK : ε ^ 2 * linearVarConst p (ψ 0) Sψ ≤ (1 / p + 1 / (1 - p)) / 64) :
    (1 / p + 1 / (1 - p)) / (64 * (k : ℝ) ^ 2)
      ≤ (design (C := cells (r : ℝ) (latPos (2 * r * k))) p hp0.le hp1.le).Var
          (expHat p (gridClus (r : ℝ) (latPos (2 * r * k))) (gridΓ (r : ℝ) (latPos (2 * r * k)))
            (ringOut ψ (latPos (2 * r * k)) ε)) := by
  have hlin : ∀ z, expHat p (gridClus (r : ℝ) (latPos (2 * r * k)))
      (gridΓ (r : ℝ) (latPos (2 * r * k))) (ringOut ψ (latPos (2 * r * k)) ε) z
      = expHat p (gridClus (r : ℝ) (latPos (2 * r * k))) (gridΓ (r : ℝ) (latPos (2 * r * k)))
          (fun _ _ => 1) z
        + ε * expHat p (gridClus (r : ℝ) (latPos (2 * r * k))) (gridΓ (r : ℝ) (latPos (2 * r * k)))
          (linB (fun _ => 0) (fun i j => 1 * ringB ψ (latPos (2 * r * k)) i j)) z := by
    intro z
    have hμ : ∀ i d, ringOut ψ (latPos (2 * r * k)) ε i d
        = 1 + ε * linB (fun _ => 0) (fun i j => 1 * ringB ψ (latPos (2 * r * k)) i j) i d := by
      intro i d
      simp only [ringOut, linB, zero_add, one_mul, Finset.mul_sum, mul_assoc]
    unfold expHat
    simp only [hμ]
    rw [show ∀ (w : Lat (2 * r * k) → ℝ) (m : Lat (2 * r * k) → ℝ),
        ∑ i, w i * (1 + ε * m i) = ∑ i, w i * 1 + ε * ∑ i, w i * m i from fun w m => by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring]
    ring
  rw [FiniteDesign.Var_congr _ hlin]
  have h1 := var_add_ge (design (C := cells (r : ℝ) (latPos (2 * r * k))) p hp0.le hp1.le)
    (expHat p (gridClus (r : ℝ) (latPos (2 * r * k))) (gridΓ (r : ℝ) (latPos (2 * r * k)))
      (fun _ _ => 1))
    (expHat p (gridClus (r : ℝ) (latPos (2 * r * k))) (gridΓ (r : ℝ) (latPos (2 * r * k)))
      (linB (fun _ => 0) (fun i j => 1 * ringB ψ (latPos (2 * r * k)) i j))) ε
  have h2 := var_const_ge r k hr hk p hp0 hp1
  have h3 := var_linear_le r k hr hk p hp0 hp1 hψ0 hanti Sψ hS
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk' : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  have h4 : ε ^ 2 * (design (C := cells (r : ℝ) (latPos (2 * r * k))) p hp0.le hp1.le).Var
        (expHat p (gridClus (r : ℝ) (latPos (2 * r * k))) (gridΓ (r : ℝ) (latPos (2 * r * k)))
          (linB (fun _ => 0) (fun i j => 1 * ringB ψ (latPos (2 * r * k)) i j)))
      ≤ ε ^ 2 * linearVarConst p (ψ 0) Sψ / (k : ℝ) ^ 2 := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left h3 (sq_nonneg ε)
  have h5 : ε ^ 2 * linearVarConst p (ψ 0) Sψ / (k : ℝ) ^ 2 ≤ (1 / p + 1 / (1 - p)) / 64 /
      (k : ℝ) ^ 2 :=
    div_le_div_of_nonneg_right hεK hk'.le
  have e1 : (1 / p + 1 / (1 - p)) / (16 * (k : ℝ) ^ 2) / 2
      - (1 / p + 1 / (1 - p)) / 64 / (k : ℝ) ^ 2 = (1 / p + 1 / (1 - p)) / (64 * (k : ℝ) ^ 2) := by
    field_simp; ring
  linarith

/-- The perturbation size is in `(0, 1]` and small enough for `var_ringOut_ge`. -/
lemma perturbSize_spec (p ψ0 Sψ : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hψ0 : 0 ≤ ψ0) (hS : 0 ≤ Sψ) :
    0 < perturbSize p ψ0 Sψ ∧ perturbSize p ψ0 Sψ ≤ 1 ∧
      perturbSize p ψ0 Sψ ^ 2 * linearVarConst p ψ0 Sψ ≤ (1 / p + 1 / (1 - p)) / 64 := by
  have h1p : 0 < 1 - p := by linarith
  have hK : 0 ≤ linearVarConst p ψ0 Sψ := by unfold linearVarConst; positivity
  have hV : 0 < 1 / p + 1 / (1 - p) := by positivity
  have hpos : 0 < perturbSize p ψ0 Sψ := lt_min one_pos (by positivity)
  have hle1 : perturbSize p ψ0 Sψ ≤ 1 := min_le_left _ _
  have hle2 : perturbSize p ψ0 Sψ ≤ (1 / p + 1 / (1 - p)) / (64 * (linearVarConst p ψ0 Sψ + 1)) :=
    min_le_right _ _
  refine ⟨hpos, hle1, ?_⟩
  set ε := perturbSize p ψ0 Sψ
  set K := linearVarConst p ψ0 Sψ
  have h2 : ε * (K + 1) ≤ (1 / p + 1 / (1 - p)) / 64 := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 64 * (K + 1))] at hle2
    linarith
  nlinarith [mul_le_mul_of_nonneg_right hle1 (mul_nonneg hpos.le hK)]

/-- **Theorem 2 of Leung (2022), repaired.** On the lattice `{0,…,2rk−1}²` (`n = 4r²k²` units,
`m = k²` grid clusters of side `2r`, exposure radius `κ = r/2`), for [`r, k ≥ 1`](hyp:hr,hk),
[`p ∈ (0,1)`](hyp:hp0,hp1), [`ψ` nonnegative and nonincreasing](hyp:hψ0,hanti) with
[`∑_{s<N} (s+1) ψ(s/6) ≤ Sψ` for all `N`](hyp:hS) (implied by `∑ s ψ(s) < ∞`, see
`partial_sum_le_of_summable`), the outcome `Yᵢ(d) = 1 + ε ∑ⱼ Bᵢⱼ dⱼ` with
`ε = perturbSize p ψ(0) Sψ`
* is bounded, `|Yᵢ| ≤ 1 + ψ(0)` (Assumption 1),
* satisfies Assumption 3 with `ψ` at every radius,
* has `|bias| ≥ (ε/4) (ψ(2r − ⌊r/2⌋) − ψ(rk + 1))`, and
* has `Var(θ̂) ≥ (1/p + 1/(1−p)) / (64 m)`.
The constants `ε/4` and `1/(64 p(1−p))` depend only on `p`, `ψ(0)` and `Sψ`. Unlike the
supplement's gated outcome, this one is linear, so the interference of each unit decays as `ψ`. -/
theorem ringOut_bias_var_ge (r k : ℕ) (hr : 0 < r) (hk : 0 < k) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    {ψ : ℝ → ℝ} (hψ0 : ∀ s, 0 ≤ ψ s) (hanti : Antitone ψ) (Sψ : ℝ)
    (hS : ∀ N : ℕ, ∑ s ∈ Finset.range N, ((s : ℝ) + 1) * ψ (s / 6) ≤ Sψ) :
    let ε := perturbSize p (ψ 0) Sψ
    let μ := ringOut ψ (latPos (2 * r * k)) ε
    let D := design (C := cells (r : ℝ) (latPos (2 * r * k))) p hp0.le hp1.le
    let θ := expHat p (gridClus (r : ℝ) (latPos (2 * r * k))) (gridΓ (r : ℝ) (latPos (2 * r * k))) μ
    0 < ε ∧ ε ≤ 1 ∧
    (∀ i d, |μ i d| ≤ 1 + ψ 0) ∧
    (∀ i (s : ℝ) (d d' : Lat (2 * r * k) → Bool),
      (∀ j ∈ ballU (latPos (2 * r * k)) i s, d j = d' j) → |μ i d - μ i d'| ≤ ψ s) ∧
    ε / 4 * (ψ ((2 * r - r / 2 : ℕ) : ℝ) - ψ ((r * k + 1 : ℕ) : ℝ)) ≤ |D.E θ - gate μ| ∧
    (1 / p + 1 / (1 - p)) / (64 * (k : ℝ) ^ 2) ≤ D.Var θ := by
  intro ε μ D θ
  have hS0 : 0 ≤ Sψ := by
    have := hS 1
    simp at this
    linarith [hψ0 0]
  obtain ⟨hε0, hε1, hεK⟩ := perturbSize_spec p (ψ 0) Sψ hp0 hp1 (hψ0 0) hS0
  exact ⟨hε0, hε1, fun i d => abs_ringOut_le hψ0 hanti _ hε0.le hε1 i d,
    fun i s d d' hd => abs_ringOut_sub_le hψ0 hanti _ hε0.le hε1 i s d d' hd,
    abs_bias_ringOut_ge r k hr hk p hp0 hp1 hanti hε0.le,
    var_ringOut_ge r k hr hk p hp0 hp1 hψ0 hanti Sψ hS hεK⟩

end Variance

/-! ### Leung's power-law specialization -/

section PowerLaw

/-- [Leung's power-law interference bound](goal) `ψ(s) = min(s^{−γ}, 1/2)` for [an exponent
`γ`](hyp:γ), with `s` clamped at `1` so that it is nonincreasing on all of `ℝ`. -/
noncomputable def psiPow (γ : ℝ) (s : ℝ) : ℝ := min ((max s 1) ^ (-γ)) (1 / 2)

lemma psiPow_nonneg (γ s : ℝ) : 0 ≤ psiPow γ s :=
  le_min (Real.rpow_nonneg (zero_le_one.trans (le_max_right s 1)) _) (by norm_num)

lemma psiPow_antitone {γ : ℝ} (hγ : 0 ≤ γ) : Antitone (psiPow γ) := fun a b hab =>
  min_le_min (Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le one_pos (le_max_right a 1))
    (max_le_max hab le_rfl) (by linarith)) le_rfl

lemma psiPow_zero (γ : ℝ) : psiPow γ 0 = 1 / 2 := by
  unfold psiPow; rw [max_eq_right zero_le_one, Real.one_rpow]; norm_num

lemma psiPow_le (γ : ℝ) {s : ℝ} (hs : 1 ≤ s) : psiPow γ s ≤ s ^ (-γ) := by
  unfold psiPow; rw [max_eq_left hs]; exact min_le_left _ _

lemma psiPow_eq {γ : ℝ} (hγ : 1 ≤ γ) {s : ℝ} (hs : 2 ≤ s) : psiPow γ s = s ^ (-γ) := by
  unfold psiPow
  rw [max_eq_left (by linarith), min_eq_left]
  calc s ^ (-γ) ≤ s ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ = 1 / s := by rw [Real.rpow_neg_one, inv_eq_one_div]
    _ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hs

/-- For [`γ > 2`](hyp:hγ), `∑ s ψ(s) < ∞` (Leung's Assumption 3 summability). -/
lemma summable_psiPow {γ : ℝ} (hγ : 2 < γ) : Summable (fun s : ℕ => (s : ℝ) * psiPow γ s) := by
  refine Summable.of_nonneg_of_le (fun s => mul_nonneg (Nat.cast_nonneg s) (psiPow_nonneg γ s))
    (fun s => ?_) (summable_rate γ hγ)
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  · exact mul_le_mul_of_nonneg_left (psiPow_le γ (by exact_mod_cast hs)) (Nat.cast_nonneg _)

/-- The power-law constant `c_γ = (7/4)^{−γ} − 2^{−γ}` is positive for [`γ > 0`](hyp:hγ). -/
lemma powGap_pos {γ : ℝ} (hγ : 0 < γ) : 0 < (7 / 4 : ℝ) ^ (-γ) - 2 ^ (-γ) :=
  sub_pos.mpr (Real.rpow_lt_rpow_of_neg (by norm_num) (by norm_num) (by linarith))

/-- **The ring window has mass `≍ ψ(1.5 r)`.** For [`γ ≥ 1`](hyp:hγ), [`r ≥ 4`](hyp:hr) and
[`k ≥ 2`](hyp:hk), `ψ(2r − ⌊r/2⌋) − ψ(rk + 1) ≥ c_γ (3/2)^γ ψ(3r/2)`. -/
lemma psiPow_gap {γ : ℝ} (hγ : 1 ≤ γ) (r k : ℕ) (hr : 4 ≤ r) (hk : 2 ≤ k) :
    ((7 / 4 : ℝ) ^ (-γ) - 2 ^ (-γ)) * (3 / 2 : ℝ) ^ γ * psiPow γ (3 / 2 * r)
      ≤ psiPow γ ((2 * r - r / 2 : ℕ) : ℝ) - psiPow γ ((r * k + 1 : ℕ) : ℝ) := by
  have hr' : (4 : ℝ) ≤ r := by exact_mod_cast hr
  have hc : 0 ≤ (7 / 4 : ℝ) ^ (-γ) - 2 ^ (-γ) := (powGap_pos (by linarith)).le
  set T0 := 2 * r - r / 2 with hT0
  set T1 := r * k + 1 with hT1
  have hT0lo : (2 : ℝ) ≤ T0 := by exact_mod_cast (show 2 ≤ T0 by omega)
  have hT0hi : (T0 : ℝ) ≤ 7 / 4 * r := by
    have : ((4 * T0 : ℕ) : ℝ) ≤ ((7 * r : ℕ) : ℝ) := by
      exact_mod_cast (show 4 * T0 ≤ 7 * r by omega)
    push_cast at this; linarith
  have hT1lo : 2 * (r : ℝ) ≤ T1 := by
    have := Nat.mul_le_mul_left r hk
    exact_mod_cast (show 2 * r ≤ T1 by rw [hT1]; linarith)
  have h1 : psiPow γ (3 / 2 * r) ≤ (3 / 2 : ℝ) ^ (-γ) * (r : ℝ) ^ (-γ) := by
    rw [← Real.mul_rpow (by norm_num) (by positivity)]; exact psiPow_le γ (by linarith)
  have h2 : (7 / 4 : ℝ) ^ (-γ) * (r : ℝ) ^ (-γ) ≤ psiPow γ T0 := by
    rw [← Real.mul_rpow (by norm_num) (by positivity), psiPow_eq hγ hT0lo]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hT0hi (by linarith)
  have h3 : psiPow γ T1 ≤ (2 : ℝ) ^ (-γ) * (r : ℝ) ^ (-γ) := by
    rw [← Real.mul_rpow (by norm_num) (by positivity)]
    exact (psiPow_le γ (by linarith)).trans
      (Real.rpow_le_rpow_of_nonpos (by positivity) hT1lo (by linarith))
  have hinv : (3 / 2 : ℝ) ^ γ * (3 / 2 : ℝ) ^ (-γ) = 1 := by
    rw [Real.rpow_neg (by norm_num), mul_inv_cancel₀ (by positivity)]
  calc ((7 / 4 : ℝ) ^ (-γ) - 2 ^ (-γ)) * (3 / 2 : ℝ) ^ γ * psiPow γ (3 / 2 * r)
      ≤ ((7 / 4 : ℝ) ^ (-γ) - 2 ^ (-γ)) * (3 / 2 : ℝ) ^ γ
          * ((3 / 2 : ℝ) ^ (-γ) * (r : ℝ) ^ (-γ)) :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg hc (by positivity))
    _ = ((7 / 4 : ℝ) ^ (-γ) - 2 ^ (-γ)) * ((3 / 2 : ℝ) ^ γ * (3 / 2 : ℝ) ^ (-γ))
          * (r : ℝ) ^ (-γ) := by ring
    _ = (7 / 4 : ℝ) ^ (-γ) * (r : ℝ) ^ (-γ) - 2 ^ (-γ) * (r : ℝ) ^ (-γ) := by
        rw [hinv, mul_one, sub_mul]
    _ ≤ _ := by linarith

/-- **Theorem 2 of Leung (2022), repaired, for `ψ(s) = min(s^{−γ}, 1/2)`.** For [`γ > 2`](hyp:hγ),
[`p ∈ (0,1)`](hyp:hp0,hp1), [`r ≥ 4`](hyp:hr) and [`k ≥ 2`](hyp:hk), on the lattice with `m = k²`
grid clusters there is an outcome bounded by `3/2` and satisfying Assumption 3 with `ψ`, whose
Leung estimator has `|bias| ≥ c₁ ψ(1.5 r)` and `Var(θ̂) ≥ c₂ / m`, where
`c₁ = (ε/4) ((7/4)^{−γ} − 2^{−γ}) (3/2)^γ > 0` and `c₂ = 1/(64 p(1−p))` depend only on `p`, `γ`.
This is the paper's `bias ≳ ψ(1.5 rₙ)`, `Var ≳ 1/mₙ`. -/
theorem ringOut_bias_var_ge_powerLaw {γ : ℝ} (hγ : 2 < γ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (r k : ℕ) (hr : 4 ≤ r) (hk : 2 ≤ k) :
    let Sψ := 36 * (2 * ∑' s : ℕ, (s : ℝ) * psiPow γ s + psiPow γ 0)
    let ε := perturbSize p (psiPow γ 0) Sψ
    let μ := ringOut (psiPow γ) (latPos (2 * r * k)) ε
    let D := design (C := cells (r : ℝ) (latPos (2 * r * k))) p hp0.le hp1.le
    let θ := expHat p (gridClus (r : ℝ) (latPos (2 * r * k))) (gridΓ (r : ℝ) (latPos (2 * r * k))) μ
    0 < ε ∧ 0 < (7 / 4 : ℝ) ^ (-γ) - 2 ^ (-γ) ∧
    (∀ i d, |μ i d| ≤ 3 / 2) ∧
    (∀ i (s : ℝ) (d d' : Lat (2 * r * k) → Bool),
      (∀ j ∈ ballU (latPos (2 * r * k)) i s, d j = d' j) → |μ i d - μ i d'| ≤ psiPow γ s) ∧
    ε / 4 * (((7 / 4 : ℝ) ^ (-γ) - 2 ^ (-γ)) * (3 / 2 : ℝ) ^ γ) * psiPow γ (3 / 2 * r)
      ≤ |D.E θ - gate μ| ∧
    (1 / p + 1 / (1 - p)) / (64 * (k : ℝ) ^ 2) ≤ D.Var θ := by
  intro Sψ ε μ D θ
  have hS : ∀ N : ℕ, ∑ s ∈ Finset.range N, ((s : ℝ) + 1) * psiPow γ (s / 6) ≤ Sψ := fun N =>
    partial_sum_le_of_summable (psiPow γ) (psiPow_nonneg γ) (psiPow_antitone (by linarith))
      (summable_psiPow hγ) N
  obtain ⟨hε0, -, hb, hA, hbias, hvar⟩ := ringOut_bias_var_ge r k (by omega) (by omega) p hp0 hp1
    (psiPow_nonneg γ) (psiPow_antitone (by linarith)) Sψ hS
  refine ⟨hε0, powGap_pos (by linarith), fun i d => ?_, hA, ?_, hvar⟩
  · exact (hb i d).trans (by rw [psiPow_zero]; norm_num)
  · refine le_trans ?_ hbias
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (psiPow_gap (by linarith) r k hr hk) (by positivity)

end PowerLaw

end ExperimentLib.Leung

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.Leung

@[deprecated (since := "2026-12-13")] alias assumption3_ringOut := abs_ringOut_sub_le
@[deprecated (since := "2026-12-13")] alias thm2K := linearVarConst
@[deprecated (since := "2026-12-13")] alias thm2ε := perturbSize
@[deprecated (since := "2026-12-13")] alias thm2ε_spec := perturbSize_spec
@[deprecated (since := "2026-12-13")] alias leung_theorem2 := ringOut_bias_var_ge
@[deprecated (since := "2026-12-13")] alias leung_theorem2_powerLaw := ringOut_bias_var_ge_powerLaw

end ExperimentLib.Leung
