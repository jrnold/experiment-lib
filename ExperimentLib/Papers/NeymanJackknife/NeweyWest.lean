/-
Park & Wager (arXiv:2604.24017v2), §4.3 (`M`-hop interference on the cycle) and Proposition 10
(`NW_connection`): the Neyman Jackknife with block subsets is a rescaled Newey–West estimator.

Units are `Fin n` on the `n`-cycle, with `M`-hop exposure `N_j = B_M(j)`.

* `off a b = (b − a) mod n` (the clockwise offset); `cdist j k = min(|j − k|, n − |j − k|)`, the
  circular distance; `cball M j = B_M(j)`; `blk a ℓ = {a, …, a + ℓ − 1}` mod `n`; `pad M s i =
  {i − M, …, i + s − 1 + M}` mod `n`, the padded block `D_i`.
* `halo_blk`: the halo of `S_i = blk i s` under `N_j = B_M(j)` is `D_i` (needs `s ≥ 1` and
  `s + 2M ≤ n`).
* `card_filter_mem_blk`, `sEffIndep_blk`: `Pr(j ∈ S) = s/n`, so `s_eff = s` (Theorem 11's
  formula; `sEff_blk` for Definition 6 via Lemma 6).
* `nw_start` (eq. (NW_start)): the Neyman Jackknife `(m/s_eff) ∑_A q_A (τ̂ − f^{(−A)})²` is
  `(1/s) ∑ᵢ (τ̂ − f^{(−Sᵢ)})²`.
* `count_pad`: `#{i : j, k ∈ Dᵢ} = L − d(j, k)` if `d(j, k) < L`, else `0` (`L = s + 2M`), under
  `2L ≤ n + 1`, which the paper's `L ≤ n/2` implies.
* `nw_relation` (Proposition 10, eq. (NW_relation)): `V̂ = (L/s)(n/(n − L))² V̂_NW`, as stated
  (`s ≥ 1`, `s + 2M ≤ n/2`). `nw_relation_of_two_mul_le` proves it under the weaker
  `2L ≤ n + 1` and `L < n`.
* `nw_relation_counterexample`: the identity fails for `n = 4`, `s = M = 1` (`L = 3`,
  `2L = n + 2`): `V̂ = 2` but the right side is `4`. So some condition like `L ≤ n/2` is needed.
* `nwFactor_tendsto_one`: `(L/s)(n/(n − L))² → 1` when `M/s → 0` and `s/n → 0`.
-/
module

public import ExperimentLib.Papers.NeymanJackknife.MHop
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Instances.Real.Lemmas
@[expose] public section

open scoped BigOperators
open Finset Filter Topology
open Causalean.Experimentation.DesignBased

namespace ExperimentLib
namespace NeymanJackknife

/-! ### The cycle -/

section Cycle

variable {n : ℕ} [NeZero n]

/-- [The clockwise offset `(b − a) mod n`](goal) from [a unit](hyp:a) to [a unit](hyp:b) on the
`n`-cycle. -/
def off (a b : Fin n) : ℕ := ((b - a : Fin n) : ℕ)

omit [NeZero n] in
lemma off_eq (a b : Fin n) :
    off a b = if (a : ℕ) ≤ b then (b : ℕ) - a else (b : ℕ) + n - a := by
  have ha := a.isLt
  have hb := b.isLt
  unfold off
  rw [Fin.val_sub]
  split_ifs with h
  · rw [show n - (a : ℕ) + b = ((b : ℕ) - a) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

lemma val_sub_natCast (i : Fin n) (M : ℕ) (hM : M < n) :
    ((i - Fin.ofNat n M : Fin n) : ℕ) = if M ≤ (i : ℕ) then (i : ℕ) - M else (i : ℕ) + n - M := by
  have hi := i.isLt
  rw [Fin.val_sub, Fin.val_ofNat, Nat.mod_eq_of_lt hM]
  split_ifs with h
  · rw [show n - M + (i : ℕ) = ((i : ℕ) - M) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

/-- [The circular distance `d(j, k) = min(|j − k|, n − |j − k|)`](goal), the graph distance on
the `n`-cycle. -/
def cdist (j k : Fin n) : ℕ :=
  min ((j : ℕ) - k + ((k : ℕ) - j)) (n - ((j : ℕ) - k + ((k : ℕ) - j)))

omit [NeZero n] in
lemma cdist_eq_min_off (j k : Fin n) : cdist j k = min (off j k) (n - off j k) := by
  have hj := j.isLt
  have hk := k.isLt
  rw [off_eq]
  unfold cdist
  simp only [Nat.min_def]
  split_ifs <;> omega

/-- [The ball `B_M(j) = {k : d(j, k) ≤ M}`](goal) on the cycle: the exposure set under `M`-hop
interference. -/
def cball (M : ℕ) (j : Fin n) : Finset (Fin n) := Finset.univ.filter (fun k => cdist j k ≤ M)

/-- [The block `{a, a + 1, …, a + len − 1}` mod `n`](goal) of [length `len`](hyp:len) starting
at [`a`](hyp:a). -/
def blk (a : Fin n) (len : ℕ) : Finset (Fin n) := Finset.univ.filter (fun k => off a k < len)

/-- [The padded block `D_i = {i − M, …, i + s − 1 + M}` mod `n`](goal): `S_i = blk i s` with
`M` extra units on each side. -/
def pad (M s : ℕ) (i : Fin n) : Finset (Fin n) := blk (i - Fin.ofNat n M) (s + 2 * M)

/-- **§4.3, the halo.** If [`s ≥ 1`](hyp:hs) and [`s + 2M ≤ n`](hyp:hL), then under [`M`-hop
exposure `N_j = B_M(j)`](hyp:M) [the halo `{j : N_j ∩ Sᵢ ≠ ∅}` of `Sᵢ = {i, …, i + s − 1}` is the
padded block `Dᵢ = {i − M, …, i + s − 1 + M}`](goal). -/
theorem halo_blk (M s : ℕ) (hs : 1 ≤ s) (hL : s + 2 * M ≤ n) (i : Fin n) :
    halo (cball M) (blk i s) = pad M s i := by
  have hM : M < n := by omega
  have hc := val_sub_natCast i M hM
  have hi := i.isLt
  ext j
  have hj := j.isLt
  simp only [halo, pad, blk, cball, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.not_disjoint_iff]
  rw [off_eq (i - Fin.ofNat n M) j]
  set c := ((i - Fin.ofNat n M : Fin n) : ℕ)
  constructor
  · rintro ⟨k, hk1, hk2⟩
    have hk := k.isLt
    rw [off_eq] at hk2
    unfold cdist at hk1
    simp only [Nat.min_def] at hk1
    split_ifs at hc hk1 hk2 ⊢ <;> omega
  · intro h
    obtain ⟨t, ht⟩ : ∃ t, t = if c ≤ (j : ℕ) then (j : ℕ) - c else (j : ℕ) + n - c := ⟨_, rfl⟩
    rw [← ht] at h
    obtain ⟨u, hu⟩ : ∃ u, u = min (t - M) (s - 1) := ⟨_, rfl⟩
    have hu' : u = if t - M ≤ s - 1 then t - M else s - 1 := by rw [hu, Nat.min_def]
    have hkb : (if (i : ℕ) + u < n then (i : ℕ) + u else (i : ℕ) + u - n) < n := by
      split_ifs at hu' ⊢ <;> omega
    obtain ⟨k, hk⟩ : ∃ k : Fin n,
        (k : ℕ) = if (i : ℕ) + u < n then (i : ℕ) + u else (i : ℕ) + u - n :=
      ⟨⟨_, hkb⟩, rfl⟩
    refine ⟨k, ?_, ?_⟩
    · unfold cdist
      simp only [Nat.min_def]
      split_ifs at hc ht hu' hk ⊢ <;> omega
    · rw [off_eq]
      split_ifs at hc ht hu' hk ⊢ <;> omega

omit [NeZero n] in
lemma sum_val_lt (L : ℕ) (hL : L ≤ n) :
    ∑ t : Fin n, (if (t : ℕ) < L then (1 : ℝ) else 0) = L := by
  rw [Fin.sum_univ_eq_sum_range (fun t => if t < L then (1 : ℝ) else 0) n,
    ← Finset.natCast_card_filter]
  have h : (Finset.range n).filter (fun t => t < L) = Finset.range L := by
    ext t; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [h, Finset.card_range]

/-- [A block of length `len ≤ n` has `len` units](goal). -/
lemma card_blk (a : Fin n) (len : ℕ) (h : len ≤ n) : (blk a len).card = len := by
  have : ((blk a len).card : ℝ) = len := by
    rw [blk, Finset.natCast_card_filter, ← sum_val_lt len h]
    exact Fintype.sum_equiv (Equiv.subRight a) _ _ (fun k => rfl)
  exact_mod_cast this

/-- **§4.3, inclusion counts.** [`#{ℓ : j ∈ blk ℓ len} = len`](goal) for [`len ≤ n`](hyp:h), so
`Pr(j ∈ S) = s/n` for a uniform block. -/
lemma card_filter_mem_blk (j : Fin n) (len : ℕ) (h : len ≤ n) :
    ((Finset.univ.filter (fun ℓ => j ∈ blk ℓ len)).card : ℝ) = len := by
  rw [Finset.natCast_card_filter, ← sum_val_lt len h]
  exact Fintype.sum_equiv (Equiv.subLeft j) _ _ (fun ℓ =>
    if_congr (by
      rw [blk, Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩) rfl rfl)

/-- **§4.3, `s_eff = s`** (Theorem 11's formula). For [`s ≤ n`](hyp:hs) and `S` a uniform block
of length `s`, [`s_eff = m · min_j Pr(j ∈ S) = s`](goal). -/
theorem sEffIndep_blk (s : ℕ) (hs : s ≤ n) :
    sEffIndep (pushLaw (fun ℓ : Fin n => blk ℓ s)) = s := by
  rw [sEffIndep_pushLaw]
  simp only [card_filter_mem_blk _ s hs]
  exact Finset.inf'_const _ _

variable {α : Fin n → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]

/-- **§4.3, `s_eff = s` (Definition 6).** Under [a product design with nondegenerate
coordinates](hyp:hnd) and `S` a uniform block of [length `s ≤ n`](hyp:hs), independent of `W`,
[the spectral `s_eff` is `s`](goal) (Lemma 6). -/
theorem sEff_blk (D : ∀ i, FiniteDesign (α i)) (hnd : ∀ j, ∃ φ : α j → ℝ, 0 < (D j).Var φ)
    (s : ℕ) (hs : s ≤ n) :
    sEff (indepRule D (pushLaw (fun ℓ : Fin n => blk ℓ s)) (pushLaw_nonneg _)
      (pushLaw_sum_one _)) = s := by
  rw [sEff_indepRule D _ _ _ hnd, sEffIndep_blk s hs]

omit [∀ i, DecidableEq (α i)] in
/-- **Eq. (NW_start).** Under [a product design](hyp:D), with `S` a uniform block of [length
`s ≤ n`](hyp:hs) independent of `W`, `M`-hop exposure, [unit statistics](hyp:ψ) and the
drop-and-recompute proxy, [the Neyman Jackknife `(m/s_eff) ∑_A q_A (τ̂ − f^{(−A)})²` with
Theorem 11's `s_eff` is `(1/s) ∑ᵢ (τ̂ − f^{(−Sᵢ)})²`](goal). -/
theorem nw_start (D : ∀ i, FiniteDesign (α i)) (M s : ℕ) (hs : s ≤ n)
    (ψ : Fin n → (∀ i, α i) → ℝ) (w : ∀ i, α i) :
    njVar (indepRule D (pushLaw (fun ℓ : Fin n => blk ℓ s)) (pushLaw_nonneg _)
        (pushLaw_sum_one _)) (sEffIndep (pushLaw (fun ℓ : Fin n => blk ℓ s))) (tauHat ψ)
        (dropProxy (cball M) ψ) w
      = (1 / (s : ℝ)) * ∑ i, (tauHat ψ w - dropProxy (cball M) ψ (blk i s) w) ^ 2 := by
  rw [njVar_pushLaw, sEffIndep_blk s hs]

/-! ### Counting pairs in padded blocks -/

omit [NeZero n] in
/-- `#{t < L : (δ + t) mod n < L} = L − min(δ, n − δ)` (or `0`), [when `2L ≤ n + 1`](hyp:hL). -/
lemma count_mod (L δ : ℕ) (hδ : δ < n) (hL : 2 * L ≤ n + 1) :
    ((Finset.range n).filter (fun t => t < L ∧ (δ + t) % n < L)).card
      = if min δ (n - δ) < L then L - min δ (n - δ) else 0 := by
  by_cases h1 : δ < L
  · have hmin : min δ (n - δ) = δ := by rw [Nat.min_def]; split_ifs <;> omega
    have hset : (Finset.range n).filter (fun t => t < L ∧ (δ + t) % n < L)
        = Finset.range (L - δ) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨_, _, hmod⟩
        rw [Nat.mod_eq_of_lt (by omega)] at hmod; omega
      · intro ht
        refine ⟨by omega, by omega, ?_⟩
        rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [hset, Finset.card_range, hmin]
    simp [h1]
  · have hset : (Finset.range n).filter (fun t => t < L ∧ (δ + t) % n < L)
        = Finset.Ico (n - δ) L := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      constructor
      · rintro ⟨_, htL, hmod⟩
        by_cases hlt : δ + t < n
        · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
        · exact ⟨by omega, htL⟩
      · rintro ⟨h1', h2'⟩
        refine ⟨by omega, h2', ?_⟩
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [hset, Nat.card_Ico, Nat.min_def]
    split_ifs <;> omega

/-- **Key count in the proof of Proposition 10.** With `L = s + 2M` and [`2L ≤ n + 1`](hyp:hL),
[`#{i : j, k ∈ Dᵢ} = L − d(j, k)` if `d(j, k) < L`, else `0`](goal). The paper assumes `L ≤ n/2`. -/
theorem count_pad (M s : ℕ) (hL : 2 * (s + 2 * M) ≤ n + 1) (j k : Fin n) :
    ∑ i, (if j ∈ pad M s i ∧ k ∈ pad M s i then (1 : ℝ) else 0)
      = if cdist j k < s + 2 * M then (((s + 2 * M) - cdist j k : ℕ) : ℝ) else 0 := by
  set L := s + 2 * M
  -- reindex by the block start `c = i − M`, then by `t = j − c`
  have h1 : ∑ i, (if j ∈ pad M s i ∧ k ∈ pad M s i then (1 : ℝ) else 0)
      = ∑ c, (if j ∈ blk c L ∧ k ∈ blk c L then (1 : ℝ) else 0) :=
    Fintype.sum_equiv (Equiv.subRight (Fin.ofNat n M)) _ _ (fun i => rfl)
  have h2 : ∑ c, (if j ∈ blk c L ∧ k ∈ blk c L then (1 : ℝ) else 0)
      = ∑ t : Fin n, (if (t : ℕ) < L ∧ (off j k + (t : ℕ)) % n < L then (1 : ℝ) else 0) := by
    refine (Fintype.sum_equiv (Equiv.subLeft j) _ _ (fun t => ?_)).symm
    have e : k - (j - t) = (k - j) + t := by abel
    exact if_congr (by simp [blk, off, e, Fin.val_add]) rfl rfl
  have h3 := Fin.sum_univ_eq_sum_range
    (fun t => if t < L ∧ (off j k + t) % n < L then (1 : ℝ) else 0) n
  have hδ : off j k < n := (k - j).isLt
  rw [h1, h2, h3, ← Finset.natCast_card_filter, count_mod L _ hδ hL, ← cdist_eq_min_off]
  split_ifs <;> simp

/-- [The circular Bartlett weight `B_jk = max(0, 1 − d(j, k)/L)`](goal) with [bandwidth
`L`](hyp:L). -/
noncomputable def bartlett (L : ℕ) (j k : Fin n) : ℝ := max 0 (1 - (cdist j k : ℝ) / L)

/-- [The sample-centered Newey–West estimator `V̂_NW = n⁻² x'Bx`](goal) with circular Bartlett
weights of [bandwidth `L`](hyp:L), for [unit values](hyp:ψ). -/
noncomputable def vNW (L : ℕ) (ψ : Fin n → ℝ) : ℝ :=
  (1 / (n : ℝ) ^ 2) * ∑ j, ∑ k, bartlett L j k * centered ψ j * centered ψ k

omit [NeZero n] in
lemma mul_bartlett (L : ℕ) (hL : 0 < L) (j k : Fin n) :
    (L : ℝ) * bartlett L j k = if cdist j k < L then ((L - cdist j k : ℕ) : ℝ) else 0 := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  unfold bartlett
  split_ifs with h
  · rw [Nat.cast_sub h.le, max_eq_right]
    · field_simp
    · rw [sub_nonneg, div_le_one hL']; exact_mod_cast h.le
  · rw [max_eq_left, mul_zero]
    rw [sub_nonpos, le_div_iff₀ hL', one_mul]; exact_mod_cast not_lt.mp h

/-- **Proof of Proposition 10, the matrix identity.** With [`s ≥ 1`](hyp:hs) and [`2L ≤ n +
1`](hyp:hL), [`∑ᵢ vᵢvᵢ' = L·B`](goal): `#{i : j, k ∈ Dᵢ} = L · B_jk`. -/
theorem sum_pad_eq_bartlett (M s : ℕ) (hs : 1 ≤ s) (hL : 2 * (s + 2 * M) ≤ n + 1) (j k : Fin n) :
    ∑ i, (if j ∈ pad M s i ∧ k ∈ pad M s i then (1 : ℝ) else 0)
      = ((s + 2 * M : ℕ) : ℝ) * bartlett (s + 2 * M) j k := by
  rw [count_pad M s hL, mul_bartlett _ (by omega)]

/-- [The factor `(L/s)(n/(n − L))²`](goal) of eq. (NW_relation), `L = s + 2M`. -/
noncomputable def nwFactor (n s M : ℕ) : ℝ :=
  ((s + 2 * M : ℕ) : ℝ) / s * ((n : ℝ) / ((n : ℝ) - ((s + 2 * M : ℕ) : ℝ))) ^ 2

/-- Eq. (NW_relation) for values: [`(1/s) ∑ᵢ (ψ̄ − f^{(−Sᵢ)})² = (L/s)(n/(n − L))² V̂_NW`](goal)
when [`s ≥ 1`](hyp:hs), [`2L ≤ n + 1`](hyp:hL) and [`L < n`](hyp:hLn). -/
theorem nw_relation_values (M s : ℕ) (hs : 1 ≤ s) (hL : 2 * (s + 2 * M) ≤ n + 1)
    (hLn : s + 2 * M < n) (ψ : Fin n → ℝ) :
    (1 / (s : ℝ)) * ∑ i, (meanVal ψ - dropMean ψ (halo (cball M) (blk i s))) ^ 2
      = nwFactor n s M * vNW (s + 2 * M) ψ := by
  set L := s + 2 * M with hLdef
  have hcard : ∀ i : Fin n, (pad M s i).card = L := fun i => card_blk _ _ hLn.le
  have hcardU : Fintype.card (Fin n) = n := Fintype.card_fin n
  have hlt : ∀ i : Fin n, (pad M s i).card < Fintype.card (Fin n) := by
    intro i; rw [hcard, hcardU]; exact hLn
  simp only [halo_blk M s hs hLn.le]
  rw [sum_sq_meanVal_sub_dropMean ψ _ hlt]
  have hK : ∀ j k : Fin n, haloKernel (pad M s) j k
      = (L : ℝ) * bartlett L j k / ((n : ℝ) - L) ^ 2 := by
    intro j k
    unfold haloKernel
    simp only [hcard, hcardU]
    rw [← sum_pad_eq_bartlett M s hs hL j k]
    simp_rw [div_eq_mul_inv]
    rw [Finset.sum_mul]
  simp only [hK]
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hs' : (s : ℝ) ≠ 0 := by
    have : (0 : ℝ) < s := by exact_mod_cast hs
    exact this.ne'
  have hnL : (n : ℝ) - L ≠ 0 := by
    have : (L : ℝ) < n := by exact_mod_cast hLn
    linarith
  unfold nwFactor vNW
  rw [← hLdef]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  field_simp

omit [∀ i, DecidableEq (α i)] in
/-- **Proposition 10 (`NW_connection`), sharpened.** Under [a product design](hyp:D), with `S` a
uniform block of [length `s ≥ 1`](hyp:hs) independent of `W`, `M`-hop exposure, [unit
statistics](hyp:ψ), the drop-and-recompute proxy, [`2L ≤ n + 1`](hyp:hL) and [`L < n`](hyp:hLn)
(`L = s + 2M`), [the Neyman Jackknife equals `(L/s)(n/(n − L))² V̂_NW`](goal). -/
theorem nw_relation_of_two_mul_le (D : ∀ i, FiniteDesign (α i)) (M s : ℕ) (hs : 1 ≤ s)
    (hL : 2 * (s + 2 * M) ≤ n + 1) (hLn : s + 2 * M < n) (ψ : Fin n → (∀ i, α i) → ℝ)
    (w : ∀ i, α i) :
    njVar (indepRule D (pushLaw (fun ℓ : Fin n => blk ℓ s)) (pushLaw_nonneg _)
        (pushLaw_sum_one _)) (sEffIndep (pushLaw (fun ℓ : Fin n => blk ℓ s))) (tauHat ψ)
        (dropProxy (cball M) ψ) w
      = nwFactor n s M * vNW (s + 2 * M) (fun i => ψ i w) := by
  rw [nw_start D M s (by omega), ← nw_relation_values M s hs hL hLn]
  rfl

omit [∀ i, DecidableEq (α i)] in
/-- **Proposition 10 (`NW_connection`), eq. (NW_relation).** Under [a product design](hyp:D),
with `S` a uniform block of [length `s ≥ 1`](hyp:hs) independent of `W`, `M`-hop exposure on the
cycle, [unit statistics](hyp:ψ), the drop-and-recompute proxy and [`s + 2M ≤ n/2`](hyp:hL), [the
Neyman Jackknife `V̂` of eq. (NW_start) equals `((s + 2M)/s) (n/(n − s − 2M))² V̂_NW`](goal). -/
theorem nw_relation (D : ∀ i, FiniteDesign (α i)) (M s : ℕ) (hs : 1 ≤ s)
    (hL : 2 * (s + 2 * M) ≤ n) (ψ : Fin n → (∀ i, α i) → ℝ) (w : ∀ i, α i) :
    njVar (indepRule D (pushLaw (fun ℓ : Fin n => blk ℓ s)) (pushLaw_nonneg _)
        (pushLaw_sum_one _)) (sEffIndep (pushLaw (fun ℓ : Fin n => blk ℓ s))) (tauHat ψ)
        (dropProxy (cball M) ψ) w
      = nwFactor n s M * vNW (s + 2 * M) (fun i => ψ i w) :=
  nw_relation_of_two_mul_le D M s hs (by omega) (by omega) ψ w

end Cycle

/-! ### The identity fails without `L ≤ n/2` -/

/-- The unit values `ψ = (1, 0, −1, 0)` on the 4-cycle. -/
noncomputable def psiCE : Fin 4 → ℝ := ![1, 0, -1, 0]

lemma meanVal_psiCE : meanVal psiCE = 0 := by
  simp [meanVal, psiCE, Fin.sum_univ_four]

lemma dropMean_psiCE (i : Fin 4) :
    dropMean psiCE (pad 1 1 i) = psiCE (i + 2) := by
  have hc : ∀ i : Fin 4, (pad 1 1 i)ᶜ = {i + 2} := by decide
  have hk : ∀ i : Fin 4, (pad 1 1 i).card = 3 := by decide
  rw [dropMean, hc, hk, Finset.sum_singleton]
  norm_num

/-- **Proposition 10 needs a bandwidth condition.** On the 4-cycle with `s = M = 1` (`L = 3`, so
`2L = n + 2`) and [`ψ = (1, 0, −1, 0)`](hyp:psiCE), [`(1/s) ∑ᵢ (ψ̄ − f^{(−Sᵢ)})² = 2` while
`(L/s)(n/(n − L))² V̂_NW = 4`](goal). -/
theorem nw_relation_counterexample_values :
    (1 / ((1 : ℕ) : ℝ)) * ∑ i : Fin 4,
        (meanVal psiCE - dropMean psiCE (halo (cball 1) (blk i 1))) ^ 2 = 2
      ∧ nwFactor 4 1 1 * vNW (1 + 2 * 1) psiCE = 4 := by
  have hcd : ∀ j k : Fin 4, cdist j k = if j = k then 0 else if j + 2 = k then 2 else 1 := by
    decide
  constructor
  · simp only [halo_blk (n := 4) 1 1 le_rfl (by norm_num), dropMean_psiCE, meanVal_psiCE]
    simp [Fin.sum_univ_four, psiCE]
    norm_num
  · simp only [vNW, bartlett, centered, meanVal_psiCE, sub_zero, nwFactor, hcd]
    simp [Fin.sum_univ_four, psiCE]
    norm_num

/-- **Proposition 10 fails without `L ≤ n/2`.** For [any product design on the 4-cycle](hyp:D)
and `ψᵢ(W) = (1, 0, −1, 0)ᵢ`, with `s = M = 1` (`L = 3 > n/2`), [the Neyman Jackknife is `2`, not
the `4` that eq. (NW_relation) gives](goal). -/
theorem nw_relation_counterexample {α : Fin 4 → Type*} [∀ i, Fintype (α i)]
    (D : ∀ i, FiniteDesign (α i)) (w : ∀ i, α i) :
    njVar (indepRule D (pushLaw (fun ℓ : Fin 4 => blk ℓ 1)) (pushLaw_nonneg _)
        (pushLaw_sum_one _)) (sEffIndep (pushLaw (fun ℓ : Fin 4 => blk ℓ 1)))
        (tauHat (fun i (_ : ∀ i, α i) => psiCE i)) (dropProxy (cball 1) (fun i _ => psiCE i)) w
      ≠ nwFactor 4 1 1 * vNW (1 + 2 * 1) (fun i => psiCE i) := by
  rw [nw_start D 1 1 (by norm_num)]
  obtain ⟨h1, h2⟩ := nw_relation_counterexample_values
  have e : (1 / ((1 : ℕ) : ℝ)) * ∑ i : Fin 4,
      (tauHat (fun i (_ : ∀ i, α i) => psiCE i) w
        - dropProxy (cball 1) (fun i _ => psiCE i) (blk i 1) w) ^ 2 = 2 := h1
  rw [e, h2]
  norm_num

/-! ### Asymptotic equivalence -/

/-- **After Proposition 10.** For [positive `s`, `n`](hyp:hs) with [`M/s → 0`](hyp:hMs) and
[`s/n → 0`](hyp:hsn), [`((s + 2M)/s)(n/(n − s − 2M))² → 1`](goal): the factor
between `V̂` and `V̂_NW` in Proposition 10 tends to `1` when `M ≪ s ≪ n`. Only the scalar factor is
treated. -/
theorem nwFactor_tendsto_one {s M n : ℕ → ℝ} (hs : ∀ k, s k ≠ 0) (hn : ∀ k, n k ≠ 0)
    (hMs : Tendsto (fun k => M k / s k) atTop (𝓝 0))
    (hsn : Tendsto (fun k => s k / n k) atTop (𝓝 0)) :
    Tendsto (fun k => (s k + 2 * M k) / s k * (n k / (n k - (s k + 2 * M k))) ^ 2)
      atTop (𝓝 1) := by
  have e : ∀ k, (s k + 2 * M k) / s k * (n k / (n k - (s k + 2 * M k))) ^ 2
      = (1 + 2 * (M k / s k)) * ((1 - s k / n k * (1 + 2 * (M k / s k)))⁻¹) ^ 2 := by
    intro k
    have h1 : (s k + 2 * M k) / s k = 1 + 2 * (M k / s k) := by field_simp [hs k]
    have h2 : 1 - s k / n k * (1 + 2 * (M k / s k)) = (n k - (s k + 2 * M k)) / n k := by
      field_simp [hs k, hn k]
    rw [h1, h2, inv_div]
  simp only [e]
  have t1 : Tendsto (fun k => 1 + 2 * (M k / s k)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hMs.const_mul 2)
  have t2 : Tendsto (fun k => (1 - s k / n k * (1 + 2 * (M k / s k)))⁻¹) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub (hsn.mul t1)
    simpa using this.inv₀ (by norm_num)
  simpa using t1.mul (t2.pow 2)

end NeymanJackknife
end ExperimentLib
