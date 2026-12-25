/-
M41b: the §4.1 cycle examples of Ugander, Karrer, Backstrom & Kleinberg (2013), "Graph cluster
randomization: network exposure to multiple universes" (KDD 2013, arXiv:1305.6979), exactly.

The setting is the `n`-cycle and its `k`-th powers (`cyclePow n k` on `ZMod n`: `i` and `j` are
neighbors when `0 < |i − j| ≤ k` mod `n`), full neighborhood exposure, cluster randomization with
probability `p`, and outcomes `Yᵢ(σ¹) = Ȳ`, `Yᵢ(σ⁰) = 0`. Clusters are single vertices or
contiguous blocks of `c` vertices (`blockClus`: `i ↦ ⌊i/c⌋`).

* General formula: with `Y⁰ ≡ 0`, `Var τ̂ = (1/n²) ∑ᵢⱼ Y¹ᵢY¹ⱼ (p^{−|Sᵢ ∩ Sⱼ|} − 1)`
  (`var_htExp_fullExp_ctrl_zero`), for any graph and clustering.
* Singleton clusters on the cycle, `n ≥ 5`: `Var τ̂ = Ȳ²[(p⁻³ − 1) + 2(p⁻² − 1) + 2(p⁻¹ − 1)]/n`
  exactly (`var_cycle_singleton`), which is `15Ȳ²/n` at `p = 1/2` (`ugander_cycle_singleton`).
  The paper's `(15/2)Ȳ²/n + O(1/n²)` is false (`ugander_cycle_singleton_published_false`,
  `not_isBigO_cycleSingletonVar_published`); `n·Var → 15Ȳ²` (`tendsto_cycleSingletonVar`).
* Blocks of `c ≥ 2k` on the `k`-th power, `c ∣ n`, `n/c ≥ 3`:
  `Var τ̂ = Ȳ²[(p⁻¹ − 1)(c + 2k)² + (p⁻¹ − 1)²(2k)²]/(cn)` exactly (`var_cyclePow_blocks`).
  On the cycle at `p = 1/2` this is `(c + 4 + 8/c)Ȳ²/n` (`ugander_cycle_blocks`), twice the
  published `(c/2 + 2 + 4/c)Ȳ²/n` (`ugander_cycle_blocks_published_false`,
  `not_isBigO_cycleBlockVar_published`). The paper's bracketed sum is right
  (`ugander_cycle_bracket`); the factor of 2 is lost in "This reduces to".
* `c = 3` is still the optimal cluster size on the cycle: `var_cycle_three_lt` compares the
  variances at a common `n`, and `cycleConst_three_lt` the constants.
* Cycle powers with blocks of `d + 1 = 2k + 1`: exact variance `ugander_cycle_power_exact`, and the
  paper's bound `Var τ̂ ≤ Y_M²(p⁻² − 1)(3d + 2)/n` for treatment outcomes with `|Y| ≤ Y_M`
  (`ugander_cycle_power_bound`; witness `ugander_cycle_power_bound_witness`).

The proofs relabel `ZMod n` as `ZMod (n/c) × Fin c` (block, offset; `blockPt`), where translation
by a block is a graph automorphism, so the double sum is `n/c` times a sum over offsets of
`corr x A B = ∑_d ((1 + x)^{|A ∩ (d + B)|} − 1)` for the cluster-set shapes `{0}`, `{−1, 0}`,
`{0, 1}`, `{−1, 0, 1}`. See `docs/notes/ugander-proof-check.md` §2.
-/
module

public import ExperimentLib.Core.Exposure.ExposureCluster
@[expose] public section

open scoped BigOperators
open Finset Filter
open Causalean.Experimentation.DesignBased

namespace ExperimentLib

/-! ### Variance under full exposure with zero control outcomes -/

section General

variable {U C : Type*} [DecidableEq U] [Fintype C] [DecidableEq C]

/-- Under cluster randomization with [`p ∈ (0, 1]`](hyp:hp0,hp1), [the inflation of full
exposure to treatment](goal) for [units](hyp:i,j) of [a graph](hyp:G) with [a
clustering](hyp:clus) is `π¹¹ᵢⱼ/(π¹ᵢπ¹ⱼ) − 1 = p^{−|Sᵢ ∩ Sⱼ|} − 1`. -/
lemma infl_fullExp_true (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) (G : Graph U)
    (clus : U → C) (i j : U) :
    infl (design (C := C) p hp0.le hp1) (lift clus) (fullExp G true) (fullExp G true) i j
      = (1 / p) ^ (clusSet G clus i ∩ clusSet G clus j).card - 1 := by
  unfold infl
  rw [jointProb_fullExp_true_true, expProb_fullExp_true, expProb_fullExp_true]
  have h := Finset.card_union_add_card_inter (clusSet G clus i) (clusSet G clus j)
  congr 1
  rw [← pow_add, ← h, pow_add, div_pow, one_pow]
  have : p ^ (clusSet G clus i ∪ clusSet G clus j).card ≠ 0 := (pow_pos hp0 _).ne'
  have : p ^ (clusSet G clus i ∩ clusSet G clus j).card ≠ 0 := (pow_pos hp0 _).ne'
  field_simp

/-- **Variance with zero control outcomes.** Under cluster randomization with
[`p ∈ (0, 1)`](hyp:hp0,hp1), full neighborhood exposure, [properly specified](hyp:hspec)
outcomes with [`Yᵢ(σ⁰) = 0`](hyp:hμ0) on [a graph](hyp:G) with [a clustering](hyp:clus),
[`Var τ̂ = (1/n²) ∑ᵢ ∑ⱼ Y¹ᵢ Y¹ⱼ (p^{−|Sᵢ ∩ Sⱼ|} − 1)`](goal) (the paper's display
`examplevar` with `πᵢⱼ/(πᵢπⱼ)` evaluated). -/
theorem var_htExp_fullExp_ctrl_zero [Fintype U] (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (G : Graph U) (clus : U → C) (μ : U → (U → Bool) → ℝ)
    (hspec : ExposureSpec (fullExp G true) (fullExp G false) μ)
    (hμ0 : ∀ i, μ i (fun _ => false) = 0) :
    (design (C := C) p hp0.le hp1.le).Var
        (htExp (design (C := C) p hp0.le hp1.le) (lift clus) (fullExp G true)
          (fullExp G false) μ)
      = (1 / (Fintype.card U : ℝ)) ^ 2 * ∑ i, ∑ j, μ i (fun _ => true) * μ j (fun _ => true) *
          ((1 / p) ^ (clusSet G clus i ∩ clusSet G clus j).card - 1) := by
  have hq0 : 0 < 1 - p := by linarith
  rw [var_htExp _ _ _ _ μ hspec (fun i => by rw [expProb_fullExp_true]; exact (pow_pos hp0 _).ne')
    (fun i => by rw [expProb_fullExp_false]; exact (pow_pos hq0 _).ne')]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hμ0 i, hμ0 j, infl_fullExp_true p hp0 hp1.le]
  ring

/-- The [uniform response](goal) of §4.1: [`Ȳ`](hyp:Ybar) for a treated unit and `0` for a
control unit. -/
def uniformOutcome (Ybar : ℝ) : U → (U → Bool) → ℝ := fun i z => if z i then Ybar else 0

/-- The [uniform response is properly specified](goal) for full neighborhood exposure on [any
graph](hyp:G), with `Yᵢ(σ¹) = Ȳ` and `Yᵢ(σ⁰) = 0`. -/
lemma uniformOutcome_spec (G : Graph U) (Ybar : ℝ) :
    ExposureSpec (fullExp G true) (fullExp G false) (uniformOutcome Ybar) := by
  intro i z
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp [uniformOutcome, h i (G.mem_cnbhd_self i)]
  · simp [uniformOutcome, h i (G.mem_cnbhd_self i)]

end General

/-! ### The cycle, its powers, and contiguous blocks -/

/-- The [`k`-th power of the `n`-cycle](goal) on [`ZMod n`](hyp:n) with [reach `k`](hyp:k):
`j ≠ i` is a neighbor of `i` when `j = i + t` for some `|t| ≤ k`. `cyclePow n 1` is the cycle
(`i ± 1`) and, for `n > 2k`, every vertex has degree `d = 2k`. -/
noncomputable def cyclePow (n k : ℕ) : Graph (ZMod n) where
  N i := ((Icc (-(k : ℤ)) k).image (fun t : ℤ => i + (t : ZMod n))).erase i
  symm i j := by
    simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨hji, t, ⟨h1, h2⟩, rfl⟩
      exact ⟨fun h => hji h.symm, -t, ⟨by omega, by omega⟩, by push_cast; ring⟩
    · rintro ⟨hji, t, ⟨h1, h2⟩, rfl⟩
      exact ⟨fun h => hji h.symm, -t, ⟨by omega, by omega⟩, by push_cast; ring⟩
  irrefl i := by simp

lemma cnbhd_cyclePow (n k : ℕ) (i : ZMod n) :
    (cyclePow n k).cnbhd i = (Icc (-(k : ℤ)) k).image (fun t : ℤ => i + (t : ZMod n)) :=
  Finset.insert_erase (Finset.mem_image.mpr ⟨0, by simp, by simp⟩)

/-- On [the cycle](goal), the neighbors of [a vertex](hyp:i) are `i ± 1`. -/
lemma mem_cycle_N (n : ℕ) (i j : ZMod n) :
    j ∈ (cyclePow n 1).N i ↔ j ≠ i ∧ (j = i - 1 ∨ j = i ∨ j = i + 1) := by
  have hI : (Icc (-((1 : ℕ) : ℤ)) (1 : ℕ)) = {-1, 0, 1} := by decide
  simp only [cyclePow, hI, Finset.mem_erase, Finset.mem_image, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨h, t, ht, rfl⟩
    refine ⟨h, ?_⟩
    rcases ht with rfl | rfl | rfl <;> simp [sub_eq_add_neg]
  · rintro ⟨h, h' | h' | h'⟩
    · exact ⟨h, -1, by simp, by rw [h']; push_cast; ring⟩
    · exact ⟨h, 0, by simp, by rw [h']; simp⟩
    · exact ⟨h, 1, by simp, by rw [h']; simp⟩

/-- The [block clustering](goal) of [`ZMod n`](hyp:n) into [contiguous blocks of `c`
vertices](hyp:c), [labeled in `ZMod m`](hyp:m): `i ↦ ⌊i/c⌋`. For `n = mc` this is the paper's
"contiguous blocks of `c` vertices randomized together". -/
def blockClus (n c m : ℕ) (i : ZMod n) : ZMod m := ((i.val / c : ℕ) : ZMod m)

namespace UganderCycle

/-- The [vertex at offset `r` in block `b`](goal), `bc + r`, for [blocks of `c`](hyp:c) in
[`ZMod n`](hyp:n). -/
def blockPt (n c : ℕ) {m : ℕ} (b : ZMod m) (r : ℕ) : ZMod n := ((b.val * c + r : ℕ) : ZMod n)

/-- Moving `t` steps from `bc + r` lands at block `b + ⌊(r + t)/c⌋`, offset `(r + t) mod c`. -/
lemma blockPt_add (n m c : ℕ) [NeZero m] (hn : n = m * c) (hc : 0 < c) (b : ZMod m) (r : ℕ)
    (t : ℤ) :
    blockPt n c b r + (t : ZMod n)
      = blockPt n c (b + ((((r : ℤ) + t) / c : ℤ) : ZMod m)) (((r : ℤ) + t) % c).toNat := by
  have hc' : (0 : ℤ) < c := by exact_mod_cast hc
  set q := ((r : ℤ) + t) / c with hq
  set ρ := ((r : ℤ) + t) % c with hρ
  have hρ0 : 0 ≤ ρ := Int.emod_nonneg _ hc'.ne'
  have hdiv : ρ + c * q = r + t := ((Int.ediv_emod_unique hc').mp ⟨rfl, rfl⟩).1
  have hm : ((m : ℕ) : ℤ) ∣ ((b + (q : ZMod m)).val : ℤ) - ((b.val : ℤ) + q) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    ring
  obtain ⟨s, hs⟩ := hm
  unfold blockPt
  have key : (((b.val * c + r : ℕ) : ℤ) + t : ℤ)
      = (((b + (q : ZMod m)).val * c + ρ.toNat : ℕ) : ℤ) + (n : ℤ) * (-s) := by
    push_cast
    rw [Int.toNat_of_nonneg hρ0, hn]
    push_cast
    linear_combination (-(c : ℤ)) * hs - hdiv
  have := congrArg (fun z : ℤ => (z : ZMod n)) key
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
    add_zero] at this
  push_cast at this ⊢
  exact this

lemma blockPt_lt (n m c : ℕ) [NeZero m] (hn : n = m * c) (b : ZMod m) (r : ℕ) (hr : r < c) :
    b.val * c + r < n := by
  have hb := ZMod.val_lt b
  rw [hn]
  calc b.val * c + r < b.val * c + c := by omega
    _ = (b.val + 1) * c := by ring
    _ ≤ m * c := Nat.mul_le_mul_right _ hb

lemma blockPt_injective (n m c : ℕ) [NeZero m] (hn : n = m * c) :
    Function.Injective (fun u : ZMod m × Fin c => blockPt n c u.1 u.2.val) := by
  rintro ⟨b, r⟩ ⟨b', r'⟩ h
  simp only [blockPt] at h
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (blockPt_lt n m c hn b r r.isLt),
    Nat.mod_eq_of_lt (blockPt_lt n m c hn b' r' r'.isLt)] at h
  have hc : 0 < c := Nat.pos_of_ne_zero fun h0 => by subst h0; exact r.elim0
  have h1 : (b.val * c + r.val) / c = (b'.val * c + r'.val) / c := by rw [h]
  have h2 : (b.val * c + r.val) % c = (b'.val * c + r'.val) % c := by rw [h]
  rw [mul_comm, Nat.mul_add_div hc, mul_comm, Nat.mul_add_div hc,
    Nat.div_eq_of_lt r.isLt, Nat.div_eq_of_lt r'.isLt] at h1
  rw [Nat.mul_add_mod', Nat.mul_add_mod', Nat.mod_eq_of_lt r.isLt,
    Nat.mod_eq_of_lt r'.isLt] at h2
  simp only [add_zero] at h1
  exact Prod.ext (ZMod.val_injective _ h1) (Fin.ext h2)

/-- `(b, r) ↦ bc + r` is a bijection `ZMod m × Fin c → ZMod (mc)`. -/
lemma blockPt_bijective (n m c : ℕ) [NeZero n] [NeZero m] (hn : n = m * c) :
    Function.Bijective (fun u : ZMod m × Fin c => blockPt n c u.1 u.2.val) := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨blockPt_injective n m c hn, by simp [ZMod.card, hn]⟩

lemma blockClus_blockPt (n m c : ℕ) [NeZero m] (hn : n = m * c) (b : ZMod m) (r : ℕ)
    (hr : r < c) : blockClus n c m (blockPt n c b r) = b := by
  unfold blockClus blockPt
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (blockPt_lt n m c hn b r hr), mul_comm,
    Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, add_zero, ZMod.natCast_zmod_val]

/-- The [cluster set of the vertex at offset `r` in block `b`](goal), in block coordinates:
`{b + ⌊(r + t)/c⌋ : |t| ≤ k}`. -/
noncomputable def blockSet (m c k : ℕ) (b : ZMod m) (r : ℕ) : Finset (ZMod m) :=
  (Icc (-(k : ℤ)) k).image (fun t : ℤ => b + ((((r : ℤ) + t) / c : ℤ) : ZMod m))

lemma clusSet_blockPt (n m c k : ℕ) [NeZero m] (hn : n = m * c) (hc : 0 < c)
    (clus : ZMod n → ZMod m) (hclus : ∀ (b : ZMod m) (r : ℕ), r < c → clus (blockPt n c b r) = b)
    (b : ZMod m) (r : ℕ) :
    clusSet (cyclePow n k) clus (blockPt n c b r) = blockSet m c k b r := by
  have hc' : (0 : ℤ) < c := by exact_mod_cast hc
  unfold clusSet blockSet
  rw [cnbhd_cyclePow, Finset.image_image]
  refine Finset.image_congr fun t _ => ?_
  simp only [Function.comp]
  rw [blockPt_add n m c hn hc, hclus]
  have h0 := Int.emod_nonneg ((r : ℤ) + t) hc'.ne'
  have h1 := Int.emod_lt_of_pos ((r : ℤ) + t) hc'
  omega

lemma sum_sum_blockPt (n m c : ℕ) [NeZero n] [NeZero m] (hn : n = m * c)
    (F : ZMod n → ZMod n → ℝ) :
    ∑ i, ∑ j, F i j = ∑ u : ZMod m × Fin c, ∑ w : ZMod m × Fin c,
      F (blockPt n c u.1 u.2.val) (blockPt n c w.1 w.2.val) := by
  have hb := blockPt_bijective n m c hn
  refine (Fintype.sum_bijective _ hb _ _ fun u => ?_).symm
  exact (Fintype.sum_bijective _ hb _ _ fun w => rfl)

lemma blockSet_eq_image (m c k : ℕ) (b : ZMod m) (r : ℕ) :
    blockSet m c k b r = (blockSet m c k 0 r).image (b + ·) := by
  unfold blockSet
  rw [Finset.image_image]
  exact Finset.image_congr fun t _ => by simp

/-! ### Translation-invariant pair sums -/

section Corr

variable {m : ℕ}

lemma mem_image_add_left (B : Finset (ZMod m)) (d x : ZMod m) :
    x ∈ B.image (d + ·) ↔ x - d ∈ B := by
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩; simpa using hy
  · intro h; exact ⟨x - d, h, by ring⟩

lemma card_image_add_inter (A B : Finset (ZMod m)) (b b' : ZMod m) :
    (A.image (b + ·) ∩ B.image (b' + ·)).card = (A ∩ B.image ((b' - b) + ·)).card := by
  have hinj : Function.Injective (fun y : ZMod m => b + y) := add_right_injective b
  have : A.image (b + ·) ∩ B.image (b' + ·) = (A ∩ B.image ((b' - b) + ·)).image (b + ·) := by
    rw [Finset.image_inter_of_injOn _ _ hinj.injOn, Finset.image_image]
    congr 1
    exact Finset.image_congr fun y _ => by simp only [Function.comp]; ring
  rw [this, Finset.card_image_of_injective _ hinj]

lemma card_blockSet_inter (c k : ℕ) (b b' : ZMod m) (r r' : ℕ) :
    (blockSet m c k b r ∩ blockSet m c k b' r').card
      = (blockSet m c k 0 r ∩ (blockSet m c k 0 r').image ((b' - b) + ·)).card := by
  rw [blockSet_eq_image m c k b r, blockSet_eq_image m c k b' r', card_image_add_inter]

/-- For [`x`](hyp:x) and [finite sets](hyp:A,B) of `ZMod m`, the [correlation sum](goal)
`∑_d ((1 + x)^{|A ∩ (d + B)|} − 1)` over all translates of `B`. -/
noncomputable def corr [NeZero m] (x : ℝ) (A B : Finset (ZMod m)) : ℝ :=
  ∑ d, ((1 + x) ^ (A ∩ B.image (d + ·)).card - 1)

/-- The [self-overlap of `B` at shift `δ`](goal), `#{y ∈ B : y + δ ∈ B}`, for [a set](hyp:B)
and [a shift](hyp:δ). -/
def ov (B : Finset (ZMod m)) (δ : ZMod m) : ℕ := (B.filter (fun y => y + δ ∈ B)).card

/-- The [triple self-overlap](goal) `#{y ∈ B : y + 1, y + 2 ∈ B}` of [a set](hyp:B). -/
def ov3 (B : Finset (ZMod m)) : ℕ := (B.filter (fun y => y + 1 ∈ B ∧ y + 2 ∈ B)).card

variable [NeZero m]

lemma card_filter_sub_left (a : ZMod m) (P : ZMod m → Prop) [DecidablePred P] :
    (univ.filter (fun d => P (a - d))).card = (univ.filter P).card := by
  refine Finset.card_bij (fun d _ => a - d) (fun d hd => by simpa using hd)
    (fun d _ d' _ h => by simpa using h) (fun y hy => ⟨a - y, by simpa using hy, by ring⟩)

lemma sum_ind_one (a : ZMod m) (B : Finset (ZMod m)) :
    ∑ d : ZMod m, (if a ∈ B.image (d + ·) then (1 : ℝ) else 0) = B.card := by
  rw [Finset.sum_boole]
  simp only [mem_image_add_left]
  rw [card_filter_sub_left a (· ∈ B), Finset.filter_mem_eq_inter, Finset.univ_inter]

lemma sum_ind_two (a δ : ZMod m) (B : Finset (ZMod m)) :
    ∑ d : ZMod m, (if a ∈ B.image (d + ·) ∧ a + δ ∈ B.image (d + ·) then (1 : ℝ) else 0)
      = ov B δ := by
  rw [Finset.sum_boole]
  simp only [mem_image_add_left]
  have : ∀ d, (a + δ - d ∈ B) ↔ (a - d + δ ∈ B) := fun d => by rw [sub_add_eq_add_sub]
  simp only [this]
  rw [card_filter_sub_left a (fun y => y ∈ B ∧ y + δ ∈ B), ov]
  congr 2
  ext y; simp

lemma sum_ind_three (a : ZMod m) (B : Finset (ZMod m)) :
    ∑ d : ZMod m, (if a ∈ B.image (d + ·) ∧ a + 1 ∈ B.image (d + ·) ∧ a + 2 ∈ B.image (d + ·)
      then (1 : ℝ) else 0) = ov3 B := by
  rw [Finset.sum_boole]
  simp only [mem_image_add_left]
  have h1 : ∀ d, (a + 1 - d ∈ B) ↔ (a - d + 1 ∈ B) := fun d => by rw [sub_add_eq_add_sub]
  have h2 : ∀ d, (a + 2 - d ∈ B) ↔ (a - d + 2 ∈ B) := fun d => by rw [sub_add_eq_add_sub]
  simp only [h1, h2]
  rw [card_filter_sub_left a (fun y => y ∈ B ∧ y + 1 ∈ B ∧ y + 2 ∈ B), ov3]
  congr 2
  ext y; simp

/-- [`corr x {a} B = x|B|`](goal) for [a point](hyp:a) and [a set](hyp:B). -/
lemma corr_single (x : ℝ) (a : ZMod m) (B : Finset (ZMod m)) :
    corr x {a} B = x * B.card := by
  unfold corr
  have : ∀ d : ZMod m, (1 + x) ^ ({a} ∩ B.image (d + ·)).card - 1
      = x * (if a ∈ B.image (d + ·) then 1 else 0) := by
    intro d
    by_cases h : a ∈ B.image (d + ·)
    · rw [Finset.singleton_inter_of_mem h, if_pos h]; simp
    · rw [Finset.singleton_inter_of_notMem h, if_neg h]; simp
  simp only [this, ← Finset.mul_sum, sum_ind_one]

/-- For [a pair `{a, a + δ}`](hyp:a,δ) with [`δ ≠ 0`](hyp:hδ) and [a set](hyp:B),
[`corr x {a, a + δ} B = 2x|B| + x² ov(B, δ)`](goal). -/
lemma corr_pair (x : ℝ) (a δ : ZMod m) (hδ : δ ≠ 0) (B : Finset (ZMod m)) :
    corr x {a, a + δ} B = 2 * x * B.card + x ^ 2 * ov B δ := by
  unfold corr
  have hne : a ≠ a + δ := fun h => hδ (by linear_combination -h)
  have : ∀ S : Finset (ZMod m), (1 + x) ^ ({a, a + δ} ∩ S).card - 1
      = x * (if a ∈ S then 1 else 0) + x * (if a + δ ∈ S then 1 else 0)
        + x ^ 2 * (if a ∈ S ∧ a + δ ∈ S then 1 else 0) := by
    intro S
    by_cases h1 : a ∈ S <;> by_cases h2 : a + δ ∈ S
    · rw [Finset.insert_inter_of_mem h1, Finset.singleton_inter_of_mem h2,
        Finset.card_pair hne]; simp [h1, h2]; ring
    · rw [Finset.insert_inter_of_mem h1, Finset.singleton_inter_of_notMem h2]; simp [h1, h2]
    · rw [Finset.insert_inter_of_notMem h1, Finset.singleton_inter_of_mem h2]; simp [h1, h2]
    · rw [Finset.insert_inter_of_notMem h1, Finset.singleton_inter_of_notMem h2]; simp [h1, h2]
  simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, sum_ind_one, sum_ind_two]
  ring

/-- For [a run `{a, a + 1, a + 2}`](hyp:a) of three distinct points ([`1, 2 ≠ 0`](hyp:h1,h2))
and [a set](hyp:B), [`corr x {a, a+1, a+2} B = 3x|B| + x²(2 ov(B,1) + ov(B,2)) + x³ ov₃(B)`](goal).
-/
lemma corr_triple (x : ℝ) (a : ZMod m) (h1 : (1 : ZMod m) ≠ 0) (h2 : (2 : ZMod m) ≠ 0)
    (B : Finset (ZMod m)) :
    corr x {a, a + 1, a + 2} B
      = 3 * x * B.card + x ^ 2 * (2 * ov B 1 + ov B 2) + x ^ 3 * ov3 B := by
  unfold corr
  have n01 : a ≠ a + 1 := fun h => h1 (by linear_combination -h)
  have n02 : a ≠ a + 2 := fun h => h2 (by linear_combination -h)
  have n12 : a + 1 ≠ a + 2 := fun h => h1 (by linear_combination -h)
  have : ∀ S : Finset (ZMod m), (1 + x) ^ ({a, a + 1, a + 2} ∩ S).card - 1
      = x * (if a ∈ S then 1 else 0) + x * (if a + 1 ∈ S then 1 else 0)
        + x * (if a + 2 ∈ S then 1 else 0)
        + x ^ 2 * (if a ∈ S ∧ a + 1 ∈ S then 1 else 0)
        + x ^ 2 * (if a ∈ S ∧ a + 2 ∈ S then 1 else 0)
        + x ^ 2 * (if a + 1 ∈ S ∧ a + 1 + 1 ∈ S then 1 else 0)
        + x ^ 3 * (if a ∈ S ∧ a + 1 ∈ S ∧ a + 2 ∈ S then 1 else 0) := by
    intro S
    have e : a + 1 + 1 = a + 2 := by ring
    rw [e, ← Finset.filter_mem_eq_inter, Finset.card_filter,
      Finset.sum_insert (by simp [n01, n02]), Finset.sum_insert (by simp [n12]),
      Finset.sum_singleton]
    by_cases ha : a ∈ S <;> by_cases hb : a + 1 ∈ S <;> by_cases hc : a + 2 ∈ S <;>
      simp [ha, hb, hc] <;> ring
  simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, sum_ind_one, sum_ind_three]
  rw [sum_ind_two a 1 B, sum_ind_two (a + 1) 1 B]
  have e2 := sum_ind_two a 2 B
  simp only [e2]
  ring

end Corr

/-- **Reduction to offsets.** For [`n = mc`](hyp:hn) with [`c > 0`](hyp:hc) and [a clustering
that labels block `b` by `b`](hyp:hclus), [the double sum over vertex pairs of
`(1 + x)^{|Sᵢ ∩ Sⱼ|} − 1` on the `k`-th power of the cycle is
`m ∑_{r, r'} corr x A_r A_{r'}`](goal),
where `A_r` is the cluster set of offset `r` in block `0`. -/
lemma sum_blocks_eq (n m c k : ℕ) [NeZero n] [NeZero m] (hn : n = m * c) (hc : 0 < c)
    (clus : ZMod n → ZMod m) (hclus : ∀ (b : ZMod m) (r : ℕ), r < c → clus (blockPt n c b r) = b)
    (x : ℝ) :
    ∑ i, ∑ j, ((1 + x) ^ (clusSet (cyclePow n k) clus i ∩ clusSet (cyclePow n k) clus j).card - 1)
      = m * ∑ r : Fin c, ∑ r' : Fin c,
          corr x (blockSet m c k 0 r.val) (blockSet m c k 0 r'.val) := by
  rw [sum_sum_blockPt n m c hn]
  simp only [clusSet_blockPt n m c k hn hc clus hclus]
  simp only [card_blockSet_inter]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  have hconst : ∀ b : ZMod m, ∑ r : Fin c, ∑ b' : ZMod m, ∑ r' : Fin c,
      ((1 + x) ^ (blockSet m c k 0 r.val ∩
        (blockSet m c k 0 r'.val).image ((b' - b) + ·)).card - 1)
      = ∑ r : Fin c, ∑ r' : Fin c, corr x (blockSet m c k 0 r.val) (blockSet m c k 0 r'.val) := by
    intro b
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r' _ => ?_
    unfold corr
    exact Fintype.sum_equiv (Equiv.subRight b) _ _ fun b' => rfl
  simp only [hconst, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]

/-! ### The shapes of the cluster sets -/

lemma natCast_zmod_ne_zero {j m : ℕ} (h0 : 0 < j) (h : j < m) : (j : ZMod m) ≠ 0 := by
  intro h'
  rw [ZMod.natCast_eq_zero_iff] at h'
  exact absurd (Nat.le_of_dvd h0 h') (by omega)

lemma one_ne_zero_of {m : ℕ} (hm : 2 ≤ m) : (1 : ZMod m) ≠ 0 := by
  exact_mod_cast natCast_zmod_ne_zero (j := 1) (by omega) (by omega)

lemma two_ne_zero_of {m : ℕ} (hm : 3 ≤ m) : (2 : ZMod m) ≠ 0 := by
  exact_mod_cast natCast_zmod_ne_zero (j := 2) (by omega) (by omega)

lemma three_ne_zero_of {m : ℕ} (hm : 4 ≤ m) : (3 : ZMod m) ≠ 0 := by
  exact_mod_cast natCast_zmod_ne_zero (j := 3) (by omega) (by omega)

lemma four_ne_zero_of {m : ℕ} (hm : 5 ≤ m) : (4 : ZMod m) ≠ 0 := by
  exact_mod_cast natCast_zmod_ne_zero (j := 4) (by omega) (by omega)

lemma blockSet_zero (m c k : ℕ) (r : ℕ) :
    blockSet m c k 0 r
      = ((Icc (-(k : ℤ)) k).image (fun t : ℤ => ((r : ℤ) + t) / c)).image (Int.cast) := by
  unfold blockSet
  rw [Finset.image_image]
  exact Finset.image_congr fun t _ => by simp

lemma image_div_left {c k r : ℕ} (hk : 1 ≤ k) (hck : 2 * k ≤ c) (hr : r < k) :
    (Icc (-(k : ℤ)) k).image (fun t : ℤ => ((r : ℤ) + t) / c) = {-1, 0} := by
  have hc : (0 : ℤ) < c := by omega
  ext y
  simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
    have lo : -1 ≤ ((r : ℤ) + t) / c := (Int.le_ediv_iff_mul_le hc).mpr (by omega)
    have hi : ((r : ℤ) + t) / c < 1 := (Int.ediv_lt_iff_lt_mul hc).mpr (by omega)
    omega
  · rintro (rfl | rfl)
    · refine ⟨-(k : ℤ), ⟨le_rfl, by omega⟩, le_antisymm ?_ ?_⟩
      · have := (Int.ediv_lt_iff_lt_mul hc (a := (r : ℤ) + -(k : ℤ)) (b := 0)).mpr (by omega)
        omega
      · exact (Int.le_ediv_iff_mul_le hc).mpr (by omega)
    · exact ⟨0, ⟨by omega, by omega⟩, by simpa using Int.ediv_eq_zero_of_lt (by omega) (by omega)⟩

lemma image_div_mid {c k r : ℕ} (hr : k ≤ r) (hrc : r + k < c) :
    (Icc (-(k : ℤ)) k).image (fun t : ℤ => ((r : ℤ) + t) / c) = {0} := by
  ext y
  simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_singleton]
  constructor
  · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
    exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
  · rintro rfl
    exact ⟨0, ⟨by omega, by omega⟩, by simpa using Int.ediv_eq_zero_of_lt (by omega) (by omega)⟩

lemma image_div_right {c k r : ℕ} (hk : 1 ≤ k) (hck : 2 * k ≤ c) (hr : c ≤ r + k)
    (hrc : r < c) :
    (Icc (-(k : ℤ)) k).image (fun t : ℤ => ((r : ℤ) + t) / c) = {0, 1} := by
  have hc : (0 : ℤ) < c := by omega
  ext y
  simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
    have lo : 0 ≤ ((r : ℤ) + t) / c := (Int.le_ediv_iff_mul_le hc).mpr (by omega)
    have hi : ((r : ℤ) + t) / c < 2 := (Int.ediv_lt_iff_lt_mul hc).mpr (by omega)
    omega
  · rintro (rfl | rfl)
    · exact ⟨-(k : ℤ), ⟨le_rfl, by omega⟩, Int.ediv_eq_zero_of_lt (by omega) (by omega)⟩
    · refine ⟨(k : ℤ), ⟨by omega, le_rfl⟩, le_antisymm ?_ ?_⟩
      · have := (Int.ediv_lt_iff_lt_mul hc (a := (r : ℤ) + (k : ℤ)) (b := 2)).mpr (by omega)
        omega
      · exact (Int.le_ediv_iff_mul_le hc).mpr (by omega)

/-- With blocks of `c ≥ 2k`, the first `k` offsets of a block see the block to their left:
`A_r = {−1, 0}`. -/
lemma blockSet_left (m : ℕ) {c k r : ℕ} (hk : 1 ≤ k) (hck : 2 * k ≤ c) (hr : r < k) :
    blockSet m c k 0 r = {-1, 0} := by
  rw [blockSet_zero, image_div_left hk hck hr]; simp

/-- Interior offsets see only their own block: `A_r = {0}`. -/
lemma blockSet_mid (m : ℕ) {c k r : ℕ} (hr : k ≤ r) (hrc : r + k < c) :
    blockSet m c k 0 r = {0} := by
  rw [blockSet_zero, image_div_mid hr hrc]; simp

/-- The last `k` offsets see the block to their right: `A_r = {0, 1}`. -/
lemma blockSet_right (m : ℕ) {c k r : ℕ} (hk : 1 ≤ k) (hck : 2 * k ≤ c) (hr : c ≤ r + k)
    (hrc : r < c) : blockSet m c k 0 r = {0, 1} := by
  rw [blockSet_zero, image_div_right hk hck hr hrc]; simp

/-- Singleton clusters on the cycle: `A_0 = {−1, 0, 1}`. -/
lemma blockSet_single (m : ℕ) : blockSet m 1 1 0 0 = {-1, 0, 1} := by
  rw [blockSet_zero]
  have : (Icc (-((1 : ℕ) : ℤ)) (1 : ℕ)).image (fun t : ℤ => (((0 : ℕ) : ℤ) + t) / ((1 : ℕ) : ℤ))
      = {-1, 0, 1} := by decide
  rw [this]; simp

section Values

variable {m : ℕ}

lemma card_L (hm : 2 ≤ m) : ({-1, 0} : Finset (ZMod m)).card = 2 := by
  have h1 := one_ne_zero_of hm
  rw [Finset.card_pair (by simpa using h1)]

lemma card_R (hm : 2 ≤ m) : ({0, 1} : Finset (ZMod m)).card = 2 := by
  have h1 := one_ne_zero_of hm
  rw [Finset.card_pair (Ne.symm h1)]

lemma ov_I (hm : 2 ≤ m) : ov ({0} : Finset (ZMod m)) 1 = 0 := by
  have h1 := one_ne_zero_of hm
  simp [ov, h1]

lemma ov_L (hm : 3 ≤ m) : ov ({-1, 0} : Finset (ZMod m)) 1 = 1 := by
  have h1 := one_ne_zero_of (by omega : 2 ≤ m)
  have h2 := two_ne_zero_of hm
  have h1n : (1 : ZMod m) ≠ -1 := fun h => h2 (by linear_combination h)
  simp [ov, Finset.filter_insert, h1, h1n]

lemma ov_R (hm : 3 ≤ m) : ov ({0, 1} : Finset (ZMod m)) 1 = 1 := by
  have h1 := one_ne_zero_of (by omega : 2 ≤ m)
  have h2 := two_ne_zero_of hm
  have h20 : (1 + 1 : ZMod m) ≠ 0 := fun h => h2 (by linear_combination h)
  simp [ov, Finset.filter_insert, Finset.filter_singleton, h1, h20]

/-- `−1, 0, 1, 2, 3` are distinct in `ZMod m` for `m ≥ 5`. -/
lemma zmod_facts (hm : 5 ≤ m) :
    (1 : ZMod m) ≠ 0 ∧ (2 : ZMod m) ≠ 0 ∧ (2 : ZMod m) ≠ 1 ∧ (2 : ZMod m) ≠ -1
      ∧ (3 : ZMod m) ≠ 0 ∧ (3 : ZMod m) ≠ 1 ∧ (3 : ZMod m) ≠ -1 ∧ (1 : ZMod m) ≠ -1
      ∧ (-1 : ZMod m) ≠ 0 := by
  have h1 := one_ne_zero_of (by omega : 2 ≤ m)
  have h2 := two_ne_zero_of (by omega : 3 ≤ m)
  have h3 := three_ne_zero_of (by omega : 4 ≤ m)
  have h4 := four_ne_zero_of hm
  refine ⟨h1, h2, fun h => h1 (by linear_combination h), fun h => h3 (by linear_combination h),
    h3, fun h => h2 (by linear_combination h), fun h => h4 (by linear_combination h),
    fun h => h2 (by linear_combination h), fun h => h1 (by linear_combination -h)⟩

lemma card_F (hm : 5 ≤ m) : ({-1, 0, 1} : Finset (ZMod m)).card = 3 := by
  obtain ⟨h1, -, -, -, -, -, -, h1n, hn0⟩ := zmod_facts hm
  rw [Finset.card_insert_of_notMem (by simp [hn0, Ne.symm h1n]), Finset.card_pair (Ne.symm h1)]

lemma ov_F_one (hm : 5 ≤ m) : ov ({-1, 0, 1} : Finset (ZMod m)) 1 = 2 := by
  obtain ⟨h1, h2, h21, h2n, h3, h31, h3n, h1n, hn0⟩ := zmod_facts hm
  simp only [ov, Finset.filter_insert, Finset.filter_singleton, Finset.mem_insert,
    Finset.mem_singleton]
  norm_num [h1, h2, h21, h2n, h3, h31, h3n, h1n, hn0]

lemma ov_F_two (hm : 5 ≤ m) : ov ({-1, 0, 1} : Finset (ZMod m)) 2 = 1 := by
  obtain ⟨h1, h2, h21, h2n, h3, h31, h3n, h1n, hn0⟩ := zmod_facts hm
  simp only [ov, Finset.filter_insert, Finset.filter_singleton, Finset.mem_insert,
    Finset.mem_singleton]
  norm_num [h1, h2, h21, h2n, h3, h31, h3n, h1n, hn0]

lemma ov3_F (hm : 5 ≤ m) : ov3 ({-1, 0, 1} : Finset (ZMod m)) = 1 := by
  obtain ⟨h1, h2, h21, h2n, h3, h31, h3n, h1n, hn0⟩ := zmod_facts hm
  simp only [ov3, Finset.filter_insert, Finset.filter_singleton, Finset.mem_insert,
    Finset.mem_singleton]
  norm_num [h1, h2, h21, h2n, h3, h31, h3n, h1n, hn0]

variable [NeZero m]

/-- For blocks of `c ≥ 2k` and `m ≥ 3` blocks, `corr x A_r B = x|A_r||B| + x² ov(A_r,1) ov(B,1)`. -/
lemma corr_shape {c k : ℕ} (hk : 1 ≤ k) (hck : 2 * k ≤ c) (hm : 3 ≤ m) {r : ℕ} (hr : r < c)
    (x : ℝ) (B : Finset (ZMod m)) :
    corr x (blockSet m c k 0 r) B = x * (blockSet m c k 0 r).card * B.card
      + x ^ 2 * ov (blockSet m c k 0 r) 1 * ov B 1 := by
  have h1 := one_ne_zero_of (by omega : 2 ≤ m)
  by_cases hl : r < k
  · have e : ({-1, 0} : Finset (ZMod m)) = {-1, -1 + 1} := by norm_num
    rw [blockSet_left m hk hck hl, e, corr_pair x (-1) 1 h1 B, ← e, card_L (by omega),
      ov_L hm]
    push_cast; ring
  by_cases hmid : r + k < c
  · rw [blockSet_mid m (by omega) hmid, corr_single, ov_I (by omega)]
    simp
  · have e : ({0, 1} : Finset (ZMod m)) = {0, 0 + 1} := by norm_num
    rw [blockSet_right m hk hck (by omega) hr, e, corr_pair x 0 1 h1 B, ← e, card_R (by omega),
      ov_R hm]
    push_cast; ring

omit [NeZero m] in
/-- `∑_r |A_r| = c + 2k`: each vertex touches `c + 2k` cluster–vertex incidences per block. -/
lemma sum_card_shapes {c k : ℕ} (hk : 1 ≤ k) (hck : 2 * k ≤ c) (hm : 3 ≤ m) :
    ∑ r : Fin c, ((blockSet m c k 0 r.val).card : ℝ) = c + 2 * k := by
  rw [Fin.sum_univ_eq_sum_range (fun r => ((blockSet m c k 0 r).card : ℝ)) c]
  obtain ⟨j, hj⟩ : ∃ j, c = k + j + k := ⟨c - 2 * k, by omega⟩
  have hrange : Finset.range c = Finset.range (k + j + k) := by rw [← hj]
  rw [hrange, Finset.sum_range_add, Finset.sum_range_add]
  have s1 : ∑ x ∈ Finset.range k, ((blockSet m c k 0 x).card : ℝ) = ∑ _x ∈ Finset.range k, 2 :=
    Finset.sum_congr rfl fun x hx => by
      rw [blockSet_left m hk hck (Finset.mem_range.mp hx), card_L (by omega)]; norm_num
  have s2 : ∑ x ∈ Finset.range j, ((blockSet m c k 0 (k + x)).card : ℝ)
      = ∑ _x ∈ Finset.range j, 1 :=
    Finset.sum_congr rfl fun x hx => by
      have := Finset.mem_range.mp hx
      rw [blockSet_mid m (by omega) (by omega)]; simp
  have s3 : ∑ x ∈ Finset.range k, ((blockSet m c k 0 (k + j + x)).card : ℝ)
      = ∑ _x ∈ Finset.range k, 2 :=
    Finset.sum_congr rfl fun x hx => by
      have := Finset.mem_range.mp hx
      rw [blockSet_right m hk hck (by omega) (by omega), card_R (by omega)]; norm_num
  rw [s1, s2, s3]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hj]; push_cast; ring

omit [NeZero m] in
/-- `∑_r ov(A_r, 1) = 2k`: the offsets whose cluster set is a pair. -/
lemma sum_ov_shapes {c k : ℕ} (hk : 1 ≤ k) (hck : 2 * k ≤ c) (hm : 3 ≤ m) :
    ∑ r : Fin c, ((ov (blockSet m c k 0 r.val) 1 : ℕ) : ℝ) = 2 * k := by
  rw [Fin.sum_univ_eq_sum_range (fun r => ((ov (blockSet m c k 0 r) 1 : ℕ) : ℝ)) c]
  obtain ⟨j, hj⟩ : ∃ j, c = k + j + k := ⟨c - 2 * k, by omega⟩
  have hrange : Finset.range c = Finset.range (k + j + k) := by rw [← hj]
  rw [hrange, Finset.sum_range_add, Finset.sum_range_add]
  have s1 : ∑ x ∈ Finset.range k, ((ov (blockSet m c k 0 x) 1 : ℕ) : ℝ)
      = ∑ _x ∈ Finset.range k, 1 :=
    Finset.sum_congr rfl fun x hx => by
      rw [blockSet_left m hk hck (Finset.mem_range.mp hx), ov_L hm]; norm_num
  have s2 : ∑ x ∈ Finset.range j, ((ov (blockSet m c k 0 (k + x)) 1 : ℕ) : ℝ)
      = ∑ _x ∈ Finset.range j, 0 :=
    Finset.sum_congr rfl fun x hx => by
      have := Finset.mem_range.mp hx
      rw [blockSet_mid m (by omega) (by omega), ov_I (by omega)]; simp
  have s3 : ∑ x ∈ Finset.range k, ((ov (blockSet m c k 0 (k + j + x)) 1 : ℕ) : ℝ)
      = ∑ _x ∈ Finset.range k, 1 :=
    Finset.sum_congr rfl fun x hx => by
      have := Finset.mem_range.mp hx
      rw [blockSet_right m hk hck (by omega) (by omega), ov_R hm]; norm_num
  rw [s1, s2, s3]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

end Values

/-- **Blocks of `c ≥ 2k` on the `k`-th power of the cycle.** For [`n = mc`](hyp:hn) with
[`k ≥ 1`](hyp:hk), [`c ≥ 2k`](hyp:hck), [at least three blocks](hyp:hm) and [a clustering that
labels each block](hyp:hclus), [`∑ᵢⱼ ((1 + x)^{|Sᵢ ∩ Sⱼ|} − 1) = m[x(c + 2k)² + x²(2k)²]`](goal).
-/
theorem sum_cyclePow_blocks (n m c k : ℕ) [NeZero n] [NeZero m] (hn : n = m * c) (hk : 1 ≤ k)
    (hck : 2 * k ≤ c) (hm : 3 ≤ m) (clus : ZMod n → ZMod m)
    (hclus : ∀ (b : ZMod m) (r : ℕ), r < c → clus (blockPt n c b r) = b) (x : ℝ) :
    ∑ i, ∑ j, ((1 + x) ^ (clusSet (cyclePow n k) clus i ∩ clusSet (cyclePow n k) clus j).card - 1)
      = m * (x * (c + 2 * k) ^ 2 + x ^ 2 * (2 * k) ^ 2) := by
  rw [sum_blocks_eq n m c k hn (by omega) clus hclus x]
  congr 1
  have : ∀ r r' : Fin c, corr x (blockSet m c k 0 r.val) (blockSet m c k 0 r'.val)
      = x * (blockSet m c k 0 r.val).card * (blockSet m c k 0 r'.val).card
        + x ^ 2 * ov (blockSet m c k 0 r.val) 1 * ov (blockSet m c k 0 r'.val) 1 :=
    fun r r' => corr_shape hk hck hm r.isLt x _
  simp only [this, Finset.sum_add_distrib]
  simp only [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [sum_card_shapes hk hck hm, sum_ov_shapes hk hck hm]
  ring

/-- **Singleton-type cluster sets on the cycle.** For [`n = m`](hyp:hn) vertices with
[`m ≥ 5`](hyp:hm)
and [a clustering that puts each vertex in its own cluster](hyp:hclus),
[`∑ᵢⱼ ((1 + x)^{|Sᵢ ∩ Sⱼ|} − 1) = m(9x + 5x² + x³)`](goal). -/
theorem sum_cycle_singleton (n m : ℕ) [NeZero n] [NeZero m] (hn : n = m * 1) (hm : 5 ≤ m)
    (clus : ZMod n → ZMod m)
    (hclus : ∀ (b : ZMod m) (r : ℕ), r < 1 → clus (blockPt n 1 b r) = b) (x : ℝ) :
    ∑ i, ∑ j, ((1 + x) ^ (clusSet (cyclePow n 1) clus i ∩ clusSet (cyclePow n 1) clus j).card - 1)
      = m * (9 * x + 5 * x ^ 2 + x ^ 3) := by
  rw [sum_blocks_eq n m 1 1 hn one_pos clus hclus x]
  congr 1
  obtain ⟨h1, h2, -⟩ := zmod_facts hm
  have e : ({-1, 0, 1} : Finset (ZMod m)) = {-1, -1 + 1, -1 + 2} := by norm_num
  simp only [Fintype.sum_unique, Fin.default_eq_zero, Fin.val_zero, blockSet_single]
  rw [e, corr_triple x (-1) h1 h2, ← e, card_F hm, ov_F_one hm, ov_F_two hm, ov3_F hm]
  push_cast; ring

end UganderCycle

open UganderCycle

/-! ### Exact variances -/

/-- **Blocks on cycle powers, exact.** On [the `k`-th power of the `n`-cycle](hyp:hk) with
[contiguous blocks of `c ≥ 2k` vertices](hyp:hck), [`c ∣ n` with `n/c = m ≥ 3`](hyp:hn,hm),
cluster randomization with [`p ∈ (0, 1)`](hyp:hp0,hp1), full neighborhood exposure and
[properly specified](hyp:hspec) outcomes [`Yᵢ(σ¹) = Ȳ`, `Yᵢ(σ⁰) = 0`](hyp:hμ1,hμ0),
[`Var τ̂ = Ȳ²[(p⁻¹ − 1)(c + 2k)² + (p⁻¹ − 1)²(2k)²]/(cn)`](goal). -/
theorem var_cyclePow_blocks (n m c k : ℕ) [NeZero n] [NeZero m] (hn : n = m * c) (hk : 1 ≤ k)
    (hck : 2 * k ≤ c) (hm : 3 ≤ m) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (μ : ZMod n → (ZMod n → Bool) → ℝ)
    (hspec : ExposureSpec (fullExp (cyclePow n k) true) (fullExp (cyclePow n k) false) μ)
    (Ybar : ℝ) (hμ1 : ∀ i, μ i (fun _ => true) = Ybar) (hμ0 : ∀ i, μ i (fun _ => false) = 0) :
    (design (C := ZMod m) p hp0.le hp1.le).Var
        (htExp (design (C := ZMod m) p hp0.le hp1.le) (lift (blockClus n c m))
          (fullExp (cyclePow n k) true) (fullExp (cyclePow n k) false) μ)
      = Ybar ^ 2 * ((1 / p - 1) * (c + 2 * k) ^ 2 + (1 / p - 1) ^ 2 * (2 * k) ^ 2)
          / (c * n) := by
  rw [var_htExp_fullExp_ctrl_zero p hp0 hp1 _ _ μ hspec hμ0]
  simp only [hμ1]
  have hsum := sum_cyclePow_blocks n m c k hn hk hck hm (blockClus n c m)
    (fun b r hr => blockClus_blockPt n m c hn b r hr) (1 / p - 1)
  rw [show (1 : ℝ) + (1 / p - 1) = 1 / p by ring] at hsum
  have hpull : ∀ g : ZMod n → ZMod n → ℝ, ∑ i, ∑ j, Ybar * Ybar * g i j
      = Ybar ^ 2 * ∑ i, ∑ j, g i j := fun g => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]; ring_nf
  rw [hpull, hsum, ZMod.card]
  have hc0 : (c : ℝ) ≠ 0 := by norm_cast; omega
  have hm0 : (m : ℝ) ≠ 0 := by norm_cast; omega
  subst hn
  push_cast
  field_simp

/-- **Singleton clusters on the cycle, exact, any `p`.** On [the `n`-cycle with `n ≥ 5`](hyp:hn),
each vertex its own cluster, [`p ∈ (0, 1)`](hyp:hp0,hp1), full neighborhood exposure and
[properly specified](hyp:hspec) outcomes [`Yᵢ(σ¹) = Ȳ`, `Yᵢ(σ⁰) = 0`](hyp:hμ1,hμ0),
[`Var τ̂ = Ȳ²[(p⁻³ − 1) + 2(p⁻² − 1) + 2(p⁻¹ − 1)]/n`](goal): the diagonal, the two vertices
at distance 1 and the two at distance 2. -/
theorem var_cycle_singleton (n : ℕ) [NeZero n] (hn : 5 ≤ n) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (μ : ZMod n → (ZMod n → Bool) → ℝ)
    (hspec : ExposureSpec (fullExp (cyclePow n 1) true) (fullExp (cyclePow n 1) false) μ)
    (Ybar : ℝ) (hμ1 : ∀ i, μ i (fun _ => true) = Ybar) (hμ0 : ∀ i, μ i (fun _ => false) = 0) :
    (design (C := ZMod n) p hp0.le hp1.le).Var
        (htExp (design (C := ZMod n) p hp0.le hp1.le) (lift id)
          (fullExp (cyclePow n 1) true) (fullExp (cyclePow n 1) false) μ)
      = Ybar ^ 2 * (((1 / p) ^ 3 - 1) + 2 * ((1 / p) ^ 2 - 1) + 2 * (1 / p - 1)) / n := by
  rw [var_htExp_fullExp_ctrl_zero p hp0 hp1 _ _ μ hspec hμ0]
  simp only [hμ1]
  have hsum := sum_cycle_singleton n n (by ring) hn id
    (fun b r hr => by
      obtain rfl : r = 0 := by omega
      simp [blockPt]) (1 / p - 1)
  rw [show (1 : ℝ) + (1 / p - 1) = 1 / p by ring] at hsum
  have hpull : ∀ g : ZMod n → ZMod n → ℝ, ∑ i, ∑ j, Ybar * Ybar * g i j
      = Ybar ^ 2 * ∑ i, ∑ j, g i j := fun g => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]; ring_nf
  rw [hpull, hsum, ZMod.card]
  have hn0 : (n : ℝ) ≠ 0 := by norm_cast; omega
  field_simp
  ring

/-! ### The §4.1 claims -/

/-- **§4.1, singleton clusters.** "We obtain `Var(τ̂(Z)) = (15/2)Ȳ²(1/n) + O(1/n²)`." On [the
`n`-cycle with `n ≥ 5`](hyp:hn) at `p = 1/2`, with [properly specified](hyp:hspec) outcomes
[`Yᵢ(σ¹) = Ȳ`, `Yᵢ(σ⁰) = 0`](hyp:hμ1,hμ0), [`Var τ̂ = 15Ȳ²/n` exactly](goal): twice the
published constant. -/
theorem ugander_cycle_singleton (n : ℕ) [NeZero n] (hn : 5 ≤ n)
    (μ : ZMod n → (ZMod n → Bool) → ℝ)
    (hspec : ExposureSpec (fullExp (cyclePow n 1) true) (fullExp (cyclePow n 1) false) μ)
    (Ybar : ℝ) (hμ1 : ∀ i, μ i (fun _ => true) = Ybar) (hμ0 : ∀ i, μ i (fun _ => false) = 0) :
    (design (C := ZMod n) (1 / 2) (by norm_num) (by norm_num)).Var
        (htExp (design (C := ZMod n) (1 / 2) (by norm_num) (by norm_num)) (lift id)
          (fullExp (cyclePow n 1) true) (fullExp (cyclePow n 1) false) μ)
      = 15 * Ybar ^ 2 / n := by
  rw [var_cycle_singleton n hn (1 / 2) (by norm_num) (by norm_num) μ hspec Ybar hμ1 hμ0]
  ring

/-- **The published singleton constant is wrong.** Under the hypotheses of
`ugander_cycle_singleton` with [`Ȳ ≠ 0`](hyp:hY), [`n · Var τ̂ ≠ (15/2)Ȳ²`](goal). -/
theorem ugander_cycle_singleton_published_false (n : ℕ) [NeZero n] (hn : 5 ≤ n)
    (μ : ZMod n → (ZMod n → Bool) → ℝ)
    (hspec : ExposureSpec (fullExp (cyclePow n 1) true) (fullExp (cyclePow n 1) false) μ)
    (Ybar : ℝ) (hY : Ybar ≠ 0) (hμ1 : ∀ i, μ i (fun _ => true) = Ybar)
    (hμ0 : ∀ i, μ i (fun _ => false) = 0) :
    (n : ℝ) * (design (C := ZMod n) (1 / 2) (by norm_num) (by norm_num)).Var
        (htExp (design (C := ZMod n) (1 / 2) (by norm_num) (by norm_num)) (lift id)
          (fullExp (cyclePow n 1) true) (fullExp (cyclePow n 1) false) μ)
      ≠ 15 / 2 * Ybar ^ 2 := by
  rw [ugander_cycle_singleton n hn μ hspec Ybar hμ1 hμ0]
  have hn0 : (n : ℝ) ≠ 0 := by norm_cast; omega
  have hY2 : 0 < Ybar ^ 2 := by positivity
  rw [mul_div_cancel₀ _ hn0]
  intro h; linarith

/-- The [variance of `τ̂` on the `(N + 5)`-cycle](goal) with singleton clusters, `p = 1/2` and
[uniform response `Ȳ`](hyp:Ybar): the sequence behind the paper's asymptotic claim. -/
noncomputable def cycleSingletonVar (Ybar : ℝ) (N : ℕ) : ℝ :=
  (design (C := ZMod (N + 5)) (1 / 2) (by norm_num) (by norm_num)).Var
    (htExp (design (C := ZMod (N + 5)) (1 / 2) (by norm_num) (by norm_num)) (lift id)
      (fullExp (cyclePow (N + 5) 1) true) (fullExp (cyclePow (N + 5) 1) false)
      (uniformOutcome Ybar))

lemma cycleSingletonVar_eq (Ybar : ℝ) (N : ℕ) :
    cycleSingletonVar Ybar N = 15 * Ybar ^ 2 / ((N + 5 : ℕ) : ℝ) :=
  ugander_cycle_singleton (N + 5) (by omega) _ (uniformOutcome_spec _ Ybar) Ybar
    (fun _ => by simp [uniformOutcome]) (fun _ => by simp [uniformOutcome])

/-- **The correct limit.** For [any `Ȳ`](hyp:Ybar), [`n · Var τ̂ → 15Ȳ²`](goal) along the cycles
`n = N + 5` (it is constant). -/
theorem tendsto_cycleSingletonVar (Ybar : ℝ) :
    Tendsto (fun N : ℕ => ((N + 5 : ℕ) : ℝ) * cycleSingletonVar Ybar N) atTop
      (nhds (15 * Ybar ^ 2)) := by
  refine tendsto_const_nhds.congr fun N => ?_
  rw [cycleSingletonVar_eq]
  have : ((N + 5 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

/-- If [`f N = A/n_N` exactly](hyp:hf) for `n_N = N + n₀` with [`n₀ ≥ 1`](hyp:hn0) and
[`A ≠ B`](hyp:hAB), then [`f − B/n` is not `O(1/n²)`](goal). -/
lemma not_isBigO_inv_sq_of_eq (f : ℕ → ℝ) (A B : ℝ) (n₀ : ℕ) (hn0 : 1 ≤ n₀) (hAB : A ≠ B)
    (hf : ∀ N, f N = A / ((N + n₀ : ℕ) : ℝ)) :
    ¬ (fun N : ℕ => f N - B / ((N + n₀ : ℕ) : ℝ)) =O[atTop]
        (fun N : ℕ => 1 / ((N + n₀ : ℕ) : ℝ) ^ 2) := by
  intro h
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp h
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hC
  have hD : 0 < |A - B| := abs_pos.mpr (sub_ne_zero.mpr hAB)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (C / |A - B|)
  set N := max N₀ N₁
  have hb := hN₀ N (le_max_left _ _)
  have hnpos : (0 : ℝ) < ((N + n₀ : ℕ) : ℝ) := by norm_cast; omega
  set x := ((N + n₀ : ℕ) : ℝ)
  have hn0' : (1 : ℝ) ≤ n₀ := by exact_mod_cast hn0
  have hNx : (N : ℝ) < x := by simp only [x]; push_cast; linarith
  have hxN : (N₁ : ℝ) < x :=
    lt_of_le_of_lt (by exact_mod_cast le_max_right N₀ N₁) hNx
  rw [hf, ← sub_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos hnpos,
    abs_of_pos (by positivity : (0 : ℝ) < 1 / x ^ 2)] at hb
  have hb' : |A - B| * x ≤ C := by
    have := (div_le_iff₀ hnpos).mp hb
    have e : C * (1 / x ^ 2) * x = C / x := by field_simp
    rw [e] at this
    have := (le_div_iff₀ hnpos).mp this
    nlinarith
  have : C < |A - B| * x := by
    have := (div_lt_iff₀ hD).mp (hN₁.trans hxN)
    linarith
  linarith

/-- **The published asymptotic is false.** For [`Ȳ ≠ 0`](hyp:hY), [`Var τ̂ − (15/2)Ȳ²/n` is not
`O(1/n²)`](goal) on the cycles `n = N + 5`: the paper's "`(15/2)Ȳ²(1/n) + O(1/n²)`" fails. -/
theorem not_isBigO_cycleSingletonVar_published (Ybar : ℝ) (hY : Ybar ≠ 0) :
    ¬ (fun N : ℕ => cycleSingletonVar Ybar N - 15 / 2 * Ybar ^ 2 / ((N + 5 : ℕ) : ℝ)) =O[atTop]
        (fun N : ℕ => 1 / ((N + 5 : ℕ) : ℝ) ^ 2) := by
  refine not_isBigO_inv_sq_of_eq _ (15 * Ybar ^ 2) (15 / 2 * Ybar ^ 2) 5 (by norm_num) ?_
    (cycleSingletonVar_eq Ybar)
  have : 0 < Ybar ^ 2 := by positivity
  intro h; linarith

/-- **§4.1, blocks of `c ≥ 2`.** "This reduces to `Var(τ̂(Z)) = (c/2 + 2 + 4/c)Ȳ²(1/n) + O(1/n²)`."
On [the `n`-cycle](hyp:hn) with [contiguous blocks of `c ≥ 2`](hyp:hc), [`n/c = m ≥ 3`](hyp:hm),
`p = 1/2`, and [properly specified](hyp:hspec) outcomes [`Yᵢ(σ¹) = Ȳ`,
`Yᵢ(σ⁰) = 0`](hyp:hμ1,hμ0), [`Var τ̂ = (c + 4 + 8/c)Ȳ²/n` exactly](goal): twice the published
value. -/
theorem ugander_cycle_blocks (n m c : ℕ) [NeZero n] [NeZero m] (hn : n = m * c) (hc : 2 ≤ c)
    (hm : 3 ≤ m) (μ : ZMod n → (ZMod n → Bool) → ℝ)
    (hspec : ExposureSpec (fullExp (cyclePow n 1) true) (fullExp (cyclePow n 1) false) μ)
    (Ybar : ℝ) (hμ1 : ∀ i, μ i (fun _ => true) = Ybar) (hμ0 : ∀ i, μ i (fun _ => false) = 0) :
    (design (C := ZMod m) (1 / 2) (by norm_num) (by norm_num)).Var
        (htExp (design (C := ZMod m) (1 / 2) (by norm_num) (by norm_num)) (lift (blockClus n c m))
          (fullExp (cyclePow n 1) true) (fullExp (cyclePow n 1) false) μ)
      = (c + 4 + 8 / c) * Ybar ^ 2 / n := by
  rw [var_cyclePow_blocks n m c 1 hn le_rfl (by omega) hm (1 / 2) (by norm_num) (by norm_num) μ
    hspec Ybar hμ1 hμ0]
  have hc0 : (c : ℝ) ≠ 0 := by norm_cast; omega
  field_simp
  ring

/-- **The published block constant is half the true one.** Under the hypotheses of
`ugander_cycle_blocks`, [`n · Var τ̂ = 2(c/2 + 2 + 4/c)Ȳ²`](goal), so for [`Ȳ ≠ 0`](hyp:hY) it
differs from the published `(c/2 + 2 + 4/c)Ȳ²`. -/
theorem ugander_cycle_blocks_published_false (n m c : ℕ) [NeZero n] [NeZero m] (hn : n = m * c)
    (hc : 2 ≤ c) (hm : 3 ≤ m) (μ : ZMod n → (ZMod n → Bool) → ℝ)
    (hspec : ExposureSpec (fullExp (cyclePow n 1) true) (fullExp (cyclePow n 1) false) μ)
    (Ybar : ℝ) (hY : Ybar ≠ 0) (hμ1 : ∀ i, μ i (fun _ => true) = Ybar)
    (hμ0 : ∀ i, μ i (fun _ => false) = 0) :
    (n : ℝ) * (design (C := ZMod m) (1 / 2) (by norm_num) (by norm_num)).Var
        (htExp (design (C := ZMod m) (1 / 2) (by norm_num) (by norm_num)) (lift (blockClus n c m))
          (fullExp (cyclePow n 1) true) (fullExp (cyclePow n 1) false) μ)
      = 2 * ((c / 2 + 2 + 4 / c) * Ybar ^ 2)
    ∧ (n : ℝ) * (design (C := ZMod m) (1 / 2) (by norm_num) (by norm_num)).Var
        (htExp (design (C := ZMod m) (1 / 2) (by norm_num) (by norm_num)) (lift (blockClus n c m))
          (fullExp (cyclePow n 1) true) (fullExp (cyclePow n 1) false) μ)
      ≠ (c / 2 + 2 + 4 / c) * Ybar ^ 2 := by
  rw [ugander_cycle_blocks n m c hn hc hm μ hspec Ybar hμ1 hμ0]
  have hn0 : (n : ℝ) ≠ 0 := by norm_cast; exact NeZero.ne n
  have hc0 : (0 : ℝ) < c := by norm_cast; omega
  have hY2 : 0 < Ybar ^ 2 := by positivity
  have hpos : 0 < (c / 2 + 2 + 4 / c) * Ybar ^ 2 := by positivity
  rw [mul_div_cancel₀ _ hn0]
  refine ⟨by ring, fun h => ?_⟩
  have : (c + 4 + 8 / c) * Ybar ^ 2 = 2 * ((c / 2 + 2 + 4 / c) * Ybar ^ 2) := by ring
  linarith

/-- The [variance of `τ̂` on the cycle of `n = (N + 3)c` vertices](goal) with [blocks of
`c`](hyp:c), `p = 1/2` and [uniform response `Ȳ`](hyp:Ybar). -/
noncomputable def cycleBlockVar (c : ℕ) [NeZero c] (Ybar : ℝ) (N : ℕ) : ℝ :=
  (design (C := ZMod (N + 3)) (1 / 2) (by norm_num) (by norm_num)).Var
    (htExp (design (C := ZMod (N + 3)) (1 / 2) (by norm_num) (by norm_num))
      (lift (blockClus ((N + 3) * c) c (N + 3)))
      (fullExp (cyclePow ((N + 3) * c) 1) true) (fullExp (cyclePow ((N + 3) * c) 1) false)
      (uniformOutcome Ybar))

lemma cycleBlockVar_eq (c : ℕ) [NeZero c] (hc : 2 ≤ c) (Ybar : ℝ) (N : ℕ) :
    cycleBlockVar c Ybar N = (c + 4 + 8 / c) * Ybar ^ 2 / (((N + 3) * c : ℕ) : ℝ) :=
  ugander_cycle_blocks ((N + 3) * c) (N + 3) c rfl hc (by omega) _ (uniformOutcome_spec _ Ybar)
    Ybar (fun _ => by simp [uniformOutcome]) (fun _ => by simp [uniformOutcome])

/-- **The correct limit for blocks.** For [blocks of `c ≥ 2`](hyp:hc) and [any `Ȳ`](hyp:Ybar),
[`n · Var τ̂ → (c + 4 + 8/c)Ȳ²`](goal) along `n = (N + 3)c`. -/
theorem tendsto_cycleBlockVar (c : ℕ) [NeZero c] (hc : 2 ≤ c) (Ybar : ℝ) :
    Tendsto (fun N : ℕ => (((N + 3) * c : ℕ) : ℝ) * cycleBlockVar c Ybar N) atTop
      (nhds ((c + 4 + 8 / c) * Ybar ^ 2)) := by
  refine tendsto_const_nhds.congr fun N => ?_
  rw [cycleBlockVar_eq c hc]
  have : (((N + 3) * c : ℕ) : ℝ) ≠ 0 := by
    have : 0 < (N + 3) * c := Nat.mul_pos (by omega) (by omega)
    positivity
  field_simp

/-- **The published block asymptotic is false.** For [blocks of `c ≥ 2`](hyp:hc) and
[`Ȳ ≠ 0`](hyp:hY), [`Var τ̂ − (c/2 + 2 + 4/c)Ȳ²/n` is not `O(1/n²)`](goal) along `n = (N + 3)c`.
-/
theorem not_isBigO_cycleBlockVar_published (c : ℕ) [NeZero c] (hc : 2 ≤ c) (Ybar : ℝ)
    (hY : Ybar ≠ 0) :
    ¬ (fun N : ℕ => cycleBlockVar c Ybar N
          - (c / 2 + 2 + 4 / c) * Ybar ^ 2 / (((N + 3) * c : ℕ) : ℝ)) =O[atTop]
        (fun N : ℕ => 1 / (((N + 3) * c : ℕ) : ℝ) ^ 2) := by
  have hc0 : (0 : ℝ) < c := by norm_cast; omega
  have hY2 : 0 < Ybar ^ 2 := by positivity
  intro h
  -- reparameterize by `n = (N + 3)c`, which is at least `N + 3`
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp h
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hC
  set D := (c / 2 + 2 + 4 / c) * Ybar ^ 2
  have hD : 0 < D := by positivity
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (C / D)
  set N := max N₀ N₁
  have hb := hN₀ N (le_max_left _ _)
  set x := (((N + 3) * c : ℕ) : ℝ)
  have hx : (N : ℝ) < x := by
    simp only [x]; push_cast
    have : (1 : ℝ) ≤ c := by exact_mod_cast (by omega : 1 ≤ c)
    nlinarith
  have hxpos : 0 < x := lt_of_le_of_lt (Nat.cast_nonneg _) hx
  have hxN : (N₁ : ℝ) < x := lt_of_le_of_lt (by exact_mod_cast le_max_right N₀ N₁) hx
  rw [cycleBlockVar_eq c hc, ← sub_div,
    show (c + 4 + 8 / c) * Ybar ^ 2 - D = D by simp only [D]; ring,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos hD, abs_of_pos hxpos,
    abs_of_pos (by positivity : (0 : ℝ) < 1 / x ^ 2)] at hb
  have hb' : D * x ≤ C := by
    have := (div_le_iff₀ hxpos).mp hb
    have e : C * (1 / x ^ 2) * x = C / x := by field_simp
    rw [e] at this
    have := (le_div_iff₀ hxpos).mp this
    nlinarith
  have : C < D * x := by
    have := (div_lt_iff₀ hD).mp (hN₁.trans hxN)
    linarith
  linarith

/-- **Where the factor of 2 goes missing.** For [`c ≥ 3`](hyp:hc), the paper's bracketed sum
divided by `n`, `(1 + 4/c) + (2/c)(c + 2) + (2/c)∑_{k=2}^{c−2}(c − k + 2) + 6/c + 4/c + 2/c`,
[equals `c + 4 + 8/c`](goal), the true constant; the paper then reports half of it. -/
theorem ugander_cycle_bracket (c : ℕ) (hc : 3 ≤ c) :
    (1 + 4 / (c : ℝ)) + 2 / c * (c + 2)
        + 2 / c * ∑ k ∈ Finset.Icc 2 (c - 2), ((c : ℝ) - k + 2) + 6 / c + 4 / c + 2 / c
      = c + 4 + 8 / c := by
  have hsum : ∀ j : ℕ, ∑ k ∈ Finset.Icc 2 (j + 1), (((j + 3 : ℕ) : ℝ) - k + 2)
      = ((j + 3 : ℕ) : ℝ) * ((j + 3 : ℕ) + 1) / 2 - 6 := by
    intro j
    induction j with
    | zero => norm_num
    | succ j ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hs : ∑ k ∈ Finset.Icc 2 (j + 1), (((j + 1 + 3 : ℕ) : ℝ) - k + 2)
          = ∑ k ∈ Finset.Icc 2 (j + 1), ((((j + 3 : ℕ) : ℝ) - k + 2) + 1) :=
        Finset.sum_congr rfl fun k _ => by push_cast; ring
      rw [hs, Finset.sum_add_distrib, ih]
      simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
      push_cast
      ring
  obtain ⟨j, rfl⟩ : ∃ j, c = j + 3 := ⟨c - 3, by omega⟩
  rw [show j + 3 - 2 = j + 1 by omega, hsum j]
  have : ((j + 3 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp
  push_cast
  ring

/-- The [true per-vertex constant `n · Var τ̂ / Ȳ²`](goal) on the cycle at `p = 1/2` for
[cluster size `c`](hyp:c): `15` for singletons, `c + 4 + 8/c` for blocks of `c ≥ 2`
(`ugander_cycle_singleton`, `ugander_cycle_blocks`). -/
noncomputable def cycleConst (c : ℕ) : ℝ := if c = 1 then 15 else c + 4 + 8 / c

/-- **`c = 3` is still optimal.** "Notice that the variance is minimized when randomizing
clusters of size `c = 3`." For [every cluster size `c ≥ 1` other than 3](hyp:hc,h3),
[the true constant at `c = 3` is strictly smaller](goal); the factor-of-2 error does not move the
minimizer. -/
theorem cycleConst_three_lt (c : ℕ) (hc : 1 ≤ c) (h3 : c ≠ 3) : cycleConst 3 < cycleConst c := by
  unfold cycleConst
  rw [if_neg (by norm_num)]
  by_cases h1 : c = 1
  · rw [if_pos h1]; norm_num
  rw [if_neg h1]
  have hc2 : (2 : ℝ) ≤ c := by exact_mod_cast (by omega : 2 ≤ c)
  have hcpos : (0 : ℝ) < c := by linarith
  rw [show (c : ℝ) + 4 + 8 / c = (c ^ 2 + 4 * c + 8) / c by field_simp, lt_div_iff₀ hcpos]
  rcases (by omega : c = 2 ∨ 4 ≤ c) with h | h
  · subst h; norm_num
  · have h4 : (4 : ℝ) ≤ c := by exact_mod_cast h
    nlinarith

/-- **`c = 3` minimizes the variance on the cycle.** "Notice that the variance is minimized when
randomizing clusters of size `c = 3`." On [an `n`-cycle](hyp:hn,hn3) that both [blocks of
`c ≥ 1`](hyp:hc) and blocks of 3 tile, with [at least three blocks in each
clustering](hyp:hm,hm3), `p = 1/2`, full neighborhood exposure, and [properly
specified](hyp:hspec) outcomes [`Yᵢ(σ¹) = Ȳ ≠ 0`, `Yᵢ(σ⁰) = 0`](hyp:hY,hμ1,hμ0), [the variance
with blocks of 3 is strictly smaller than with blocks of `c`](goal) for [every
`c ≠ 3`](hyp:h3), singletons (`c = 1`) included. -/
theorem UganderKarrerBackstromKleinberg.var_cycle_three_lt (n m m3 c : ℕ) [NeZero n] [NeZero m]
    [NeZero m3] (hn : n = m * c) (hn3 : n = m3 * 3) (hc : 1 ≤ c) (h3 : c ≠ 3) (hm : 3 ≤ m)
    (hm3 : 3 ≤ m3) (μ : ZMod n → (ZMod n → Bool) → ℝ)
    (hspec : ExposureSpec (fullExp (cyclePow n 1) true) (fullExp (cyclePow n 1) false) μ)
    (Ybar : ℝ) (hY : Ybar ≠ 0) (hμ1 : ∀ i, μ i (fun _ => true) = Ybar)
    (hμ0 : ∀ i, μ i (fun _ => false) = 0) :
    (design (C := ZMod m3) (1 / 2) (by norm_num) (by norm_num)).Var
        (htExp (design (C := ZMod m3) (1 / 2) (by norm_num) (by norm_num))
          (lift (blockClus n 3 m3)) (fullExp (cyclePow n 1) true) (fullExp (cyclePow n 1) false) μ)
      < (design (C := ZMod m) (1 / 2) (by norm_num) (by norm_num)).Var
        (htExp (design (C := ZMod m) (1 / 2) (by norm_num) (by norm_num))
          (lift (blockClus n c m)) (fullExp (cyclePow n 1) true) (fullExp (cyclePow n 1) false)
          μ) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hY2 : 0 < Ybar ^ 2 := by positivity
  have hthree : (design (C := ZMod m3) (1 / 2) (by norm_num) (by norm_num)).Var
        (htExp (design (C := ZMod m3) (1 / 2) (by norm_num) (by norm_num))
          (lift (blockClus n 3 m3)) (fullExp (cyclePow n 1) true) (fullExp (cyclePow n 1) false) μ)
      = cycleConst 3 * Ybar ^ 2 / n := by
    rw [ugander_cycle_blocks n m3 3 hn3 (by norm_num) hm3 μ hspec Ybar hμ1 hμ0]
    simp [cycleConst]
  have hother : (design (C := ZMod m) (1 / 2) (by norm_num) (by norm_num)).Var
        (htExp (design (C := ZMod m) (1 / 2) (by norm_num) (by norm_num))
          (lift (blockClus n c m)) (fullExp (cyclePow n 1) true) (fullExp (cyclePow n 1) false) μ)
      = cycleConst c * Ybar ^ 2 / n := by
    by_cases h1 : c = 1
    · subst h1
      obtain rfl : n = m := by omega
      have hid : blockClus n 1 n = id := by
        funext i; simp [blockClus]
      rw [hid, ugander_cycle_singleton n (by omega) μ hspec Ybar hμ1 hμ0]
      simp [cycleConst]
    · rw [ugander_cycle_blocks n m c hn (by omega) hm μ hspec Ybar hμ1 hμ0]
      simp [cycleConst, h1]
  rw [hthree, hother]
  exact div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_right (cycleConst_three_lt c hc h3) hY2) hnpos

/-- **Cycle powers with blocks of `d + 1`, exact.** On [the `k`-th power of the `n`-cycle](hyp:hk)
(degree `d = 2k`) with [contiguous blocks of `d + 1 = 2k + 1` vertices](hyp:hn),
[`n/(d + 1) ≥ 3`](hyp:hm),
[`p ∈ (0, 1)`](hyp:hp0,hp1) and [properly specified](hyp:hspec) outcomes [`Yᵢ(σ¹) = Ȳ`,
`Yᵢ(σ⁰) = 0`](hyp:hμ1,hμ0), [`Var τ̂ = Ȳ²[(p⁻¹ − 1)(2d + 1)² + (p⁻¹ − 1)²d²]/((d + 1)n)`](goal). -/
theorem ugander_cycle_power_exact (n m k : ℕ) [NeZero n] [NeZero m] (hn : n = m * (2 * k + 1))
    (hk : 1 ≤ k) (hm : 3 ≤ m) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (μ : ZMod n → (ZMod n → Bool) → ℝ)
    (hspec : ExposureSpec (fullExp (cyclePow n k) true) (fullExp (cyclePow n k) false) μ)
    (Ybar : ℝ) (hμ1 : ∀ i, μ i (fun _ => true) = Ybar) (hμ0 : ∀ i, μ i (fun _ => false) = 0) :
    (design (C := ZMod m) p hp0.le hp1.le).Var
        (htExp (design (C := ZMod m) p hp0.le hp1.le) (lift (blockClus n (2 * k + 1) m))
          (fullExp (cyclePow n k) true) (fullExp (cyclePow n k) false) μ)
      = Ybar ^ 2 * ((1 / p - 1) * (2 * (2 * k) + 1) ^ 2 + (1 / p - 1) ^ 2 * (2 * k) ^ 2)
          / ((2 * k + 1) * n) := by
  rw [var_cyclePow_blocks n m (2 * k + 1) k hn hk (by omega) hm p hp0 hp1 μ hspec Ybar hμ1 hμ0]
  push_cast; ring_nf

/-- **§4.1, the cycle-power bound.** "`Var[τ̂(Z)] ≤ Y_M²(p⁻² − 1)(3d + 2)(1/n)`" for blocks of
`d + 1`. On [the `k`-th power of the `n`-cycle](hyp:hk) (`d = 2k`) with [contiguous blocks of
`2k + 1`](hyp:hn), [`p ∈ (0, 1)`](hyp:hp0,hp1), and [properly specified](hyp:hspec) outcomes with
[`|Yᵢ(σ¹)| ≤ Y_M`](hyp:hy1) and [`Yᵢ(σ⁰) = 0`](hyp:hμ0),
[`Var τ̂ ≤ Y_M²(p⁻² − 1)(3d + 2)/n`](goal). The paper prints only `Yᵢ(σ¹) ≤ Y_M`, which does not
bound the variance. With at least three blocks the pair sum is computed exactly; with one or two,
every `|Sᵢ ∩ Sⱼ| ≤ 2` and `n ≤ 3d + 2`. -/
theorem ugander_cycle_power_bound (n m k : ℕ) [NeZero n] [NeZero m] (hn : n = m * (2 * k + 1))
    (hk : 1 ≤ k) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (μ : ZMod n → (ZMod n → Bool) → ℝ)
    (hspec : ExposureSpec (fullExp (cyclePow n k) true) (fullExp (cyclePow n k) false) μ)
    (YM : ℝ) (hy1 : ∀ i, |μ i (fun _ => true)| ≤ YM)
    (hμ0 : ∀ i, μ i (fun _ => false) = 0) :
    (design (C := ZMod m) p hp0.le hp1.le).Var
        (htExp (design (C := ZMod m) p hp0.le hp1.le) (lift (blockClus n (2 * k + 1) m))
          (fullExp (cyclePow n k) true) (fullExp (cyclePow n k) false) μ)
      ≤ YM ^ 2 * ((1 / p) ^ 2 - 1) * (3 * (2 * k) + 2) / n := by
  set x := 1 / p - 1 with hx
  have hx0 : 0 ≤ x := by
    rw [hx, sub_nonneg, le_div_iff₀ hp0, one_mul]; exact hp1.le
  have hq : 1 / p = 1 + x := by rw [hx]; ring
  rw [var_htExp_fullExp_ctrl_zero p hp0 hp1 _ _ μ hspec hμ0]
  set S := fun i j : ZMod n =>
    (clusSet (cyclePow n k) (blockClus n (2 * k + 1) m) i
      ∩ clusSet (cyclePow n k) (blockClus n (2 * k + 1) m) j).card
  have hterm : ∀ i j : ZMod n, μ i (fun _ => true) * μ j (fun _ => true) * ((1 / p) ^ S i j - 1)
      ≤ YM ^ 2 * ((1 + x) ^ S i j - 1) := by
    intro i j
    rw [hq]
    have hnn : 0 ≤ (1 + x) ^ S i j - 1 := by
      rw [sub_nonneg]; exact one_le_pow₀ (by linarith)
    have hyy : μ i (fun _ => true) * μ j (fun _ => true) ≤ YM ^ 2 := by
      calc μ i (fun _ => true) * μ j (fun _ => true)
          ≤ |μ i (fun _ => true)| * |μ j (fun _ => true)| := by
            rw [← abs_mul]; exact le_abs_self _
        _ ≤ YM * YM := mul_le_mul (hy1 i) (hy1 j) (abs_nonneg _) ((abs_nonneg _).trans (hy1 i))
        _ = YM ^ 2 := (sq YM).symm
    exact mul_le_mul_of_nonneg_right hyy hnn
  rw [ZMod.card]
  have hnpos : (0 : ℝ) < n := by
    have : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    exact_mod_cast this
  rcases lt_or_ge m 3 with hm2 | hm
  · -- one or two blocks: every `|Sᵢ ∩ Sⱼ| ≤ 2` and `n ≤ 2(d + 1)`
    have hS : ∀ i j, S i j ≤ 2 := fun i j =>
      (Finset.card_le_univ _).trans (by rw [ZMod.card]; omega)
    have hB : 0 ≤ YM ^ 2 * ((1 + x) ^ 2 - 1) :=
      mul_nonneg (sq_nonneg _) (by nlinarith)
    have hle : ∑ i, ∑ j, μ i (fun _ => true) * μ j (fun _ => true) * ((1 / p) ^ S i j - 1)
        ≤ ∑ _i : ZMod n, ∑ _j : ZMod n, YM ^ 2 * ((1 + x) ^ 2 - 1) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hterm i j).trans
        (mul_le_mul_of_nonneg_left
          (sub_le_sub_right (pow_le_pow_right₀ (by linarith) (hS i j)) 1) (sq_nonneg _))
    have hnk : (n : ℝ) ≤ 3 * (2 * k) + 2 := by
      have h : n ≤ 3 * (2 * k) + 2 := by
        rw [hn]
        calc m * (2 * k + 1) ≤ 2 * (2 * k + 1) := Nat.mul_le_mul_right _ (by omega)
          _ ≤ 3 * (2 * k) + 2 := by omega
      exact_mod_cast h
    calc (1 / (n : ℝ)) ^ 2 * ∑ i, ∑ j, μ i (fun _ => true) * μ j (fun _ => true)
            * ((1 / p) ^ S i j - 1)
        ≤ (1 / (n : ℝ)) ^ 2 * ∑ _i : ZMod n, ∑ _j : ZMod n, YM ^ 2 * ((1 + x) ^ 2 - 1) :=
          mul_le_mul_of_nonneg_left hle (sq_nonneg _)
      _ = YM ^ 2 * ((1 + x) ^ 2 - 1) * n / n := by
          simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
          field_simp
      _ ≤ YM ^ 2 * ((1 / p) ^ 2 - 1) * (3 * (2 * k) + 2) / n := by
          rw [hq]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnk hB) hnpos.le
  have hsum := sum_cyclePow_blocks n m (2 * k + 1) k hn hk (by omega) hm
    (blockClus n (2 * k + 1) m) (fun b r hr => blockClus_blockPt n m _ hn b r hr) x
  have hle : ∑ i, ∑ j, μ i (fun _ => true) * μ j (fun _ => true) * ((1 / p) ^ S i j - 1)
      ≤ YM ^ 2 * (m * (x * ((2 * k + 1 : ℕ) + 2 * k) ^ 2 + x ^ 2 * (2 * k) ^ 2)) := by
    rw [← hsum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => hterm i j
  have hmn : (m : ℝ) = n / (2 * k + 1) := by
    rw [hn]; push_cast; field_simp
  calc (1 / (n : ℝ)) ^ 2 * ∑ i, ∑ j, μ i (fun _ => true) * μ j (fun _ => true)
          * ((1 / p) ^ S i j - 1)
      ≤ (1 / (n : ℝ)) ^ 2 * (YM ^ 2 * (m * (x * ((2 * k + 1 : ℕ) + 2 * k) ^ 2
          + x ^ 2 * (2 * k) ^ 2))) := mul_le_mul_of_nonneg_left hle (sq_nonneg _)
    _ = YM ^ 2 * ((x * (4 * k + 1) ^ 2 + x ^ 2 * (2 * k) ^ 2) / (2 * k + 1)) / n := by
        rw [hmn]; push_cast; field_simp; ring
    _ ≤ YM ^ 2 * ((1 / p) ^ 2 - 1) * (3 * (2 * k) + 2) / n := by
        rw [hq]
        apply div_le_div_of_nonneg_right _ hnpos.le
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg YM)
        have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
        rw [div_le_iff₀ (by positivity)]
        nlinarith [mul_nonneg hx0 hx0, mul_nonneg hx0 (by linarith : (0 : ℝ) ≤ k)]

/-- **The cycle-power hypotheses are satisfiable.** For [every reach `k ≥ 1`](hyp:hk) and
[every `N`](hyp:N), the `k`-th power of the cycle on `n = (N + 3)(2k + 1)` vertices with blocks of
`2k + 1`, `p = 1/2` and the uniform response `Ȳ = 1` meets every hypothesis of
`ugander_cycle_power_bound` with `Y_M = 1`, so [`Var τ̂ ≤ 3(6k + 2)/n`](goal). -/
theorem ugander_cycle_power_bound_witness (k N : ℕ) (hk : 1 ≤ k) :
    (design (C := ZMod (N + 3)) (1 / 2) (by norm_num) (by norm_num)).Var
        (htExp (design (C := ZMod (N + 3)) (1 / 2) (by norm_num) (by norm_num))
          (lift (blockClus ((N + 3) * (2 * k + 1)) (2 * k + 1) (N + 3)))
          (fullExp (cyclePow ((N + 3) * (2 * k + 1)) k) true)
          (fullExp (cyclePow ((N + 3) * (2 * k + 1)) k) false) (uniformOutcome 1))
      ≤ (1 : ℝ) ^ 2 * ((1 / (1 / 2)) ^ 2 - 1) * (3 * (2 * k) + 2)
          / (((N + 3) * (2 * k + 1) : ℕ) : ℝ) :=
  ugander_cycle_power_bound _ (N + 3) k rfl hk (1 / 2) (by norm_num) (by norm_num) _
    (uniformOutcome_spec _ 1) 1
    (fun _ => by simp [uniformOutcome])
    (fun _ => by simp [uniformOutcome])

end ExperimentLib
