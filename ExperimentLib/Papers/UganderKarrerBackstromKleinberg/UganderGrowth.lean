/-
M15e: Ugander, Karrer, Backstrom & Kleinberg (2013), §4: 3-net clustering of restricted-growth
graphs and the linear-in-degree variance bound (arXiv:1305.6979, KDD 2013).

* `ThreeNet`: a 3-net clustering (§4.2) — centers pairwise more than two hops apart whose
  2-balls cover the graph, every vertex assigned to a closest center. `ThreeNet.exists_`
  shows one exists for every finite graph (a maximal 2-separated set, which is what the paper's
  greedy marking produces).
* `ThreeNet.mem_ball_two_assign` ("`C_j ⊆ B₂(v_j)`"), `ThreeNet.disjoint_cnbhd`
  ("`B₁(v_i)`, `B₁(v_j)` disjoint"), `ThreeNet.sum_deg_le_card_ball_four`.
* `card_clusSet_le_pow_three` (Proposition 4.2): on a `d`-regular restricted-growth graph, every
  closed neighborhood meets at most `κ³` clusters. `card_clusSet_mul_le` is the version without
  regularity (`|Sᵢ|(δ + 1) ≤ κ³(dᵢ + 1)`, `δ` the minimum degree).
* `depSet_subset_ball_six`, `card_depSet_le` (proof of Proposition 4.4): dependent units lie in
  `B₆(i)`, so there are at most `κ⁵(d + 1)` of them.
* `var_htExp_threeNet_le` (Proposition 4.4, the paper's explicit constant) and the sharper
  `var_htExp_threeNet_le_floor`.

`ThreeNet` and the cluster-counting results above (through `ThreeNet.exists_`) are in
`Core/Exposure/ThreeNet.lean`, with unchanged names; this file keeps Proposition 4.4.

See `docs/notes/ugander-proof-check.md`.
-/
module

public import ExperimentLib.Core.Exposure.ThreeNet
@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib

variable {U : Type*} [DecidableEq U]

/-! ### Proposition 4.4 -/

omit [DecidableEq U] in
/-- `1/q^⌊x⌋₊ ≤ q^{-x} ≤ q^{-2x-1}` for `q ∈ (0, 1]` and `x ≥ 0`. -/
lemma inv_pow_floor_le_rpow (q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1) (x : ℝ) (hx : 0 ≤ x) :
    1 / q ^ ⌊x⌋₊ ≤ q ^ (-x) ∧ q ^ (-x) ≤ q ^ (-2 * x - 1) := by
  refine ⟨?_, Real.rpow_le_rpow_of_exponent_ge hq0 hq1 (by linarith)⟩
  rw [Real.rpow_neg hq0.le, one_div]
  refine inv_anti₀ (Real.rpow_pos_of_pos hq0 x) ?_
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge hq0 hq1 (Nat.floor_le hx)

omit [DecidableEq U] in
lemma var_htExp_of_isEmpty [Fintype U] [IsEmpty U] {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω)
    (a : Ω → U → Bool) (σ1 σ0 : U → (U → Bool) → Prop) [∀ i, DecidablePred (σ1 i)]
    [∀ i, DecidablePred (σ0 i)] (μ : U → (U → Bool) → ℝ) :
    D.Var (htExp D a σ1 σ0 μ) = 0 := by
  have : htExp D a σ1 σ0 μ = fun _ => 0 := by
    funext ω; simp [htExp]
  rw [this, FiniteDesign.Var_eq]
  simp [D.E_const]

/-- **Proposition 4.4, sharp form.** For [a 3-net clustering](hyp:N) of [a `d`-regular](hyp:hreg)
[restricted-growth graph](hyp:hG), [threshold exposures (full, absolute-`k` or fractional-`q`)
with thresholds at most the degree](hyp:ht1,ht0), [properly specified](hyp:hspec) [outcomes in
`[0, Y_M]`](hyp:hy1,hy0) and [`p ∈ (0,1)`](hyp:hp0,hp1), [the HT variance is at most
`(Y_M²/n)(κ⁵(d+1) + 1)[(p^{-m} − 1) + ((1−p)^{-m} − 1) + 2]` with `m = ⌊κ³⌋`](goal): linear in
`d` for fixed `κ`. -/
theorem var_htExp_threeNet_le_floor [Fintype U] {G : Graph U} (N : ThreeNet G) {κ : ℝ}
    (hG : G.RestrictedGrowth κ) (d : ℕ) (hreg : ∀ v, G.deg v = d)
    (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (t1 t0 : U → ℝ) (ht1 : ∀ i, t1 i ≤ G.deg i)
    (ht0 : ∀ i, t0 i ≤ G.deg i) (μ : U → (U → Bool) → ℝ)
    (hspec : ExposureSpec (threshExp G t1 true) (threshExp G t0 false) μ) (YM : ℝ)
    (hy1 : ∀ i, 0 ≤ μ i (fun _ => true) ∧ μ i (fun _ => true) ≤ YM)
    (hy0 : ∀ i, 0 ≤ μ i (fun _ => false) ∧ μ i (fun _ => false) ≤ YM) :
    (design (C := U) p hp0.le hp1.le).Var
        (htExp (design (C := U) p hp0.le hp1.le) (lift N.assign) (threshExp G t1 true)
          (threshExp G t0 false) μ)
      ≤ YM ^ 2 / (Fintype.card U : ℝ) * ((κ ^ 5 * (d + 1) + 1) *
          ((1 / p ^ ⌊κ ^ 3⌋₊ - 1) + (1 / (1 - p) ^ ⌊κ ^ 3⌋₊ - 1) + 2)) := by
  rcases isEmpty_or_nonempty U with hU | ⟨⟨v⟩⟩
  · rw [var_htExp_of_isEmpty]; simp
  have hκ := G.nonneg_of_restrictedGrowth hG v
  have h := var_htExp_cluster_le p hp0 hp1 G N.assign t1 t0 ht1 ht0 μ hspec YM hy1 hy0
    ⌊κ ^ 3⌋₊ (fun i => Nat.le_floor (card_clusSet_le_pow_three N hG d hreg i)) (κ ^ 5 * (d + 1))
    (fun i => le_trans (by exact_mod_cast Finset.card_erase_le :
      (((depSet G N.assign i).erase i).card : ℝ) ≤ (depSet G N.assign i).card)
      (card_depSet_le N hG d hreg i))
  refine h.trans (le_of_eq ?_)
  ring

/-- **Proposition 4.4** (the paper's constant). "The variance of the HT estimator under full,
`q`-fractional, or `k`-absolute neighborhood exposure for a 3-net cluster randomization of a
restricted-growth graph is upper bounded by a function linear in the degree `d` of the graph."
For [a 3-net clustering](hyp:N) of [a `d`-regular](hyp:hreg) [restricted-growth graph](hyp:hG),
[threshold exposures with thresholds at most the degree](hyp:ht1,ht0), [properly
specified](hyp:hspec) [outcomes in `[0, Y_M]`](hyp:hy1,hy0) and [`p ∈ (0,1)`](hyp:hp0,hp1),
[`Var τ̂` is at most the sum of the proof's three bounds](goal)
`Y_M²[(p^{-κ³} − 1) + κ⁵(d+1)(p^{-2κ³-1} − 1)]/n` (for `Ŷ¹`), the same with `1 − p` (for
`Ŷ⁰`), and `2Y_M²[κ⁵(d+1) + 1]/n` (for `−2 Cov(Ŷ¹, Ŷ⁰)`). -/
theorem var_htExp_threeNet_le [Fintype U] {G : Graph U} (N : ThreeNet G) {κ : ℝ}
    (hG : G.RestrictedGrowth κ) (d : ℕ) (hreg : ∀ v, G.deg v = d)
    (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (t1 t0 : U → ℝ) (ht1 : ∀ i, t1 i ≤ G.deg i)
    (ht0 : ∀ i, t0 i ≤ G.deg i) (μ : U → (U → Bool) → ℝ)
    (hspec : ExposureSpec (threshExp G t1 true) (threshExp G t0 false) μ) (YM : ℝ)
    (hy1 : ∀ i, 0 ≤ μ i (fun _ => true) ∧ μ i (fun _ => true) ≤ YM)
    (hy0 : ∀ i, 0 ≤ μ i (fun _ => false) ∧ μ i (fun _ => false) ≤ YM) :
    (design (C := U) p hp0.le hp1.le).Var
        (htExp (design (C := U) p hp0.le hp1.le) (lift N.assign) (threshExp G t1 true)
          (threshExp G t0 false) μ)
      ≤ YM ^ 2 / (Fintype.card U : ℝ) *
          ((p ^ (-(κ ^ 3)) - 1) + κ ^ 5 * (d + 1) * (p ^ (-2 * κ ^ 3 - 1) - 1))
        + YM ^ 2 / (Fintype.card U : ℝ) *
          (((1 - p) ^ (-(κ ^ 3)) - 1) + κ ^ 5 * (d + 1) * ((1 - p) ^ (-2 * κ ^ 3 - 1) - 1))
        + 2 * YM ^ 2 / (Fintype.card U : ℝ) * (κ ^ 5 * (d + 1) + 1) := by
  rcases isEmpty_or_nonempty U with hU | ⟨⟨v⟩⟩
  · rw [var_htExp_of_isEmpty]; simp
  have hκ := G.nonneg_of_restrictedGrowth hG v
  have hx : 0 ≤ κ ^ 3 := pow_nonneg hκ 3
  have hD : 0 ≤ κ ^ 5 * (d + 1) := mul_nonneg (pow_nonneg hκ 5) (by positivity)
  have hYn : 0 ≤ YM ^ 2 / (Fintype.card U : ℝ) := by positivity
  obtain ⟨a1, b1⟩ := inv_pow_floor_le_rpow p hp0 hp1.le _ hx
  obtain ⟨a0, b0⟩ := inv_pow_floor_le_rpow (1 - p) (by linarith) (by linarith) _ hx
  refine
      (var_htExp_threeNet_le_floor N hG d hreg p hp0 hp1 t1 t0 ht1 ht0 μ hspec YM hy1 hy0).trans ?_
  have key : (κ ^ 5 * (d + 1) + 1) *
        ((1 / p ^ ⌊κ ^ 3⌋₊ - 1) + (1 / (1 - p) ^ ⌊κ ^ 3⌋₊ - 1) + 2)
      ≤ ((p ^ (-(κ ^ 3)) - 1) + κ ^ 5 * (d + 1) * (p ^ (-2 * κ ^ 3 - 1) - 1))
        + (((1 - p) ^ (-(κ ^ 3)) - 1) + κ ^ 5 * (d + 1) * ((1 - p) ^ (-2 * κ ^ 3 - 1) - 1))
        + 2 * (κ ^ 5 * (d + 1) + 1) := by
    have e1 := mul_le_mul_of_nonneg_left (a1.trans b1) hD
    have e0 := mul_le_mul_of_nonneg_left (a0.trans b0) hD
    nlinarith
  calc YM ^ 2 / (Fintype.card U : ℝ) * ((κ ^ 5 * (d + 1) + 1) *
          ((1 / p ^ ⌊κ ^ 3⌋₊ - 1) + (1 / (1 - p) ^ ⌊κ ^ 3⌋₊ - 1) + 2))
      ≤ YM ^ 2 / (Fintype.card U : ℝ) *
          (((p ^ (-(κ ^ 3)) - 1) + κ ^ 5 * (d + 1) * (p ^ (-2 * κ ^ 3 - 1) - 1))
          + (((1 - p) ^ (-(κ ^ 3)) - 1) + κ ^ 5 * (d + 1) * ((1 - p) ^ (-2 * κ ^ 3 - 1) - 1))
          + 2 * (κ ^ 5 * (d + 1) + 1)) := mul_le_mul_of_nonneg_left key hYn
    _ = _ := by ring

/-- **Proposition 4.4 for full neighborhood exposure**: the same bound with `σ¹`, `σ⁰` the full
neighborhood conditions (threshold `dᵢ`), for [a 3-net clustering](hyp:N) of [a
`d`-regular](hyp:hreg) [restricted-growth graph](hyp:hG) ([the bound](goal)). -/
theorem var_htExp_threeNet_fullExp_le [Fintype U] {G : Graph U} (N : ThreeNet G) {κ : ℝ}
    (hG : G.RestrictedGrowth κ) (d : ℕ) (hreg : ∀ v, G.deg v = d)
    (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (μ : U → (U → Bool) → ℝ)
    (hspec : ExposureSpec (fullExp G true) (fullExp G false) μ) (YM : ℝ)
    (hy1 : ∀ i, 0 ≤ μ i (fun _ => true) ∧ μ i (fun _ => true) ≤ YM)
    (hy0 : ∀ i, 0 ≤ μ i (fun _ => false) ∧ μ i (fun _ => false) ≤ YM) :
    (design (C := U) p hp0.le hp1.le).Var
        (htExp (design (C := U) p hp0.le hp1.le) (lift N.assign) (fullExp G true)
          (fullExp G false) μ)
      ≤ YM ^ 2 / (Fintype.card U : ℝ) *
          ((p ^ (-(κ ^ 3)) - 1) + κ ^ 5 * (d + 1) * (p ^ (-2 * κ ^ 3 - 1) - 1))
        + YM ^ 2 / (Fintype.card U : ℝ) *
          (((1 - p) ^ (-(κ ^ 3)) - 1) + κ ^ 5 * (d + 1) * ((1 - p) ^ (-2 * κ ^ 3 - 1) - 1))
        + 2 * YM ^ 2 / (Fintype.card U : ℝ) * (κ ^ 5 * (d + 1) + 1) := by
  have h1 := fun i z => fullExp_iff_threshExp G true i z
  have h0 := fun i z => fullExp_iff_threshExp G false i z
  rw [htExp_congr _ _ _ _ _ _ h1 h0]
  exact var_htExp_threeNet_le N hG d hreg p hp0 hp1 _ _ (fun _ => le_rfl) (fun _ => le_rfl) μ
    (fun i z => ⟨fun h => (hspec i z).1 ((h1 i z).mpr h), fun h => (hspec i z).2 ((h0 i z).mpr h)⟩)
    YM hy1 hy0

/-- **Proposition 4.4 for arbitrary degrees** (the paper's closing remark: "for restricted-growth
graphs with arbitrary degree distributions … a variance bound that is still linear in the
degree"). For [a 3-net clustering](hyp:N) of [a restricted-growth graph](hyp:hG) with [maximum
degree `Δ`](hyp:hΔ), [threshold exposures with thresholds at most the degree](hyp:ht1,ht0),
[properly specified](hyp:hspec) [outcomes in `[0, Y_M]`](hyp:hy1,hy0) and
[`p ∈ (0,1)`](hyp:hp0,hp1), [`Var τ̂ ≤ (Y_M²/n)(κ⁵(Δ+1) + 1)[(p^{-m} − 1) + ((1−p)^{-m} − 1) + 2]`
with `m = ⌊κ⁶⌋`](goal). -/
theorem var_htExp_threeNet_le_of_maxDeg [Fintype U] {G : Graph U} (N : ThreeNet G) {κ : ℝ}
    (hG : G.RestrictedGrowth κ) (Δ : ℕ) (hΔ : ∀ v, G.deg v ≤ Δ)
    (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (t1 t0 : U → ℝ) (ht1 : ∀ i, t1 i ≤ G.deg i)
    (ht0 : ∀ i, t0 i ≤ G.deg i) (μ : U → (U → Bool) → ℝ)
    (hspec : ExposureSpec (threshExp G t1 true) (threshExp G t0 false) μ) (YM : ℝ)
    (hy1 : ∀ i, 0 ≤ μ i (fun _ => true) ∧ μ i (fun _ => true) ≤ YM)
    (hy0 : ∀ i, 0 ≤ μ i (fun _ => false) ∧ μ i (fun _ => false) ≤ YM) :
    (design (C := U) p hp0.le hp1.le).Var
        (htExp (design (C := U) p hp0.le hp1.le) (lift N.assign) (threshExp G t1 true)
          (threshExp G t0 false) μ)
      ≤ YM ^ 2 / (Fintype.card U : ℝ) * ((κ ^ 5 * (Δ + 1) + 1) *
          ((1 / p ^ ⌊κ ^ 6⌋₊ - 1) + (1 / (1 - p) ^ ⌊κ ^ 6⌋₊ - 1) + 2)) := by
  rcases isEmpty_or_nonempty U with hU | ⟨⟨v⟩⟩
  · rw [var_htExp_of_isEmpty]; simp
  have hκ := G.nonneg_of_restrictedGrowth hG v
  have hD : ∀ i, (((depSet G N.assign i).erase i).card : ℝ) ≤ κ ^ 5 * (Δ + 1) := by
    intro i
    have h1 : (((depSet G N.assign i).erase i).card : ℝ) ≤ (depSet G N.assign i).card := by
      exact_mod_cast Finset.card_erase_le
    have h2 : ((G.deg i : ℝ) + 1) ≤ Δ + 1 := by
      have := hΔ i
      exact_mod_cast Nat.add_le_add_right this 1
    exact h1.trans ((card_depSet_le_deg N hG i).trans
      (mul_le_mul_of_nonneg_left h2 (pow_nonneg hκ 5)))
  refine (var_htExp_cluster_le p hp0 hp1 G N.assign t1 t0 ht1 ht0 μ hspec YM hy1 hy0
    ⌊κ ^ 6⌋₊ (fun i => Nat.le_floor (card_clusSet_le_pow_six N hG i)) _ hD).trans
    (le_of_eq ?_)
  ring

end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib

@[deprecated (since := "2026-12-13")] alias ugander_prop_4_2 := card_clusSet_le_pow_three
@[deprecated (since := "2026-12-13")] alias ugander_prop_4_4_sharp := var_htExp_threeNet_le_floor
@[deprecated (since := "2026-12-13")] alias ugander_prop_4_4 := var_htExp_threeNet_le
@[deprecated (since := "2026-12-13")] alias ugander_prop_4_4_full := var_htExp_threeNet_fullExp_le
@[deprecated (since := "2026-12-13")] alias ugander_prop_4_2_general := card_clusSet_le_pow_six
@[deprecated (since := "2026-12-13")]
alias ugander_prop_4_4_general := var_htExp_threeNet_le_of_maxDeg

end ExperimentLib
