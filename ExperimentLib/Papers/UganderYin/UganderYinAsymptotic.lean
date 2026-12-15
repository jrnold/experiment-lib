/-
M41b: Ugander & Yin (2023), the asymptotic results (arXiv:2009.02297): Theorem 4.9 and
Theorem 5.1 (the curse of large clusters).

* `tendsto_var_htExp_rgcr`: under RGCR with 1-hop-max and independent cluster
  randomization, `Var τ̂ → 0` along any sequence of graphs with `(d_max + 1)² κ⁴ / n → 0`
  (Theorem 4.8's bound divided out). `tendsto_var_htExp_rgcr_of_const_kappa` (`κ` fixed,
  `d_max = o(n^{1/2})`) and `tendsto_var_htExp_rgcr_of_small_kappa` (`κ, d_max = o(n^{1/6})`) are
  the paper's two cases. `tendsto_var_htExp_rgcr_cliques_pow4` checks that the hypotheses hold for a
  family with growing degree (disjoint cliques). Theorem 4.8 is only proved for independent
  randomization (Lemma B.6 is false for the paper's complete randomization,
  `jointProb_cr_far_counterexample`), so Theorem 4.9 is too.
-/
module

public import ExperimentLib.Papers.UganderYin.UganderYinVariance
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Causalean.Experimentation.DesignBased.Designs.BernoulliMoments
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

open scoped BigOperators Topology
open Finset Filter Asymptotics
open Causalean.Experimentation.DesignBased
open ExperimentLib.Statistics.DesignBased (uniformDesign E_uniformDesign)

namespace ExperimentLib

/-! ### Theorem 4.9 -/

section Thm49

variable {U : ℕ → Type*} [∀ t, Fintype (U t)] [∀ t, DecidableEq (U t)]

/-- **Theorem 4.9, general form.** Take [a sequence of graphs](hyp:G) with [maximum degrees
`d_max(t)`](hyp:hdeg) and [restricted-growth constants `κ(t)`](hyp:hG), RGCR with unweighted
1-hop-max and independent cluster randomization at [a fixed `p ∈ (0, 1)`](hyp:hp0,hp1), and
[properly specified](hyp:hspec) responses in [`[0, Ȳ]` for a fixed `Ȳ`](hyp:hy1,hy0). If
[`(d_max + 1)² κ⁴ / n → 0`](hyp:hrate), then [the variance of the HT estimator of the GATE tends
to zero](goal). -/
theorem tendsto_var_htExp_rgcr (G : ∀ t, Graph (U t)) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (dmax : ℕ → ℕ) (hdeg : ∀ t v, (G t).deg v ≤ dmax t) (κ : ℕ → ℝ)
    (hG : ∀ t, (G t).RestrictedGrowth (κ t)) (μ : ∀ t, U t → (U t → Bool) → ℝ)
    (hspec : ∀ t, ExposureSpec (fullExp (G t) true) (fullExp (G t) false) (μ t)) (Ybar : ℝ)
    (hy1 : ∀ t i, 0 ≤ μ t i (fun _ => true) ∧ μ t i (fun _ => true) ≤ Ybar)
    (hy0 : ∀ t i, 0 ≤ μ t i (fun _ => false) ∧ μ t i (fun _ => false) ≤ Ybar)
    (hrate : Tendsto (fun t => ((dmax t : ℝ) + 1) ^ 2 * κ t ^ 4 / (Fintype.card (U t) : ℝ))
      atTop (𝓝 0)) :
    Tendsto (fun t => (rgcrDesign (unitW : U t → ℕ) p hp0.le hp1.le).Var
        (htExp (rgcrDesign (unitW : U t → ℕ) p hp0.le hp1.le) (rgcrAssign (G t) unitW)
          (fullExp (G t) true) (fullExp (G t) false) (μ t))) atTop (𝓝 0) := by
  set C := 2 * Ybar ^ 2 * (1 / p + 1 / (1 - p))
  have hup : ∀ t, (rgcrDesign (unitW : U t → ℕ) p hp0.le hp1.le).Var
        (htExp (rgcrDesign (unitW : U t → ℕ) p hp0.le hp1.le) (rgcrAssign (G t) unitW)
          (fullExp (G t) true) (fullExp (G t) false) (μ t))
      ≤ C * (((dmax t : ℝ) + 1) ^ 2 * κ t ^ 4 / (Fintype.card (U t) : ℝ)) := fun t =>
    (var_htExp_rgcr_le (G t) p hp0 hp1 (dmax t) (hdeg t) (κ t) (hG t) (μ t) (hspec t) Ybar
      (hy1 t) (hy0 t)).trans (le_of_eq (by simp only [C]; ring))
  have hlim := hrate.const_mul C
  rw [mul_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun t => FiniteDesign.E_nonneg _ fun _ => sq_nonneg _) hup

/-- `(d + 1)² κ⁴ =o n` from `d + 1 =o √n` and bounded `κ`. -/
lemma rate_of_sqrt {n d κ : ℕ → ℝ} (hn : ∀ t, 0 ≤ n t) (κ₀ : ℝ) (hκ : ∀ t, κ t = κ₀)
    (hd : (fun t => d t + 1) =o[atTop] (fun t => Real.sqrt (n t))) :
    Tendsto (fun t => (d t + 1) ^ 2 * κ t ^ 4 / n t) atTop (𝓝 0) := by
  have h2 := (hd.pow (n := 2) two_pos).congr_right fun t => Real.sq_sqrt (hn t)
  have h := (h2.const_mul_left (κ₀ ^ 4)).tendsto_div_nhds_zero
  refine h.congr fun t => ?_
  rw [hκ t]; ring

/-- **Theorem 4.9, first case**: [`κ` fixed](hyp:hκ) and [`d_max = o(n^{1/2})`](hyp:hd), with
[`n → ∞`](hyp:hn). Otherwise as `tendsto_var_htExp_rgcr`; [`Var τ̂ → 0`](goal). -/
theorem tendsto_var_htExp_rgcr_of_const_kappa (G : ∀ t, Graph (U t)) (p : ℝ) (hp0 : 0 < p)
    (hp1 : p < 1)
    (hn : Tendsto (fun t => (Fintype.card (U t) : ℝ)) atTop atTop)
    (dmax : ℕ → ℕ) (hdeg : ∀ t v, (G t).deg v ≤ dmax t)
    (hd : (fun t => (dmax t : ℝ)) =o[atTop] (fun t => Real.sqrt (Fintype.card (U t))))
    (κ : ℝ) (hκ : ∀ t, (G t).RestrictedGrowth κ) (μ : ∀ t, U t → (U t → Bool) → ℝ)
    (hspec : ∀ t, ExposureSpec (fullExp (G t) true) (fullExp (G t) false) (μ t)) (Ybar : ℝ)
    (hy1 : ∀ t i, 0 ≤ μ t i (fun _ => true) ∧ μ t i (fun _ => true) ≤ Ybar)
    (hy0 : ∀ t i, 0 ≤ μ t i (fun _ => false) ∧ μ t i (fun _ => false) ≤ Ybar) :
    Tendsto (fun t => (rgcrDesign (unitW : U t → ℕ) p hp0.le hp1.le).Var
        (htExp (rgcrDesign (unitW : U t → ℕ) p hp0.le hp1.le) (rgcrAssign (G t) unitW)
          (fullExp (G t) true) (fullExp (G t) false) (μ t))) atTop (𝓝 0) := by
  refine tendsto_var_htExp_rgcr G p hp0 hp1 dmax hdeg (fun _ => κ) hκ μ hspec Ybar hy1 hy0 ?_
  have hsq : Tendsto (fun t => ‖Real.sqrt (Fintype.card (U t))‖) atTop atTop := by
    refine (Real.tendsto_sqrt_atTop.comp hn).congr fun t => ?_
    simp [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have h1 : (fun _ : ℕ => (1 : ℝ)) =o[atTop] (fun t => Real.sqrt (Fintype.card (U t))) :=
    (isLittleO_one_left_iff ℝ).mpr hsq
  exact rate_of_sqrt (fun t => Nat.cast_nonneg _) κ (fun _ => rfl) (hd.add h1)

/-- **Theorem 4.9, second case**: [`κ = o(n^{1/6})`](hyp:hκ) and [`d_max = o(n^{1/6})`](hyp:hd),
with [`n → ∞`](hyp:hn). Otherwise as `tendsto_var_htExp_rgcr`; [`Var τ̂ → 0`](goal). -/
theorem tendsto_var_htExp_rgcr_of_small_kappa (G : ∀ t, Graph (U t)) (p : ℝ) (hp0 : 0 < p)
    (hp1 : p < 1)
    (hn : Tendsto (fun t => (Fintype.card (U t) : ℝ)) atTop atTop)
    (dmax : ℕ → ℕ) (hdeg : ∀ t v, (G t).deg v ≤ dmax t)
    (hd : (fun t => (dmax t : ℝ)) =o[atTop] (fun t => (Fintype.card (U t) : ℝ) ^ (1 / 6 : ℝ)))
    (κ : ℕ → ℝ) (hG : ∀ t, (G t).RestrictedGrowth (κ t))
    (hκ : κ =o[atTop] (fun t => (Fintype.card (U t) : ℝ) ^ (1 / 6 : ℝ)))
    (μ : ∀ t, U t → (U t → Bool) → ℝ)
    (hspec : ∀ t, ExposureSpec (fullExp (G t) true) (fullExp (G t) false) (μ t)) (Ybar : ℝ)
    (hy1 : ∀ t i, 0 ≤ μ t i (fun _ => true) ∧ μ t i (fun _ => true) ≤ Ybar)
    (hy0 : ∀ t i, 0 ≤ μ t i (fun _ => false) ∧ μ t i (fun _ => false) ≤ Ybar) :
    Tendsto (fun t => (rgcrDesign (unitW : U t → ℕ) p hp0.le hp1.le).Var
        (htExp (rgcrDesign (unitW : U t → ℕ) p hp0.le hp1.le) (rgcrAssign (G t) unitW)
          (fullExp (G t) true) (fullExp (G t) false) (μ t))) atTop (𝓝 0) := by
  refine tendsto_var_htExp_rgcr G p hp0 hp1 dmax hdeg κ hG μ hspec Ybar hy1 hy0 ?_
  set r : ℕ → ℝ := fun t => (Fintype.card (U t) : ℝ) ^ (1 / 6 : ℝ)
  have hr : Tendsto (fun t => ‖r t‖) atTop atTop := by
    refine ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp hn).congr fun t => ?_
    simp [r, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  have hd1 : (fun t => (dmax t : ℝ) + 1) =o[atTop] r := hd.add ((isLittleO_one_left_iff ℝ).mpr hr)
  have h := ((hd1.pow (n := 2) two_pos).mul (hκ.pow (n := 4) four_pos)).congr_right
    (g₂ := fun t => (Fintype.card (U t) : ℝ)) fun t => by
      simp only [r]
      rw [← pow_add, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
      norm_num
  exact h.tendsto_div_nhds_zero

end Thm49

/-! ### A family satisfying Theorem 4.9's hypotheses with growing degree -/

section Witness

/-- [`a` disjoint cliques of `b` units](goal) on `Fin a × Fin b` (unit `(c, j)` is member `j` of
clique `c`). -/
def cliques (a b : ℕ) : Graph (Fin a × Fin b) where
  N v := univ.filter fun w => w.1 = v.1 ∧ w ≠ v
  symm i j := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨h.1.symm, Ne.symm h.2⟩, fun h => ⟨h.1.symm, Ne.symm h.2⟩⟩
  irrefl i := by simp

lemma cliques_cnbhd (a b : ℕ) (v : Fin a × Fin b) :
    (cliques a b).cnbhd v = univ.filter fun w => w.1 = v.1 := by
  ext w
  simp only [Graph.cnbhd, cliques, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro (rfl | h)
    · rfl
    · exact h.1
  · intro h
    by_cases hw : w = v
    · exact Or.inl hw
    · exact Or.inr ⟨h, hw⟩

lemma cliques_ball (a b : ℕ) (v : Fin a × Fin b) (r : ℕ) (hr : 1 ≤ r) :
    (cliques a b).ball r v = univ.filter fun w => w.1 = v.1 := by
  induction r, hr using Nat.le_induction with
  | base => rw [Graph.ball_one, cliques_cnbhd]
  | succ r hr ih =>
    ext w
    rw [Graph.mem_ball_succ, ih]
    simp only [cliques_cnbhd, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨u, hu, hw⟩ => hw.trans hu, fun h => ⟨v, rfl, h⟩⟩

lemma cliques_restrictedGrowth (a b : ℕ) : (cliques a b).RestrictedGrowth 1 := fun v r hr => by
  rw [cliques_ball a b v r hr, cliques_ball a b v (r + 1) (by omega), one_mul]

lemma cliques_deg (a b : ℕ) (v : Fin a × Fin b) : (cliques a b).deg v ≤ b - 1 := by
  have h := (cliques a b).card_cnbhd v
  rw [cliques_cnbhd] at h
  have hb : (univ.filter fun w : Fin a × Fin b => w.1 = v.1).card ≤ b := by
    calc (univ.filter fun w : Fin a × Fin b => w.1 = v.1).card
        ≤ ((univ.filter fun w : Fin a × Fin b => w.1 = v.1).image Prod.snd).card := by
          refine (Finset.card_image_of_injOn fun w hw u hu h => ?_).ge
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hw hu
          exact Prod.ext (hw.trans hu.symm) h
      _ ≤ (univ : Finset (Fin b)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = b := Finset.card_fin b
  omega

/-- The response `Yᵢ(z) = zᵢ` (in `[0, 1]`) is properly specified for full neighborhood
exposure on any graph. -/
lemma exposureSpec_own {V : Type*} [DecidableEq V] (G : Graph V) :
    ExposureSpec (fullExp G true) (fullExp G false)
      (fun i (z : V → Bool) => if z i then (1 : ℝ) else 0) := fun i z =>
  ⟨fun h => by simp [h i (G.mem_cnbhd_self i)], fun h => by simp [h i (G.mem_cnbhd_self i)]⟩

lemma isLittleO_id_sq : (fun t : ℕ => (t : ℝ)) =o[atTop] (fun t : ℕ => ((t : ℝ) + 1) ^ 2) := by
  have h1 : (fun t : ℕ => (t : ℝ)) =O[atTop] (fun t : ℕ => (t : ℝ) + 1) :=
    IsBigO.of_bound 1 (Eventually.of_forall fun t => by
      simp only [Real.norm_eq_abs, one_mul]
      rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by positivity)]
      linarith)
  have h2 : (fun _ : ℕ => (1 : ℝ)) =o[atTop] (fun t : ℕ => (t : ℝ) + 1) :=
    (isLittleO_one_left_iff ℝ).mpr (by
      refine tendsto_atTop_mono (fun t => ?_)
        (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop)
      rw [Real.norm_eq_abs]; exact le_abs_self _)
  exact ((h1.mul_isLittleO h2).congr_left fun t => mul_one _).congr_right fun t => by ring

/-- **Satisfiability of Theorem 4.9's hypotheses with growing degree.** On [`(t+1)³` disjoint
cliques of `t + 1` units](hyp:cliques) (so `n = (t+1)⁴`, `d_max = t`, `κ = 1`), the first case
applies: `d_max = t = o(n^{1/2})`, and [the variance of the HT GATE estimator under RGCR tends to
zero](goal) for [any `p ∈ (0, 1)`](hyp:hp0,hp1). -/
theorem tendsto_var_htExp_rgcr_cliques_pow4 (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    Tendsto (fun t => (rgcrDesign (unitW : Fin ((t + 1) ^ 3) × Fin (t + 1) → ℕ) p hp0.le
        hp1.le).Var (htExp (rgcrDesign (unitW : Fin ((t + 1) ^ 3) × Fin (t + 1) → ℕ) p hp0.le
          hp1.le) (rgcrAssign (cliques _ _) unitW) (fullExp (cliques _ _) true)
          (fullExp (cliques _ _) false) (fun i z => if z i then (1 : ℝ) else 0)))
      atTop (𝓝 0) := by
  have hcard : ∀ t : ℕ, (Fintype.card (Fin ((t + 1) ^ 3) × Fin (t + 1)) : ℝ)
      = ((t : ℝ) + 1) ^ 4 := fun t => by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; push_cast; ring
  refine tendsto_var_htExp_rgcr_of_const_kappa (U := fun t => Fin ((t + 1) ^ 3) × Fin (t + 1))
    (fun t => cliques _ _) p hp0 hp1 ?_ (fun t => t) (fun t v => ?_) ?_ 1
    (fun t => cliques_restrictedGrowth _ _) _ (fun t => exposureSpec_own _) 1
    (fun t i => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)
    (fun t i => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)
  · simp only [hcard]
    exact tendsto_pow_atTop (by norm_num) |>.comp
      (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop)
  · exact (cliques_deg _ _ v).trans (by omega)
  · refine isLittleO_id_sq.congr_right fun t => ?_
    rw [hcard, show ((t : ℝ) + 1) ^ 4 = (((t : ℝ) + 1) ^ 2) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]

/-- The same family with [`(t+1)¹¹` cliques](hyp:cliques) (`n = (t+1)¹²`) satisfies the second
case, `κ = 1` and `d_max = t = o(n^{1/6})`, and [`Var τ̂ → 0`](goal). -/
theorem tendsto_var_htExp_rgcr_cliques_pow12 (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    Tendsto (fun t => (rgcrDesign (unitW : Fin ((t + 1) ^ 11) × Fin (t + 1) → ℕ) p hp0.le
        hp1.le).Var (htExp (rgcrDesign (unitW : Fin ((t + 1) ^ 11) × Fin (t + 1) → ℕ) p hp0.le
          hp1.le) (rgcrAssign (cliques _ _) unitW) (fullExp (cliques _ _) true)
          (fullExp (cliques _ _) false) (fun i z => if z i then (1 : ℝ) else 0)))
      atTop (𝓝 0) := by
  have hcard : ∀ t : ℕ, (Fintype.card (Fin ((t + 1) ^ 11) × Fin (t + 1)) : ℝ)
      = ((t : ℝ) + 1) ^ 12 := fun t => by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; push_cast; ring
  have hroot : ∀ t : ℕ, (Fintype.card (Fin ((t + 1) ^ 11) × Fin (t + 1)) : ℝ) ^ (1 / 6 : ℝ)
      = ((t : ℝ) + 1) ^ 2 := fun t => by
    rw [hcard, show ((t : ℝ) + 1) ^ 12 = (((t : ℝ) + 1) ^ 2) ^ (6 : ℝ) by
      rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul],
      ← Real.rpow_mul (by positivity)]
    norm_num
  have h1 : (fun _ : ℕ => (1 : ℝ)) =o[atTop] (fun t : ℕ => ((t : ℝ) + 1) ^ 2) :=
    (isLittleO_one_left_iff ℝ).mpr (by
      refine tendsto_atTop_mono (fun t => ?_) ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop))
      rw [Real.norm_eq_abs]; exact le_abs_self _)
  refine tendsto_var_htExp_rgcr_of_small_kappa (U := fun t => Fin ((t + 1) ^ 11) × Fin (t + 1))
    (fun t => cliques _ _) p hp0 hp1 ?_ (fun t => t) (fun t v => ?_) ?_ (fun _ => 1)
    (fun t => cliques_restrictedGrowth _ _) ?_ _ (fun t => exposureSpec_own _) 1
    (fun t i => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)
    (fun t i => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)
  · simp only [hcard]
    exact tendsto_pow_atTop (by norm_num) |>.comp
      (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop)
  · exact (cliques_deg _ _ v).trans (by omega)
  · exact isLittleO_id_sq.congr_right fun t => (hroot t).symm
  · exact h1.congr_right fun t => (hroot t).symm

end Witness


/-! ### Theorem 5.1: the cycle, its oracle `k`-partitions, and the drift response -/

namespace UYCycle

/-- The [`n`-cycle](goal) on [`ZMod n`](hyp:n): unit `i` is joined to `i + 1` and `i − 1`. (The
erase makes the definition valid for every `n`; for `n ≥ 3` it is the cycle.) -/
def cycleG (n : ℕ) : Graph (ZMod n) where
  N i := ({i + 1, i - 1} : Finset (ZMod n)).erase i
  symm i j := by
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, h | h⟩
      · exact ⟨Ne.symm hne, Or.inr (by rw [h]; ring)⟩
      · exact ⟨Ne.symm hne, Or.inl (by rw [h]; ring)⟩
    · rintro ⟨hne, h | h⟩
      · exact ⟨Ne.symm hne, Or.inr (by rw [h]; ring)⟩
      · exact ⟨Ne.symm hne, Or.inl (by rw [h]; ring)⟩
  irrefl i := by simp

lemma mem_cnbhd_cycleG {n : ℕ} (i j : ZMod n) :
    j ∈ (cycleG n).cnbhd i ↔ j = i ∨ j = i + 1 ∨ j = i - 1 := by
  simp only [Graph.cnbhd, cycleG, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
  constructor
  · rintro (h | ⟨_, h⟩)
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h
    · by_cases hj : j = i
      · exact Or.inl hj
      · exact Or.inr ⟨hj, h⟩

/-- The [linear-in-means response with baseline `β`](goal) of §5,
`Yᵢ(z) = βᵢ + τ (∑_{j∈B₁(i)} zⱼ)/(1 + dᵢ)`, on [any graph](hyp:G); §5 takes
`βᵢ = a + b hᵢ`. (The paper prints `zᵢ` inside the sum, a typo for `zⱼ`.) -/
noncomputable def limResp {V : Type*} [DecidableEq V] (G : Graph V) (β : V → ℝ) (τ : ℝ) (i : V)
    (z : V → Bool) : ℝ :=
  β i + τ * (∑ j ∈ G.cnbhd i, if z j then (1 : ℝ) else 0) / (1 + G.deg i)

lemma limResp_const {V : Type*} [DecidableEq V] (G : Graph V) (β : V → ℝ) (τ : ℝ) (i : V)
    (x : Bool) : limResp G β τ i (fun _ => x) = β i + τ * (if x then 1 else 0) := by
  unfold limResp
  rw [Finset.sum_const, G.card_cnbhd, nsmul_eq_mul]
  have : (1 : ℝ) + G.deg i ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- The linear-in-means response is properly specified for full neighborhood exposure. -/
lemma limResp_spec {V : Type*} [DecidableEq V] (G : Graph V) (β : V → ℝ) (τ : ℝ) :
    ExposureSpec (fullExp G true) (fullExp G false) (limResp G β τ) := by
  intro i z
  have key : ∀ x, fullExp G x i z → limResp G β τ i z = limResp G β τ i (fun _ => x) := by
    intro x h
    unfold limResp
    congr 3
    exact Finset.sum_congr rfl fun j hj => by rw [h j hj]
  exact ⟨key true, key false⟩

variable {k m : ℕ} [NeZero k] [NeZero m]

/-- The [unit at position `c m + j`](goal) of the cycle on `k m` units: member [`j`](hyp:j) of
[arc `c`](hyp:c) of the base partition into `k` arcs of `m` consecutive units. -/
def pos (c : Fin k) (j : Fin m) : ZMod (k * m) := ((c.val * m + j.val : ℕ) : ZMod (k * m))

omit [NeZero k] [NeZero m] in
lemma cm_add_lt (c : Fin k) (j : Fin m) : c.val * m + j.val < k * m := by
  have := c.isLt; have := j.isLt; nlinarith

omit [NeZero k] [NeZero m] in
lemma val_pos (c : Fin k) (j : Fin m) : (pos c j).val = c.val * m + j.val := by
  rw [pos, ZMod.val_natCast, Nat.mod_eq_of_lt (cm_add_lt c j)]

/-- The [arc of the base partition](goal) containing [unit `u`](hyp:u): `⌊u/m⌋`. -/
def arcOf (u : ZMod (k * m)) : Fin k :=
  ⟨u.val / m, (Nat.div_lt_iff_lt_mul (Nat.pos_of_neZero m)).mpr (ZMod.val_lt u)⟩

/-- The [position of unit `u` within its arc](goal): `u mod m`. -/
def offOf (u : ZMod (k * m)) : Fin m := ⟨u.val % m, Nat.mod_lt _ (Nat.pos_of_neZero m)⟩

lemma arcOf_pos (c : Fin k) (j : Fin m) : arcOf (pos c j) = c := by
  ext
  simp only [arcOf, val_pos]
  rw [mul_comm, Nat.mul_add_div (Nat.pos_of_neZero m), Nat.div_eq_of_lt j.isLt, add_zero]

omit [NeZero k] in
lemma offOf_pos (c : Fin k) (j : Fin m) : offOf (pos c j) = j := by
  ext
  simp only [offOf, val_pos]
  exact Nat.mul_add_mod_of_lt j.isLt

lemma pos_arcOf_offOf (u : ZMod (k * m)) : pos (arcOf u) (offOf u) = u := by
  simp only [pos, arcOf, offOf]
  rw [Nat.div_add_mod', ZMod.natCast_zmod_val]

lemma pos_bijective : Function.Bijective (fun x : Fin k × Fin m => pos x.1 x.2) := by
  refine ⟨fun x y h => ?_, fun u => ⟨(arcOf u, offOf u), pos_arcOf_offOf u⟩⟩
  have h1 := congrArg arcOf h
  have h2 := congrArg offOf h
  simp only [arcOf_pos, offOf_pos] at h1 h2
  exact Prod.ext h1 h2

/-- The first unit of an arc. -/
def j0 : Fin m := ⟨0, Nat.pos_of_neZero m⟩

/-- The last unit of an arc. -/
def j1 : Fin m := ⟨m - 1, Nat.sub_lt (Nat.pos_of_neZero m) one_pos⟩

@[simp] lemma val_j0 : (j0 : Fin m).val = 0 := rfl

@[simp] lemma val_j1 : (j1 : Fin m).val = m - 1 := rfl

lemma j0_ne_j1 (hm : 2 ≤ m) : (j0 : Fin m) ≠ j1 := by
  intro h; have := congrArg Fin.val h; simp [j0, j1] at this; omega

omit [NeZero k] [NeZero m] in
lemma pos_succ (c : Fin k) (j : Fin m) (hj : j.val + 1 < m) :
    pos c j + 1 = pos c ⟨j.val + 1, hj⟩ := by
  simp only [pos]; push_cast; ring

lemma pos_j1_succ (c : Fin k) : pos c (j1 : Fin m) + 1 = pos (c + 1) j0 := by
  have hm := Nat.pos_of_neZero m
  have e1 : pos c (j1 : Fin m) + 1 = (((c.val + 1) * m : ℕ) : ZMod (k * m)) := by
    simp only [pos, j1]
    rw [show c.val * m + (m - 1) = (c.val + 1) * m - 1 by
      rw [add_mul, one_mul]; omega]
    rw [Nat.cast_sub (by nlinarith)]
    ring
  rw [e1, pos, ← ZMod.natCast_mod, Nat.mul_mod_mul_right, Fin.val_add, Fin.val_one']
  simp [j0, Nat.add_mod]

omit [NeZero k] [NeZero m] in
lemma pos_pred (c : Fin k) (j : Fin m) (hj : 0 < j.val) :
    pos c j - 1 = pos c ⟨j.val - 1, by omega⟩ := by
  rw [sub_eq_iff_eq_add, pos_succ c ⟨j.val - 1, by omega⟩
    (show j.val - 1 + 1 < m by have := j.isLt; omega)]
  congr 1; ext; show j.val = (j.val - 1) + 1; omega

lemma pos_j0_pred (c : Fin k) : pos c (j0 : Fin m) - 1 = pos (c - 1) j1 := by
  rw [sub_eq_iff_eq_add, pos_j1_succ, sub_add_cancel]

lemma arcOf_succ (c : Fin k) (j : Fin m) :
    arcOf (pos c j + 1) = if j = j1 then c + 1 else c := by
  split_ifs with h
  · rw [h, pos_j1_succ, arcOf_pos]
  · have : j.val + 1 < m := by
      have h' : j.val ≠ m - 1 := fun h' => h (Fin.ext h')
      have := j.isLt; omega
    rw [pos_succ c j this, arcOf_pos]

lemma arcOf_pred (c : Fin k) (j : Fin m) :
    arcOf (pos c j - 1) = if j = j0 then c - 1 else c := by
  split_ifs with h
  · rw [h, pos_j0_pred, arcOf_pos]
  · have : 0 < j.val := Nat.pos_of_ne_zero fun h' => h (Fin.ext h')
    rw [pos_pred c j this, arcOf_pos]

/-! #### The random oracle `k`-partition and the RGCR design -/

/-- The shift by [rotation `r`](hyp:r) ([as a unit](goal)). -/
def rot (r : Fin m) : ZMod (k * m) := ((r : ℕ) : ZMod (k * m))

/-- The [arc containing unit `i`](goal) in the oracle `k`-partition with [rotation `r`](hyp:r):
the base partition shifted by `r`, so the arcs are `{r + c m, …, r + c m + m − 1}`. The `m = n/k`
rotations give the `n/k` oracle `k`-partitions. -/
def oArc (r : Fin m) (i : ZMod (k * m)) : Fin k := arcOf (i - rot r)

/-- The [cluster-level design](goal): independent arms with probability `1/2` for [`k`](hyp:k)
clusters. -/
noncomputable abbrev Dz (k : ℕ) : FiniteDesign (Fin k → Bool) :=
  design (C := Fin k) (1 / 2) (by norm_num) (by norm_num)

/-- §5's [RGCR design](goal) with a random oracle `k`-partition: a uniformly random rotation, then
independent cluster randomization of the `k` arcs at `p = 1/2`. -/
noncomputable def oDesign : FiniteDesign (Fin m × (Fin k → Bool)) :=
  mixDesign (uniformDesign (Fin m)) fun _ => Dz k

/-- The [unit-level assignment](goal): each unit takes its arc's arm. -/
def oAssign : Fin m × (Fin k → Bool) → ZMod (k * m) → Bool := fun x => lift (oArc x.1) x.2

lemma oArc_pos_add (r : Fin m) (c : Fin k) (j : Fin m) : oArc r (pos c j + rot r) = c := by
  rw [oArc, add_sub_cancel_right, arcOf_pos]

/-- The indicator that [cluster `c`](hyp:c) has [arm `x`](hyp:x) under [`z`](hyp:z)
([the indicator](goal)). -/
def tx (x : Bool) (c : Fin k) (z : Fin k → Bool) : ℝ := if z c = x then 1 else 0

/-- The [exposure indicator](goal) of [the unit at position `j` of arc `c`](hyp:c,j) to [arm
`x`](hyp:x) as a function of [the cluster arms](hyp:z): its own arc, and the previous (next) arc
if it is the first (last) unit of its arc. -/
def expPoly (x : Bool) (c : Fin k) (j : Fin m) (z : Fin k → Bool) : ℝ :=
  tx x c z * (if j = j0 then tx x (c - 1) z else 1) * (if j = j1 then tx x (c + 1) z else 1)

lemma fullExp_oAssign (r : Fin m) (c : Fin k) (j : Fin m) (x : Bool) (z : Fin k → Bool) :
    fullExp (cycleG (k * m)) x (pos c j + rot r) (oAssign (r, z)) ↔
      z c = x ∧ z (if j = j1 then c + 1 else c) = x ∧ z (if j = j0 then c - 1 else c) = x := by
  unfold fullExp
  simp only [mem_cnbhd_cycleG, forall_eq_or_imp, forall_eq, oAssign, lift]
  have e1 : oArc r (pos c j + rot r + 1) = arcOf (pos c j + 1) := by
    rw [oArc, show pos c j + rot r + 1 - rot r = pos c j + 1 by ring]
  have e2 : oArc r (pos c j + rot r - 1) = arcOf (pos c j - 1) := by
    rw [oArc, show pos c j + rot r - 1 - rot r = pos c j - 1 by ring]
  rw [oArc_pos_add, e1, e2, arcOf_succ, arcOf_pred]

lemma expInd_oAssign (r : Fin m) (c : Fin k) (j : Fin m) (x : Bool) (z : Fin k → Bool) :
    expInd oAssign (fullExp (cycleG (k * m)) x) (pos c j + rot r) (r, z) = expPoly x c j z := by
  unfold expInd FiniteDesign.ind
  rw [if_congr (fullExp_oAssign r c j x z) rfl rfl]
  unfold expPoly tx
  by_cases h1 : j = j1 <;> by_cases h0 : j = j0 <;> simp only [h1, h0, if_true, if_false] <;>
    split_ifs <;> simp_all

/-! #### Centered arms -/

/-- The [centered arm](goal) `wᶜ = 1[z c] − 1/2` of [cluster `c`](hyp:c). -/
noncomputable def wv (c : Fin k) (z : Fin k → Bool) : ℝ := treatInd c z - 1 / 2

/-- The [sign of an arm](goal): `+1` for [treatment](hyp:x), `−1` for control. -/
def sgnB (x : Bool) : ℝ := if x then 1 else -1

omit [NeZero k] in
lemma tx_eq (x : Bool) (c : Fin k) (z : Fin k → Bool) : tx x c z = 1 / 2 + sgnB x * wv c z := by
  cases x <;> cases h : z c <;> simp [tx, sgnB, wv, treatInd, h] <;> norm_num

omit [NeZero k] in
lemma wv_eq_cm (c : Fin k) : wv c = centeredMonomial (fun _ => (1 / 2 : ℝ)) {c} := by
  funext z; simp [wv, centeredMonomial]

omit [NeZero k] in
lemma wv_mul_eq_cm {c d : Fin k} (h : c ≠ d) :
    (fun z => wv c z * wv d z) = centeredMonomial (fun _ => (1 / 2 : ℝ)) {c, d} := by
  funext z; simp [wv, centeredMonomial, Finset.prod_pair h]

omit [NeZero k] in
lemma E_cm (S : Finset (Fin k)) :
    (Dz k).E (centeredMonomial (fun _ => (1 / 2 : ℝ)) S) = if S = ∅ then 1 else 0 :=
  bernoulliDesign_E_centeredMonomial _ _ _ S

omit [NeZero k] in
lemma E_cm_mul (S T : Finset (Fin k)) :
    (Dz k).E (fun z => centeredMonomial (fun _ => (1 / 2 : ℝ)) S z *
        centeredMonomial (fun _ => (1 / 2 : ℝ)) T z)
      = if S = T then ∏ _j ∈ S, (1 / 2 : ℝ) * (1 - 1 / 2) else 0 :=
  bernoulliDesign_E_centeredMonomial_mul _ _ _ S T

omit [NeZero k] in
lemma E_wv (c : Fin k) : (Dz k).E (wv c) = 0 := by
  rw [wv_eq_cm, E_cm, if_neg (Finset.singleton_ne_empty c)]

omit [NeZero k] in
lemma wv_sq (c : Fin k) (z : Fin k → Bool) : wv c z * wv c z = 1 / 4 := by
  unfold wv treatInd; split_ifs <;> norm_num

omit [NeZero k] in
lemma E_wv_mul (c d : Fin k) :
    (Dz k).E (fun z => wv c z * wv d z) = if c = d then 1 / 4 else 0 := by
  split_ifs with h
  · subst h; rw [FiniteDesign.E_congr _ (wv_sq c), FiniteDesign.E_const]
  · rw [wv_mul_eq_cm h, E_cm]
    simp

omit [NeZero k] in
lemma E_wv_mul3 (c : Fin k) {d e : Fin k} (hde : d ≠ e) :
    (Dz k).E (fun z => wv c z * (wv d z * wv e z)) = 0 := by
  have := E_cm_mul {c} {d, e}
  rw [if_neg (fun h => by
    have := congrArg Finset.card h
    rw [Finset.card_singleton, Finset.card_pair hde] at this; omega)] at this
  rw [← this]
  refine FiniteDesign.E_congr _ fun z => ?_
  rw [← wv_eq_cm, ← congrFun (wv_mul_eq_cm hde) z]

omit [NeZero k] in
lemma E_wv_mul4 {c c' d d' : Fin k} (hc : c ≠ c') (hd : d ≠ d') :
    (Dz k).E (fun z => (wv c z * wv c' z) * (wv d z * wv d' z))
      = if ({c, c'} : Finset (Fin k)) = {d, d'} then 1 / 16 else 0 := by
  rw [show (fun z => (wv c z * wv c' z) * (wv d z * wv d' z)) = fun z =>
      centeredMonomial (fun _ => (1 / 2 : ℝ)) {c, c'} z *
        centeredMonomial (fun _ => (1 / 2 : ℝ)) {d, d'} z from funext fun z => by
    rw [← congrFun (wv_mul_eq_cm hc) z, ← congrFun (wv_mul_eq_cm hd) z], E_cm_mul]
  split_ifs with h
  · rw [Finset.prod_const, Finset.card_pair hc]; norm_num
  · rfl

lemma E_expPoly (hk : 2 ≤ k) (hm : 2 ≤ m) (x : Bool) (c : Fin k) (j : Fin m) :
    (Dz k).E (expPoly x c j)
      = 1 / 2 - (if j = j0 then 1 / 4 else 0) - (if j = j1 then 1 / 4 else 0) := by
  have h1 : (1 : Fin k) ≠ 0 := by
    intro h; have := congrArg Fin.val h; rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)] at this
    simp at this
  have hc1 : c ≠ c + 1 := fun h => h1 (by simpa using congrArg (· - c) h)
  have hc2 : c ≠ c - 1 := fun h => h1 (by simpa using congrArg (c - ·) h)
  have hpair : ∀ d, c ≠ d → (Dz k).E (fun z => tx x c z * tx x d z) = 1 / 4 := by
    intro d hcd
    simp only [tx_eq]
    have e : (fun z => (1 / 2 + sgnB x * wv c z) * (1 / 2 + sgnB x * wv d z))
        = fun z => 1 / 4 + (sgnB x / 2 * wv c z + (sgnB x / 2 * wv d z
          + sgnB x ^ 2 * (wv c z * wv d z))) := by funext z; ring
    rw [e, FiniteDesign.E_add, FiniteDesign.E_add, FiniteDesign.E_add, FiniteDesign.E_const,
      FiniteDesign.E_const_mul, FiniteDesign.E_const_mul, FiniteDesign.E_const_mul, E_wv, E_wv,
      E_wv_mul, if_neg hcd]
    ring
  have hone : (Dz k).E (tx x c) = 1 / 2 := by
    rw [show tx x c = fun z => 1 / 2 + sgnB x * wv c z from funext (tx_eq x c)]
    rw [FiniteDesign.E_add, FiniteDesign.E_const, FiniteDesign.E_const_mul, E_wv]; ring
  have h01 := j0_ne_j1 hm
  unfold expPoly
  by_cases a0 : j = j0
  · simp only [a0, h01, if_true, if_false, mul_one]
    rw [hpair _ hc2]; norm_num
  · by_cases a1 : j = j1
    · simp only [a1, Ne.symm h01, if_true, if_false, mul_one]
      rw [hpair _ hc1]; norm_num
    · simp only [a0, a1, if_false, mul_one]
      rw [hone]; ring

/-! #### The HT numerator for one rotation -/

/-- The [HT numerator for one partition](goal) `∑ᵤ [E¹ᵤ (Bᵤ + τ) − E⁰ᵤ Bᵤ]`, with [baselines
`B c j`](hyp:B) of the unit at position `j` of arc `c`, [a constant effect `τ`](hyp:τ) and
[cluster arms `z`](hyp:z). -/
noncomputable def htNumerator (B : Fin k → Fin m → ℝ) (τ : ℝ) (z : Fin k → Bool) : ℝ :=
  ∑ c, ∑ j, (expPoly true c j z * (B c j + τ) - expPoly false c j z * B c j)

/-- The [coefficient of `wᶜ`](goal) in the numerator: arc [`c`](hyp:c)'s units with weight one,
except that its two end units weigh `1/2` and the adjacent end units of the neighboring arcs
`1/2` (in `g = 2B + τ`), for [baselines `B`](hyp:B) and [effect `τ`](hyp:τ). -/
noncomputable def coefC (B : Fin k → Fin m → ℝ) (τ : ℝ) (c : Fin k) : ℝ :=
  ∑ j, (2 * B c j + τ) - B c j0 - B c j1 + B (c + 1) j0 + B (c - 1) j1

lemma unit_eq (hm : 2 ≤ m) (B : Fin k → Fin m → ℝ) (τ : ℝ) (c : Fin k) (j : Fin m)
    (z : Fin k → Bool) :
    expPoly true c j z * (B c j + τ) - expPoly false c j z * B c j
      = τ / 2 + (2 * B c j + τ) * wv c z
        + (if j = j0 then -τ / 4 + (B c j + τ / 2) * (wv (c - 1) z - wv c z)
            + τ * (wv c z * wv (c - 1) z) else 0)
        + (if j = j1 then -τ / 4 + (B c j + τ / 2) * (wv (c + 1) z - wv c z)
            + τ * (wv c z * wv (c + 1) z) else 0) := by
  have h01 := j0_ne_j1 hm
  unfold expPoly
  simp only [tx_eq, sgnB, if_true, Bool.false_eq_true, if_false]
  by_cases a0 : j = j0
  · simp only [a0, h01, if_true, if_false]; ring
  · by_cases a1 : j = j1
    · simp only [a1, Ne.symm h01, if_true, if_false]; ring
    · simp only [a0, a1, if_false]; ring

lemma sum_unit (hm : 2 ≤ m) (B : Fin k → Fin m → ℝ) (τ : ℝ) (c : Fin k) (z : Fin k → Bool) :
    ∑ j, (expPoly true c j z * (B c j + τ) - expPoly false c j z * B c j)
      = m * τ / 2 + (∑ j, (2 * B c j + τ)) * wv c z
        + (-τ / 4 + (B c j0 + τ / 2) * (wv (c - 1) z - wv c z) + τ * (wv c z * wv (c - 1) z))
        + (-τ / 4 + (B c j1 + τ / 2) * (wv (c + 1) z - wv c z)
            + τ * (wv c z * wv (c + 1) z)) := by
  rw [Finset.sum_congr rfl fun j _ => unit_eq hm B τ c j z]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul]
  ring

/-- **The numerator as a polynomial in the centered arms.** For [any baselines](hyp:B), [effect
`τ`](hyp:τ) and [arms](hyp:z), with [arcs of at least two units](hyp:hm), [the numerator is
`k τ (m − 1)/2 + ∑_c Cᶜ wᶜ + 2τ ∑_c wᶜ wᶜ⁺¹`](goal). -/
theorem htNumerator_eq (hm : 2 ≤ m) (B : Fin k → Fin m → ℝ) (τ : ℝ) (z : Fin k → Bool) :
    htNumerator B τ z = k * τ * (m - 1) / 2 + ∑ c, coefC B τ c * wv c z
      + 2 * τ * ∑ c, wv c z * wv (c + 1) z := by
  unfold htNumerator
  rw [Finset.sum_congr rfl fun c _ => sum_unit hm B τ c z]
  set G : Fin k → ℝ := fun c => ∑ j, (2 * B c j + τ)
  set P0 : Fin k → ℝ := fun c => B c j0 + τ / 2
  set P1 : Fin k → ℝ := fun c => B c j1 + τ / 2
  have key : ∀ c, m * τ / 2 + G c * wv c z
        + (-τ / 4 + P0 c * (wv (c - 1) z - wv c z) + τ * (wv c z * wv (c - 1) z))
        + (-τ / 4 + P1 c * (wv (c + 1) z - wv c z) + τ * (wv c z * wv (c + 1) z))
      = (m * τ / 2 - τ / 2) + (G c - P0 c - P1 c) * wv c z + P0 c * wv (c - 1) z
        + P1 c * wv (c + 1) z + τ * (wv c z * wv (c - 1) z)
        + τ * (wv c z * wv (c + 1) z) := fun c => by ring
  rw [Finset.sum_congr rfl fun c _ => key c]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have r1 : ∑ c, P0 c * wv (c - 1) z = ∑ c, P0 (c + 1) * wv c z :=
    Fintype.sum_equiv (Equiv.subRight 1) _ _ fun c => by simp
  have r2 : ∑ c, P1 c * wv (c + 1) z = ∑ c, P1 (c - 1) * wv c z :=
    Fintype.sum_equiv (Equiv.addRight 1) _ _ fun c => by simp
  have r3 : ∑ c, wv c z * wv (c - 1) z = ∑ c, wv c z * wv (c + 1) z :=
    Fintype.sum_equiv (Equiv.subRight 1) _ _ fun c => by simp [mul_comm]
  have hC : ∑ c, coefC B τ c * wv c z = ∑ c, (G c - P0 c - P1 c) * wv c z
      + ∑ c, P0 (c + 1) * wv c z + ∑ c, P1 (c - 1) * wv c z := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => by simp only [coefC, G, P0, P1]; ring
  rw [r1, r2, r3, hC]
  ring

omit [NeZero m] in
lemma one_ne_zero_fin (hk : 2 ≤ k) : (1 : Fin k) ≠ 0 := by
  intro h; have := congrArg Fin.val h
  rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)] at this; simp at this

omit [NeZero m] in
lemma one_add_one_ne_zero (hk : 3 ≤ k) : (1 + 1 : Fin k) ≠ 0 := by
  intro h; have := congrArg Fin.val h
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < k by omega),
    Nat.mod_eq_of_lt (show 1 + 1 < k by omega)] at this
  simp at this

omit [NeZero m] in
lemma ne_add_one (hk : 2 ≤ k) (c : Fin k) : c ≠ c + 1 := fun h =>
  one_ne_zero_fin hk (by simpa using congrArg (· - c) h)

omit [NeZero m] in
lemma pair_eq_iff (hk : 3 ≤ k) (c d : Fin k) :
    ({c, c + 1} : Finset (Fin k)) = {d, d + 1} ↔ c = d := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have hc : c ∈ ({d, d + 1} : Finset (Fin k)) := h ▸ Finset.mem_insert_self c _
  have hc1 : c + 1 ∈ ({d, d + 1} : Finset (Fin k)) := h ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc hc1
  rcases hc with hc | hc
  · exact hc
  · exfalso
    subst hc
    rcases hc1 with h' | h'
    · apply one_add_one_ne_zero hk
      have : d + (1 + 1) = d + 0 := by rw [add_zero, ← add_assoc]; exact h'
      exact add_left_cancel this
    · exact ne_add_one (by omega) d (add_right_cancel h').symm

omit [NeZero m] in
lemma E_wv_mul3' (hk : 2 ≤ k) (c d : Fin k) :
    (Dz k).E (fun z => wv c z * (wv d z * wv (d + 1) z)) = 0 :=
  E_wv_mul3 c (ne_add_one hk d)

omit [NeZero m] in
lemma E_wv_mul4' (hk : 3 ≤ k) (c d : Fin k) :
    (Dz k).E (fun z => (wv c z * wv (c + 1) z) * (wv d z * wv (d + 1) z))
      = if c = d then 1 / 16 else 0 := by
  rw [E_wv_mul4 (ne_add_one (by omega) c) (ne_add_one (by omega) d)]
  exact if_congr (pair_eq_iff hk c d) rfl rfl

omit [NeZero m] in
lemma E_htNumerator_aux (hk : 2 ≤ k) (C : Fin k → ℝ) (τ : ℝ) :
    (Dz k).E (fun z => ∑ c, C c * wv c z + 2 * τ * ∑ c, wv c z * wv (c + 1) z) = 0 := by
  rw [FiniteDesign.E_add, FiniteDesign.E_sum, FiniteDesign.E_const_mul, FiniteDesign.E_sum]
  simp only [FiniteDesign.E_const_mul, E_wv, E_wv_mul, if_neg (ne_add_one hk _)]
  simp

/-- [The numerator has mean `k τ (m − 1)/2`](goal) over [independent `p = 1/2` arms](hyp:hk,hm). -/
lemma E_htNumerator (hk : 2 ≤ k) (hm : 2 ≤ m) (B : Fin k → Fin m → ℝ) (τ : ℝ) :
    (Dz k).E (htNumerator B τ) = k * τ * (m - 1) / 2 := by
  rw [FiniteDesign.E_congr _ fun z => htNumerator_eq hm B τ z]
  rw [show (fun z => k * τ * (m - 1) / 2 + ∑ c, coefC B τ c * wv c z
      + 2 * τ * ∑ c, wv c z * wv (c + 1) z) = fun z => k * τ * (m - 1) / 2 +
      (∑ c, coefC B τ c * wv c z + 2 * τ * ∑ c, wv c z * wv (c + 1) z) from
    funext fun z => by ring, FiniteDesign.E_add, FiniteDesign.E_const, E_htNumerator_aux hk]
  ring

/-- **The conditional variance of the numerator.** With [`k ≥ 3` arcs](hyp:hk) of [at least
two units](hyp:hm), [`Var_z = (1/4) ∑_c Cᶜ² + k τ²/4`](goal). -/
lemma Var_htNumerator (hk : 3 ≤ k) (hm : 2 ≤ m) (B : Fin k → Fin m → ℝ) (τ : ℝ) :
    (Dz k).Var (htNumerator B τ) = (∑ c, coefC B τ c ^ 2) / 4 + k * τ ^ 2 / 4 := by
  set C := coefC B τ
  unfold FiniteDesign.Var
  rw [E_htNumerator (by omega) hm]
  have hpt : ∀ z, (htNumerator B τ z - k * τ * (m - 1) / 2) ^ 2
      = (∑ c, ∑ d, (C c * C d) * (wv c z * wv d z))
        + 4 * τ * (∑ c, ∑ d, C c * (wv c z * (wv d z * wv (d + 1) z)))
        + 4 * τ ^ 2 * (∑ c, ∑ d, (wv c z * wv (c + 1) z) * (wv d z * wv (d + 1) z)) := by
    intro z
    rw [htNumerator_eq hm]
    have e1 : (∑ c, C c * wv c z) * (∑ d, C d * wv d z)
        = ∑ c, ∑ d, (C c * C d) * (wv c z * wv d z) := by
      rw [Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
    have e2 : (∑ c, C c * wv c z) * (∑ d, wv d z * wv (d + 1) z)
        = ∑ c, ∑ d, C c * (wv c z * (wv d z * wv (d + 1) z)) := by
      rw [Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
    have e3 : (∑ c, wv c z * wv (c + 1) z) * (∑ d, wv d z * wv (d + 1) z)
        = ∑ c, ∑ d, (wv c z * wv (c + 1) z) * (wv d z * wv (d + 1) z) := Finset.sum_mul_sum _ _ _ _
    rw [← e1, ← e2, ← e3]
    ring
  rw [FiniteDesign.E_congr _ hpt, FiniteDesign.E_add, FiniteDesign.E_add,
    FiniteDesign.E_const_mul, FiniteDesign.E_const_mul]
  have t1 : (Dz k).E (fun z => ∑ c, ∑ d, (C c * C d) * (wv c z * wv d z))
      = (∑ c, C c ^ 2) / 4 := by
    simp only [FiniteDesign.E_sum, FiniteDesign.E_const_mul, E_wv_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun c _ => by ring
  have t2 : (Dz k).E (fun z => ∑ c, ∑ d, C c * (wv c z * (wv d z * wv (d + 1) z))) = 0 := by
    simp only [FiniteDesign.E_sum, FiniteDesign.E_const_mul, E_wv_mul3' (by omega : 2 ≤ k),
      mul_zero, Finset.sum_const_zero]
  have t3 : (Dz k).E (fun z => ∑ c, ∑ d, (wv c z * wv (c + 1) z) * (wv d z * wv (d + 1) z))
      = k / 16 := by
    simp only [FiniteDesign.E_sum, E_wv_mul4' hk, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  rw [t1, t2, t3]
  ring

/-! #### Exposure probabilities and the estimator under one rotation -/

lemma val_offOf (u : ZMod (k * m)) :
    (offOf u).val = (ZMod.castHom (dvd_mul_left m k) (ZMod m) u).val := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]; rfl

/-- Over the `m` rotations, a unit sits once at each position of its arc. -/
lemma offOf_sub_rot_bijective (i : ZMod (k * m)) :
    Function.Bijective (fun r : Fin m => offOf (i - rot r)) := by
  rw [← Finite.injective_iff_bijective]
  intro r r' h
  have h1 := congrArg Fin.val h
  simp only [val_offOf, map_sub] at h1
  have h2 := sub_right_inj.mp (ZMod.val_injective m h1)
  simp only [rot, map_natCast] at h2
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt r.isLt, Nat.mod_eq_of_lt r'.isLt] at h2
  exact Fin.ext h2

lemma sum_rot_ite (i : ZMod (k * m)) (j : Fin m) (v : ℝ) :
    ∑ r : Fin m, (if offOf (i - rot r) = j then v else 0) = v := by
  rw [Fintype.sum_bijective _ (offOf_sub_rot_bijective i) _ (fun j' => if j' = j then v else 0)
    (fun _ => rfl)]
  simp

/-- **Exposure probabilities.** On the cycle with [`k ≥ 2` arcs of `m ≥ 2` units](hyp:hk,hm),
under the oracle-partition design, [every unit is exposed to either arm with probability
`(m − 1)/(2m)`](goal). -/
theorem oDesign_expProb (hk : 2 ≤ k) (hm : 2 ≤ m) (x : Bool) (i : ZMod (k * m)) :
    expProb oDesign oAssign (fullExp (cycleG (k * m)) x) i = (m - 1) / (2 * m) := by
  unfold expProb
  rw [oDesign, Pr_mixDesign, E_uniformDesign, Fintype.card_fin]
  have hu : ∀ r : Fin m, (Dz k).Pr (fun z => fullExp (cycleG (k * m)) x i (oAssign (r, z)))
      = 1 / 2 - (if offOf (i - rot r) = j0 then 1 / 4 else 0)
        - (if offOf (i - rot r) = j1 then 1 / 4 else 0) := by
    intro r
    have hi : pos (arcOf (i - rot r)) (offOf (i - rot r)) + rot r = i := by
      rw [pos_arcOf_offOf]; ring
    rw [← E_expPoly hk hm x (arcOf (i - rot r)) (offOf (i - rot r))]
    refine FiniteDesign.E_congr _ fun z => ?_
    have := expInd_oAssign r (arcOf (i - rot r)) (offOf (i - rot r)) x z
    rw [hi] at this
    rw [← this]; rfl
  rw [Finset.sum_congr rfl fun r _ => hu r]
  simp only [Finset.sum_sub_distrib, sum_rot_ite, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have : (m : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne m)
  field_simp
  ring

/-- The [baselines of the oracle-partition units](goal) under [rotation `r`](hyp:r), for [unit
baselines `β`](hyp:β): `B c j = β(c m + j + r)`. -/
def Bof (β : ZMod (k * m) → ℝ) (r : Fin m) : Fin k → Fin m → ℝ := fun c j => β (pos c j + rot r)

lemma pos_add_rot_bijective (r : Fin m) :
    Function.Bijective (fun x : Fin k × Fin m => pos x.1 x.2 + rot r) :=
  (Equiv.addRight (rot r)).bijective.comp pos_bijective

lemma sum_units (r : Fin m) (f : ZMod (k * m) → ℝ) :
    ∑ i, f i = ∑ c, ∑ j, f (pos c j + rot r) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_bijective _ (pos_add_rot_bijective r) _ _ fun _ => rfl).symm

/-- **The estimator under one rotation.** With [`k ≥ 2` arcs of `m ≥ 2` units](hyp:hk,hm), any
[baselines `β`](hyp:β) and [effect `τ`](hyp:τ), the HT estimator of the linear-in-means GATE
under full neighborhood exposure is [`2/(k(m − 1))` times the numerator](goal) at [rotation
`r` and arms `z`](hyp:r,z). -/
theorem htExp_oDesign (hk : 2 ≤ k) (hm : 2 ≤ m) (β : ZMod (k * m) → ℝ) (τ : ℝ) (r : Fin m)
    (z : Fin k → Bool) :
    htExp oDesign oAssign (fullExp (cycleG (k * m)) true) (fullExp (cycleG (k * m)) false)
        (limResp (cycleG (k * m)) β τ) (r, z)
      = 2 / (k * (m - 1)) * htNumerator (Bof β r) τ z := by
  rw [htExp_eq_sum_htUnit oDesign oAssign _ _ _ (limResp_spec _ β τ)]
  simp only [htUnit, oDesign_expProb hk hm, limResp_const]
  rw [sum_units r]
  simp only [expInd_oAssign, ZMod.card]
  unfold htNumerator Bof
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
  have h0 : (m : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne m)
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne k)
  have h1 : (m : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  simp only [if_true, Bool.false_eq_true, if_false]
  push_cast
  field_simp
  ring

/-- The [GATE of the linear-in-means response is `τ`](goal), for [any graph, baselines and
effect](hyp:G,β,τ). -/
lemma gate_limResp {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (G : Graph V)
    (β : V → ℝ) (τ : ℝ) : gate (limResp G β τ) = τ := by
  unfold gate
  simp only [limResp_const, if_true, Bool.false_eq_true, if_false]
  rw [Finset.sum_congr rfl fun i _ => show β i + τ * 1 - (β i + τ * 0) = τ by ring,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

/-- **Unbiasedness given the partition.** With [`k ≥ 2` arcs of `m ≥ 2` units](hyp:hk,hm), for
every [rotation `r`](hyp:r), [the HT estimator has conditional mean `τ`, the GATE](goal). -/
theorem oDesign_cond_mean (hk : 2 ≤ k) (hm : 2 ≤ m) (β : ZMod (k * m) → ℝ) (τ : ℝ)
    (r : Fin m) :
    (Dz k).E (fun z => htExp oDesign oAssign (fullExp (cycleG (k * m)) true)
        (fullExp (cycleG (k * m)) false) (limResp (cycleG (k * m)) β τ) (r, z))
      = gate (limResp (cycleG (k * m)) β τ) := by
  rw [gate_limResp, FiniteDesign.E_congr _ fun z => htExp_oDesign hk hm β τ r z,
    FiniteDesign.E_const_mul, E_htNumerator hk hm]
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne k)
  have h1 : (m : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  field_simp

/-- **The exact variance for any baseline.** On the cycle with [`k ≥ 3` arcs of `m ≥ 2`
units](hyp:hk,hm), any [baselines `β`](hyp:β) and [effect `τ`](hyp:τ), [the variance of the HT
estimator is `((1/m) ∑_r ∑_c Cᶜ(r)² + k τ²)/(k²(m − 1)²)`](goal), where `Cᶜ(r)` is
`coefC (Bof β r) τ c`. -/
theorem oDesign_var (hk : 3 ≤ k) (hm : 2 ≤ m) (β : ZMod (k * m) → ℝ) (τ : ℝ) :
    oDesign.Var (htExp oDesign oAssign (fullExp (cycleG (k * m)) true)
        (fullExp (cycleG (k * m)) false) (limResp (cycleG (k * m)) β τ))
      = ((1 / m) * ∑ r, ∑ c, coefC (Bof β r) τ c ^ 2 + k * τ ^ 2)
          / (k ^ 2 * (m - 1) ^ 2) := by
  set X := htExp oDesign oAssign (fullExp (cycleG (k * m)) true)
    (fullExp (cycleG (k * m)) false) (limResp (cycleG (k * m)) β τ) with hX
  rw [show oDesign.Var X = (mixDesign (uniformDesign (Fin m)) fun _ => Dz k).Var X from rfl,
    var_mixDesign]
  have hmean : (fun r => (Dz k).E (fun z => X (r, z))) = fun _ => τ := by
    funext r
    rw [hX, oDesign_cond_mean (by omega) hm, gate_limResp]
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne k)
  have h0 : (m : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne m)
  have h1 : (m : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hV : ∀ r, (Dz k).Var (fun z => X (r, z))
      = (∑ c, coefC (Bof β r) τ c ^ 2) / (k ^ 2 * (m - 1) ^ 2) + τ ^ 2 / (k * (m - 1) ^ 2) := by
    intro r
    rw [(Dz k).Var_congr fun z => htExp_oDesign (by omega) hm β τ r z,
      FiniteDesign.Var_const_mul, Var_htNumerator hk hm]
    field_simp
    ring
  have hz : (uniformDesign (Fin m)).Var (fun _ => τ) = 0 := by
    simp [FiniteDesign.Var]
  beta_reduce
  rw [hmean, hz, add_zero]
  simp only [hV]
  rw [E_uniformDesign, Fintype.card_fin, Finset.sum_add_distrib, ← Finset.sum_div,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-! #### The drift baseline `hᵢ = sin(2π i/n)` -/

/-- The [angle of position `x`](goal) on [the `n`-cycle](hyp:n): `2π x/n`. -/
noncomputable def ang (n : ℕ) (x : ℝ) : ℝ := 2 * Real.pi * x / n

/-- §5's [baseline `a + b hᵢ`](goal) with the drift `hᵢ = sin(2π i/n)`, for [unit `i` of the
`n`-cycle](hyp:i) and [constants `a`, `b`](hyp:a,b). -/
noncomputable def sinBase (a b : ℝ) (n : ℕ) (i : ZMod n) : ℝ := a + b * Real.sin (ang n i.val)

omit [NeZero k] [NeZero m] in
lemma sin_ang_intCast {n : ℕ} [NeZero n] (z : ℤ) :
    Real.sin (ang n ((z : ZMod n).val)) = Real.sin (ang n z) := by
  have h := ZMod.val_intCast (n := n) z
  rw [Int.emod_def] at h
  have h3 : (((z : ZMod n).val : ℕ) : ℝ) = (z : ℝ) - n * ((z / (n : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast h
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  rw [h3, show ang n ((z : ℝ) - n * ((z / (n : ℤ) : ℤ) : ℝ))
      = ang n z - ((z / (n : ℤ) : ℤ) : ℝ) * (2 * Real.pi) by unfold ang; field_simp]
  exact Real.sin_sub_int_mul_two_pi _ _

omit [NeZero k] [NeZero m] in
/-- Telescoping: `2 sin h ∑_{s<N} cos(2 s h) = sin((2N − 1) h) + sin h`. -/
lemma two_sin_mul_sum_cos (h : ℝ) (N : ℕ) :
    2 * Real.sin h * ∑ s ∈ range N, Real.cos (2 * s * h)
      = Real.sin ((2 * N - 1) * h) + Real.sin h := by
  induction N with
  | zero => simp [neg_mul, Real.sin_neg]
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have e1 : (2 * ((N + 1 : ℕ) : ℝ) - 1) * h = 2 * N * h + h := by push_cast; ring
    have e2 : (2 * (N : ℝ) - 1) * h = 2 * N * h - h := by ring
    rw [e1, e2, Real.sin_add, Real.sin_sub]
    ring

omit [NeZero k] [NeZero m] in
/-- Telescoping: `2 sin h ∑_{s<N} sin(2 s h) = cos h − cos((2N − 1) h)`. -/
lemma two_sin_mul_sum_sin (h : ℝ) (N : ℕ) :
    2 * Real.sin h * ∑ s ∈ range N, Real.sin (2 * s * h)
      = Real.cos h - Real.cos ((2 * N - 1) * h) := by
  induction N with
  | zero => simp [neg_mul, Real.cos_neg]
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have e1 : (2 * ((N + 1 : ℕ) : ℝ) - 1) * h = 2 * N * h + h := by push_cast; ring
    have e2 : (2 * (N : ℝ) - 1) * h = 2 * N * h - h := by ring
    rw [e1, e2, Real.cos_add, Real.cos_sub]
    ring

omit [NeZero k] [NeZero m] in
lemma sin_pi_mul_div_pos {n ℓ : ℕ} (hℓ : 0 < ℓ) (hℓn : ℓ < n) :
    0 < Real.sin (Real.pi * ℓ / n) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hl : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hln : (ℓ : ℝ) < n := by exact_mod_cast hℓn
  apply Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos Real.pi_pos hl) hn)
  rw [div_lt_iff₀ hn]
  nlinarith [Real.pi_pos]

omit [NeZero k] [NeZero m] in
/-- [Full-period cosine sums vanish](goal): `∑_{s<n} cos(2π ℓ s/n) = 0` for
[`0 < ℓ < n`](hyp:hℓ,hℓn). -/
lemma sum_cos_full {n ℓ : ℕ} (hℓ : 0 < ℓ) (hℓn : ℓ < n) :
    ∑ s ∈ range n, Real.cos (2 * s * (Real.pi * ℓ / n)) = 0 := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have h := two_sin_mul_sum_cos (Real.pi * ℓ / n) n
  rw [show (2 * (n : ℝ) - 1) * (Real.pi * ℓ / n) = ℓ * (2 * Real.pi) - Real.pi * ℓ / n by
    field_simp, Real.sin_nat_mul_two_pi_sub, neg_add_cancel] at h
  have h2 : 2 * Real.sin (Real.pi * ℓ / n) ≠ 0 := by
    have := sin_pi_mul_div_pos hℓ hℓn; positivity
  exact (mul_eq_zero.mp h).resolve_left h2

omit [NeZero k] [NeZero m] in
/-- [Full-period sine sums vanish](goal): `∑_{s<n} sin(2π ℓ s/n) = 0` for [`0 < ℓ < n`](hyp:hℓ,hℓn).
-/
lemma sum_sin_full {n ℓ : ℕ} (hℓ : 0 < ℓ) (hℓn : ℓ < n) :
    ∑ s ∈ range n, Real.sin (2 * s * (Real.pi * ℓ / n)) = 0 := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have h := two_sin_mul_sum_sin (Real.pi * ℓ / n) n
  rw [show (2 * (n : ℝ) - 1) * (Real.pi * ℓ / n) = ℓ * (2 * Real.pi) - Real.pi * ℓ / n by
    field_simp, Real.cos_nat_mul_two_pi_sub, sub_self] at h
  have h2 : 2 * Real.sin (Real.pi * ℓ / n) ≠ 0 := by
    have := sin_pi_mul_div_pos hℓ hℓn; positivity
  exact (mul_eq_zero.mp h).resolve_left h2

omit [NeZero k] [NeZero m] in
/-- [The sum over the `n ≥ 3` positions](hyp:hn) of a [squared first harmonic](hyp:A,B,C)
`(A + B sin θ_s + C cos θ_s)²` [is `n (A² + (B² + C²)/2)`](goal). -/
lemma sum_sq_trig {n : ℕ} (hn : 3 ≤ n) (A B C : ℝ) :
    ∑ s ∈ range n, (A + B * Real.sin (ang n s) + C * Real.cos (ang n s)) ^ 2
      = n * (A ^ 2 + (B ^ 2 + C ^ 2) / 2) := by
  have e1 : ∀ s : ℕ, ang n s = 2 * s * (Real.pi * ((1 : ℕ) : ℝ) / n) := fun s => by
    unfold ang; push_cast; ring
  have e2 : ∀ s : ℕ, 2 * ang n s = 2 * s * (Real.pi * ((2 : ℕ) : ℝ) / n) := fun s => by
    unfold ang; push_cast; ring
  have hpt : ∀ s : ℕ, (A + B * Real.sin (ang n s) + C * Real.cos (ang n s)) ^ 2
      = (A ^ 2 + (B ^ 2 + C ^ 2) / 2)
        + (C ^ 2 - B ^ 2) / 2 * Real.cos (2 * s * (Real.pi * ((2 : ℕ) : ℝ) / n))
        + 2 * A * B * Real.sin (2 * s * (Real.pi * ((1 : ℕ) : ℝ) / n))
        + 2 * A * C * Real.cos (2 * s * (Real.pi * ((1 : ℕ) : ℝ) / n))
        + B * C * Real.sin (2 * s * (Real.pi * ((2 : ℕ) : ℝ) / n)) := by
    intro s
    rw [← e1, ← e2, Real.cos_two_mul, Real.sin_two_mul]
    linear_combination B ^ 2 * Real.sin_sq_add_cos_sq (ang n s)
  rw [Finset.sum_congr rfl fun s _ => hpt s]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, sum_cos_full (n := n) (ℓ := 1) one_pos (by omega),
    sum_cos_full (n := n) (ℓ := 2) two_pos (by omega),
    sum_sin_full (n := n) (ℓ := 1) one_pos (by omega),
    sum_sin_full (n := n) (ℓ := 2) two_pos (by omega)]
  ring

/-! #### The arc totals of the drift -/

/-- The [edge terms of `P`](goal) for [the `n`-cycle](hyp:n) cut into [arcs of `m`](hyp:m). -/
noncomputable def PcE (n m : ℕ) : ℝ :=
  (-Real.cos (ang n 0) - Real.cos (ang n (m - 1)) + Real.cos (ang n m) + Real.cos (ang n (-1))) / 2

/-- The [edge terms of `Q`](goal) for [the `n`-cycle](hyp:n) cut into [arcs of `m`](hyp:m). -/
noncomputable def QcE (n m : ℕ) : ℝ :=
  (-Real.sin (ang n 0) - Real.sin (ang n (m - 1)) + Real.sin (ang n m) + Real.sin (ang n (-1))) / 2

/-- The [coefficient `P` of `sin θ_s`](goal) in the drift total `S(s)` of an arc, for [the
`n`-cycle](hyp:n) cut into [arcs of `m`](hyp:m). -/
noncomputable def Pc (n m : ℕ) : ℝ := ∑ j ∈ range m, Real.cos (ang n j) + PcE n m

/-- The [coefficient `Q` of `cos θ_s`](goal) in the drift total `S(s)` of an arc, for [the
`n`-cycle](hyp:n) cut into [arcs of `m`](hyp:m). -/
noncomputable def Qc (n m : ℕ) : ℝ := ∑ j ∈ range m, Real.sin (ang n j) + QcE n m

/-- The [drift total `S(s)`](goal) of the arc that starts at [position `s`](hyp:s), with its
end units weighted `1/2` and the adjacent end units of the neighboring arcs `1/2`, on [the
`n`-cycle](hyp:n) cut into [arcs of `m`](hyp:m). -/
noncomputable def Sd (n m : ℕ) (s : ℝ) : ℝ :=
  ∑ j ∈ range m, Real.sin (ang n (s + j))
    + (-Real.sin (ang n (s + 0)) - Real.sin (ang n (s + (m - 1))) + Real.sin (ang n (s + m))
      + Real.sin (ang n (s + -1))) / 2

omit [NeZero k] [NeZero m] in
lemma Sd_eq (n m : ℕ) (s : ℝ) :
    Sd n m s = Pc n m * Real.sin (ang n s) + Qc n m * Real.cos (ang n s) := by
  have key : ∀ t, Real.sin (ang n (s + t))
      = Real.sin (ang n s) * Real.cos (ang n t) + Real.cos (ang n s) * Real.sin (ang n t) := by
    intro t; rw [show ang n (s + t) = ang n s + ang n t by unfold ang; ring, Real.sin_add]
  unfold Sd Pc Qc PcE QcE
  simp only [key, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

lemma sin_pos_rot (c : Fin k) (j : Fin m) (r : Fin m) :
    Real.sin (ang (k * m) ((pos c j + rot r).val))
      = Real.sin (ang (k * m) (((c.val * m + r.val : ℕ) : ℝ) + j.val)) := by
  have : pos c j + rot r = (((c.val * m + r.val + j.val : ℕ) : ℤ) : ZMod (k * m)) := by
    simp only [pos, rot, Int.cast_natCast]; push_cast; ring
  rw [this, sin_ang_intCast]
  push_cast; ring_nf

lemma sin_next_rot (hm : 1 ≤ m) (c : Fin k) (r : Fin m) :
    Real.sin (ang (k * m) ((pos (c + 1) j0 + rot r).val))
      = Real.sin (ang (k * m) (((c.val * m + r.val : ℕ) : ℝ) + m)) := by
  have : pos (c + 1) j0 + rot r = (((c.val * m + r.val + m : ℕ) : ℤ) : ZMod (k * m)) := by
    rw [← pos_j1_succ]
    simp only [pos, rot, val_j1, Int.cast_natCast]
    rw [show c.val * m + r.val + m = c.val * m + (m - 1) + 1 + r.val by omega]
    push_cast; ring
  rw [this, sin_ang_intCast]
  push_cast; ring_nf

lemma sin_prev_rot (c : Fin k) (r : Fin m) :
    Real.sin (ang (k * m) ((pos (c - 1) j1 + rot r).val))
      = Real.sin (ang (k * m) (((c.val * m + r.val : ℕ) : ℝ) + -1)) := by
  have : pos (c - 1) j1 + rot r = ((((c.val * m + r.val : ℕ) : ℤ) - 1 : ℤ) : ZMod (k * m)) := by
    rw [← pos_j0_pred]
    simp only [pos, rot, val_j0]; push_cast; ring
  rw [this, sin_ang_intCast]
  push_cast; ring_nf

/-- For the drift baseline, [the coefficient `Cᶜ(r)` is `m (2a + τ) + 2b S(c m + r)`](goal), for
[arcs of `m ≥ 1`](hyp:hm), [constants `a`, `b`, `τ`](hyp:a,b,τ), [rotation `r`](hyp:r) and
[arc `c`](hyp:c). -/
lemma coefC_sin (hm : 1 ≤ m) (a b τ : ℝ) (r : Fin m) (c : Fin k) :
    coefC (Bof (sinBase a b (k * m)) r) τ c
      = m * (2 * a + τ) + 2 * b * Sd (k * m) m ((c.val * m + r.val : ℕ) : ℝ) := by
  have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
  unfold coefC Bof sinBase Sd
  simp only [sin_next_rot hm, sin_prev_rot]
  simp only [sin_pos_rot, val_j0, val_j1, hm1, Nat.cast_zero]
  rw [Finset.sum_range (fun j => Real.sin (ang (k * m) (((c.val * m + r.val : ℕ) : ℝ) + j)))]
  simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  ring

omit [NeZero k] [NeZero m] in
lemma sum_fin_prod_range (f : ℕ → ℝ) :
    ∑ c : Fin k, ∑ r : Fin m, f (c.val * m + r.val) = ∑ s ∈ range (k * m), f s := by
  rw [← Fin.sum_univ_eq_sum_range, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv finProdFinEquiv _ _ fun x => by
    simp only [finProdFinEquiv_apply_val]; ring_nf

lemma sum_coefC_sin (hk : 3 ≤ k) (hm : 2 ≤ m) (a b τ : ℝ) :
    ∑ r : Fin m, ∑ c : Fin k, coefC (Bof (sinBase a b (k * m)) r) τ c ^ 2
      = ((k * m : ℕ) : ℝ) * ((m * (2 * a + τ)) ^ 2
          + ((2 * b * Pc (k * m) m) ^ 2 + (2 * b * Qc (k * m) m) ^ 2) / 2) := by
  set F : ℕ → ℝ := fun s => (m * (2 * a + τ) + 2 * b * Pc (k * m) m * Real.sin (ang (k * m) s)
    + 2 * b * Qc (k * m) m * Real.cos (ang (k * m) s)) ^ 2 with hF
  have hpt : ∀ (r : Fin m) (c : Fin k),
      coefC (Bof (sinBase a b (k * m)) r) τ c ^ 2 = F (c.val * m + r.val) := by
    intro r c
    rw [hF, coefC_sin (by omega), Sd_eq]; ring
  calc ∑ r : Fin m, ∑ c : Fin k, coefC (Bof (sinBase a b (k * m)) r) τ c ^ 2
      = ∑ r : Fin m, ∑ c : Fin k, F (c.val * m + r.val) :=
        Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => hpt r c
    _ = ∑ c : Fin k, ∑ r : Fin m, F (c.val * m + r.val) := Finset.sum_comm
    _ = ∑ s ∈ range (k * m), F s := sum_fin_prod_range F
    _ = _ := by rw [hF]; exact sum_sq_trig (by nlinarith) _ _ _

/-- **Theorem 5.1, exact finite-`n` variance (independent randomization).** On the `n`-cycle
with `n = k m`, [`k ≥ 3` arcs of `m ≥ 2` units](hyp:hk,hm), the drift baseline
`a + b sin(2π i/n)` and [effect `τ`](hyp:a,b,τ), under a random oracle `k`-partition with
independent `p = 1/2` arms, [the HT estimator of the GATE has variance
`(m² (2a + τ)² + 2b² (P² + Q²) + τ²)/(k (m − 1)²)`](goal), with `P = Pc n m`, `Q = Qc n m`. -/
theorem var_htExp_oDesign_eq (hk : 3 ≤ k) (hm : 2 ≤ m) (a b τ : ℝ) :
    oDesign.Var (htExp oDesign oAssign (fullExp (cycleG (k * m)) true)
        (fullExp (cycleG (k * m)) false) (limResp (cycleG (k * m)) (sinBase a b (k * m)) τ))
      = (m ^ 2 * (2 * a + τ) ^ 2 + 2 * b ^ 2 * (Pc (k * m) m ^ 2 + Qc (k * m) m ^ 2) + τ ^ 2)
          / (k * (m - 1) ^ 2) := by
  rw [oDesign_var hk hm, sum_coefC_sin hk hm]
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne k)
  have h0 : (m : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne m)
  have h1 : (m : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  push_cast
  field_simp

end UYCycle

end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib

@[deprecated (since := "2026-12-13")] alias ugander_yin_thm_4_9_general := tendsto_var_htExp_rgcr
@[deprecated (since := "2026-12-13")]
alias ugander_yin_thm_4_9_i := tendsto_var_htExp_rgcr_of_const_kappa
@[deprecated (since := "2026-12-13")]
alias ugander_yin_thm_4_9_ii := tendsto_var_htExp_rgcr_of_small_kappa
@[deprecated (since := "2026-12-13")] alias thm_4_9_witness_i := tendsto_var_htExp_rgcr_cliques_pow4
@[deprecated (since := "2026-12-13")]
alias thm_4_9_witness_ii := tendsto_var_htExp_rgcr_cliques_pow12

end ExperimentLib

namespace ExperimentLib.UYCycle

@[deprecated (since := "2026-12-13")] alias ugander_yin_thm_5_1_exact := var_htExp_oDesign_eq

end ExperimentLib.UYCycle
