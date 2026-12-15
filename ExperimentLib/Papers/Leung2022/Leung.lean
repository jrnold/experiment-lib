/-
M13a: finite-sample core of Leung (2022), "Rate-optimal cluster-randomized designs for spatial
interference", Annals of Statistics 50(5), 3064–3087 (arXiv 2111.04219).

Leung's estimator is a Horvitz–Thompson estimator on *neighborhood exposure*: unit `i` counts
as treated (control) only if every cluster meeting its `κ`-neighborhood is treated (control).
Here the geometry is abstracted into, for each unit, the finite set `Γ i` of clusters its
exposure watches. Everything in this file is exact and finite-sample:

* `E_T1`, `E_T0` (Remark 3): the exposure probabilities are `p^k` and `(1−p)^k`, `k = |Γ i|`.
* `abs_bias_expHat_le` (Theorem 1, bias part): if every unit's outcome moves by at most `ψ i`
  when assignments outside its watched units change, the bias is at most `(1/n) ∑ 2ψ i`.
* `bias_expHat_linB`: under the linear model `linB` the bias is exactly minus the interference
  mass from units whose clusters are *not* watched. With `Γ i = {C(i)}` the estimator *is*
  Horvitz–Thompson (`expHat_singleton`) and this is M12's `bias_linB`.
* `interference_linB`, `interference_cliffOrd` (Proposition 1): `linB`, and hence the
  Cliff–Ord reduced form, satisfies Leung's interference condition with the tail mass of `B`.
* `gate_interference_lower`: an outcome gated on a whole neighborhood being treated moves by
  its full size when a single unit of that neighborhood flips. This is why the construction in
  the proof of Theorem 2 (supplement) violates Assumption 3.
* `abs_Cov_le_of_approx` (Lemma B.1, step 1): two estimator summands that are uniformly close
  to functions of disjoint sets of clusters have covariance bounded by the approximation errors.

See `docs/notes/leung-proof-check.md`.
-/
module

public import ExperimentLib.Statistics.DesignBased.Variance
public import ExperimentLib.Core.Exposure.ClusterIndicators
public import Causalean.Experimentation.DesignBased.Designs.BernoulliMoments
public import ExperimentLib.Results.LinearInterference
public import Causalean.Experimentation.DesignBased.ProductBlock
public import Mathlib.Analysis.PSeries

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib

variable {U C : Type*} [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C]

/-! ### Theorem 1, bias part (finite sample) -/

omit [Fintype U] [DecidableEq U] [DecidableEq C] [Fintype C] in
/-- If every cluster watched by `T1 S` is treated, the unit-level assignment is all-treated on
every unit whose cluster is watched. -/
lemma lift_eq_true_of_T1 (clus : U → C) (S : Finset C) (z : C → Bool)
    (h : ∀ c ∈ S, z c = true) (j : U) (hj : clus j ∈ S) : lift clus z j = true := h _ hj

/-- Expectation bound for a `{0,1}`-valued weight times a quantity bounded where the weight is
one. -/
lemma abs_E_mul_ind_le (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (w X : (C → Bool) → ℝ) (b : ℝ)
    (hw : ∀ z, w z = 0 ∨ (w z = 1 ∧ |X z| ≤ b)) :
    |(design (C := C) p hp0 hp1).E (fun z => w z * X z)|
      ≤ b * (design (C := C) p hp0 hp1).E w := by
  have hup : ∀ z, w z * X z ≤ b * w z := fun z => by
    rcases hw z with h | ⟨h, hb⟩
    · rw [h]; simp
    · rw [h, one_mul, mul_one]; exact (le_abs_self _).trans hb
  have hlo : ∀ z, -(b * w z) ≤ w z * X z := fun z => by
    rcases hw z with h | ⟨h, hb⟩
    · rw [h]; simp
    · rw [h, one_mul, mul_one]; exact neg_le_of_abs_le hb
  have e1 := (design (C := C) p hp0 hp1).E_nonneg (X := fun z => b * w z - w z * X z)
    (fun z => by have := hup z; linarith)
  have e2 := (design (C := C) p hp0 hp1).E_nonneg (X := fun z => w z * X z + b * w z)
    (fun z => by have := hlo z; linarith)
  rw [FiniteDesign.E_sub, FiniteDesign.E_const_mul] at e1
  rw [FiniteDesign.E_add, FiniteDesign.E_const_mul] at e2
  rw [abs_le]; constructor <;> linarith

omit [DecidableEq U] in
/-- **Theorem 1 (bias), finite-sample form.** Suppose [each unit's watched clusters cover a set
of units `S i`](hyp:hcov) and [its outcome moves by at most `ψ i` when only assignments outside
`S i` change](hyp:hψ) (Leung's Assumption 3 with `S i = N(i, κₙ)`). Then for [`p` strictly
between zero and one](hyp:hp0,hp1) the exposure estimator's absolute bias is at most
`(1/n) ∑ᵢ 2ψᵢ`. -/
theorem abs_bias_expHat_le (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (clus : U → C)
    (Γ : U → Finset C) (S : U → Finset U) (hcov : ∀ i, ∀ j ∈ S i, clus j ∈ Γ i)
    (μ : U → (U → Bool) → ℝ) (ψ : U → ℝ)
    (hψ : ∀ i (d d' : U → Bool), (∀ j ∈ S i, d j = d' j) → |μ i d - μ i d'| ≤ ψ i) :
    |(design (C := C) p hp0.le hp1.le).E (expHat p clus Γ μ) - gate μ|
      ≤ (1 / (Fintype.card U : ℝ)) * ∑ i, 2 * ψ i := by
  set D := design (C := C) p hp0.le hp1.le
  have hn : (0 : ℝ) ≤ 1 / (Fintype.card U : ℝ) := by positivity
  -- Per-unit bias.
  have hunit : ∀ i, |D.E (fun z => (T1 (Γ i) z / p ^ (Γ i).card
        - T0 (Γ i) z / (1 - p) ^ (Γ i).card) * μ i (lift clus z))
        - (μ i (fun _ => true) - μ i (fun _ => false))| ≤ 2 * ψ i := by
    intro i
    have hk1 : (0 : ℝ) < p ^ (Γ i).card := pow_pos hp0 _
    have hk0 : (0 : ℝ) < (1 - p) ^ (Γ i).card := pow_pos (by linarith) _
    have hE1 := E_T1 (C := C) p hp0.le hp1.le (Γ i)
    have hE0 := E_T0 (C := C) p hp0.le hp1.le (Γ i)
    -- treated arm: E[T1 (Y − Y(1))] / p^k
    have h1 := abs_E_mul_ind_le (C := C) p hp0.le hp1.le (T1 (Γ i))
      (fun z => μ i (lift clus z) - μ i (fun _ => true)) (ψ i) (fun z => by
        rcases T1_eq_one_or_zero (Γ i) z with ⟨h, hall⟩ | h
        · right; refine ⟨h, hψ i _ _ fun j hj => ?_⟩
          exact lift_eq_true_of_T1 clus (Γ i) z hall j (hcov i j hj)
        · left; exact h)
    have h0 := abs_E_mul_ind_le (C := C) p hp0.le hp1.le (T0 (Γ i))
      (fun z => μ i (lift clus z) - μ i (fun _ => false)) (ψ i) (fun z => by
        rcases T0_eq_one_or_zero (Γ i) z with ⟨h, hall⟩ | h
        · right; refine ⟨h, hψ i _ _ fun j hj => ?_⟩
          exact hall _ (hcov i j hj)
        · left; exact h)
    rw [hE1] at h1; rw [hE0] at h0
    have e1 : D.E (fun z => T1 (Γ i) z * (μ i (lift clus z) - μ i (fun _ => true)))
        = D.E (fun z => T1 (Γ i) z * μ i (lift clus z))
          - μ i (fun _ => true) * p ^ (Γ i).card := by
      rw [← hE1, ← FiniteDesign.E_const_mul, ← FiniteDesign.E_sub]
      exact FiniteDesign.E_congr _ fun z => by ring
    have e0 : D.E (fun z => T0 (Γ i) z * (μ i (lift clus z) - μ i (fun _ => false)))
        = D.E (fun z => T0 (Γ i) z * μ i (lift clus z))
          - μ i (fun _ => false) * (1 - p) ^ (Γ i).card := by
      rw [← hE0, ← FiniteDesign.E_const_mul, ← FiniteDesign.E_sub]
      exact FiniteDesign.E_congr _ fun z => by ring
    have esplit : D.E (fun z => (T1 (Γ i) z / p ^ (Γ i).card
        - T0 (Γ i) z / (1 - p) ^ (Γ i).card) * μ i (lift clus z))
        = D.E (fun z => T1 (Γ i) z * μ i (lift clus z)) / p ^ (Γ i).card
          - D.E (fun z => T0 (Γ i) z * μ i (lift clus z)) / (1 - p) ^ (Γ i).card := by
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_comm _ (p ^ (Γ i).card)⁻¹,
        mul_comm _ ((1 - p) ^ (Γ i).card)⁻¹, ← FiniteDesign.E_const_mul,
        ← FiniteDesign.E_const_mul, ← FiniteDesign.E_sub]
      exact FiniteDesign.E_congr _ fun z => by ring
    rw [e1] at h1; rw [e0] at h0; rw [esplit]
    have a1 : |D.E (fun z => T1 (Γ i) z * μ i (lift clus z)) / p ^ (Γ i).card
        - μ i (fun _ => true)| ≤ ψ i := by
      rw [show D.E (fun z => T1 (Γ i) z * μ i (lift clus z)) / p ^ (Γ i).card
          - μ i (fun _ => true) = (D.E (fun z => T1 (Γ i) z * μ i (lift clus z))
          - μ i (fun _ => true) * p ^ (Γ i).card) / p ^ (Γ i).card by field_simp]
      rw [abs_div, abs_of_pos hk1, div_le_iff₀ hk1]; exact h1
    have a0 : |D.E (fun z => T0 (Γ i) z * μ i (lift clus z)) / (1 - p) ^ (Γ i).card
        - μ i (fun _ => false)| ≤ ψ i := by
      rw [show D.E (fun z => T0 (Γ i) z * μ i (lift clus z)) / (1 - p) ^ (Γ i).card
          - μ i (fun _ => false) = (D.E (fun z => T0 (Γ i) z * μ i (lift clus z))
          - μ i (fun _ => false) * (1 - p) ^ (Γ i).card) / (1 - p) ^ (Γ i).card by field_simp]
      rw [abs_div, abs_of_pos hk0, div_le_iff₀ hk0]; exact h0
    calc _ = |(D.E (fun z => T1 (Γ i) z * μ i (lift clus z)) / p ^ (Γ i).card
              - μ i (fun _ => true))
            - (D.E (fun z => T0 (Γ i) z * μ i (lift clus z)) / (1 - p) ^ (Γ i).card
              - μ i (fun _ => false))| := by ring_nf
      _ ≤ _ := (abs_sub _ _).trans (by linarith)
  unfold expHat gate
  rw [FiniteDesign.E_const_mul, FiniteDesign.E_sum, ← mul_sub, ← Finset.sum_sub_distrib,
    abs_mul, abs_of_nonneg hn]
  exact mul_le_mul_of_nonneg_left
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hunit i)) hn

/-! ### Exact bias under the linear model -/
omit [DecidableEq U] [Fintype C] [DecidableEq C] in
lemma integrand_expHat_linB (p : ℝ) (clus : U → C) (Γ : U → Finset C) (a : U → ℝ)
    (B : U → U → ℝ) (i : U) (z : C → Bool) :
    (T1 (Γ i) z / p ^ (Γ i).card - T0 (Γ i) z / (1 - p) ^ (Γ i).card) *
        linB a B i (lift clus z)
      = a i / p ^ (Γ i).card * T1 (Γ i) z - a i / (1 - p) ^ (Γ i).card * T0 (Γ i) z
        + ∑ j, (B i j / p ^ (Γ i).card * (T1 (Γ i) z * (if z (clus j) then (1 : ℝ) else 0))
          - B i j / (1 - p) ^ (Γ i).card
              * (T0 (Γ i) z * (if z (clus j) then (1 : ℝ) else 0))) := by
  have hlift : ∀ k, (if lift clus z k then (1 : ℝ) else 0) = if z (clus k) then 1 else 0 :=
    fun _ => rfl
  simp only [linB, hlift, mul_add, Finset.mul_sum]
  have : ∀ j, (T1 (Γ i) z / p ^ (Γ i).card - T0 (Γ i) z / (1 - p) ^ (Γ i).card) *
      (B i j * (if z (clus j) then (1 : ℝ) else 0))
      = B i j / p ^ (Γ i).card * (T1 (Γ i) z * (if z (clus j) then (1 : ℝ) else 0))
        - B i j / (1 - p) ^ (Γ i).card
            * (T0 (Γ i) z * (if z (clus j) then (1 : ℝ) else 0)) := fun j => by ring
  simp only [this]
  ring

omit [DecidableEq U] in
/-- **Exact expectation under the linear model.** For [`p` strictly between zero and
one](hyp:hp0,hp1), Leung's exposure estimator has expectation
`(1/n) ∑ᵢ ∑ⱼ B_ij 1[C(j) ∈ Γᵢ]`: it recovers exactly the interference from units whose clusters
the exposure watches. -/
theorem E_expHat_linB (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (clus : U → C) (Γ : U → Finset C)
    (a : U → ℝ) (B : U → U → ℝ) :
    (design (C := C) p hp0.le hp1.le).E (expHat p clus Γ (linB a B))
      = (1 / (Fintype.card U : ℝ)) * ∑ i, ∑ j, if clus j ∈ Γ i then B i j else 0 := by
  unfold expHat
  rw [FiniteDesign.E_const_mul, FiniteDesign.E_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hk1 : p ^ (Γ i).card ≠ 0 := pow_ne_zero _ hp0.ne'
  have hk0 : (1 - p) ^ (Γ i).card ≠ 0 := pow_ne_zero _ (by linarith)
  rw [(design (C := C) p hp0.le hp1.le).E_congr (integrand_expHat_linB p clus Γ a B i)]
  simp only [FiniteDesign.E_add, FiniteDesign.E_sub, FiniteDesign.E_const_mul,
    FiniteDesign.E_sum, E_T1, E_T0, E_T1_mul_ind, E_T0_mul_ind]
  rw [show a i / p ^ (Γ i).card * p ^ (Γ i).card
      - a i / (1 - p) ^ (Γ i).card * (1 - p) ^ (Γ i).card = 0 by field_simp; ring, zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> field_simp <;> ring

omit [DecidableEq U] in
/-- **Exact bias under the linear model.** The bias of Leung's estimator is minus the
interference mass from units whose clusters are not watched,
`−(1/n) ∑ᵢ ∑ⱼ B_ij 1[C(j) ∉ Γᵢ]`, for every `p`. With `Γᵢ = {C(i)}` this is M12's
`bias_linB` (see `expHat_singleton`). -/
theorem bias_expHat_linB (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (clus : U → C)
    (Γ : U → Finset C) (a : U → ℝ) (B : U → U → ℝ) :
    (design (C := C) p hp0.le hp1.le).E (expHat p clus Γ (linB a B)) - gate (linB a B)
      = -(1 / (Fintype.card U : ℝ)) * ∑ i, ∑ j, if clus j ∈ Γ i then 0 else B i j := by
  rw [E_expHat_linB p hp0 hp1 clus Γ a B, gate_linB, ← mul_sub, ← Finset.sum_sub_distrib,
    neg_mul, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

/-! ### Assumption 3 for linear and Cliff–Ord outcomes (Proposition 1) -/

/-- `linB` satisfies Leung's interference condition with the tail mass of `B`: if [two
assignments agree on a set of units `S`](hyp:hd), the outcome of `i` moves by at most
`∑_{j ∉ S} |B_ij|`. -/
theorem interference_linB (a : U → ℝ) (B : U → U → ℝ) (i : U) (S : Finset U)
    (d d' : U → Bool) (hd : ∀ j ∈ S, d j = d' j) :
    |linB a B i d - linB a B i d'| ≤ ∑ j, if j ∈ S then 0 else |B i j| := by
  unfold linB
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  by_cases hj : j ∈ S
  · rw [if_pos hj, hd j hj, sub_self, abs_zero]
  · rw [if_neg hj, ← mul_sub, abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    cases d j <;> cases d' j <;> norm_num

/-- The Cliff–Ord reduced form `Yᵢ(d) = ∑ⱼ Vᵢⱼ (α + β dⱼ + εⱼ)` (Leung, eq. (2)). -/
noncomputable def cliffOrd (V : U → U → ℝ) (α β : ℝ) (ε : U → ℝ) : U → (U → Bool) → ℝ :=
  fun i d => ∑ j, V i j * (α + β * (if d j then (1 : ℝ) else 0) + ε j)

omit [DecidableEq U] in
lemma cliffOrd_eq_linB (V : U → U → ℝ) (α β : ℝ) (ε : U → ℝ) :
    cliffOrd V α β ε = linB (fun i => ∑ j, V i j * (α + ε j)) (fun i j => β * V i j) := by
  funext i d
  simp only [cliffOrd, linB, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

omit [DecidableEq U] in
/-- **Proposition 1.** Under the Cliff–Ord model with [distances `ρ ≥ 0`](hyp:hρ), [an
exponent `γ ≥ 0`](hyp:hγ) and [a radius `s > 0`](hyp:hs), if [two assignments agree on every
unit within distance `s` of `i`](hyp:hd), then
`|Yᵢ(d) − Yᵢ(d')| ≤ s^(−γ) · |β| · ∑ⱼ |Vᵢⱼ| ρ(i,j)^γ`. When the weighted sum is bounded
uniformly (Leung's eq. (3)) and `γ > 2`, this is Assumption 3 with `ψ(s) ∝ s^(−γ)`. -/
theorem interference_cliffOrd (V : U → U → ℝ) (α β : ℝ) (ε : U → ℝ) (ρ : U → U → ℝ)
    (hρ : ∀ i j, 0 ≤ ρ i j) (γ : ℝ) (hγ : 0 ≤ γ) (s : ℝ) (hs : 0 < s) (i : U)
    (d d' : U → Bool) (hd : ∀ j, ρ i j ≤ s → d j = d' j) :
    |cliffOrd V α β ε i d - cliffOrd V α β ε i d'|
      ≤ s ^ (-γ) * |β| * ∑ j, |V i j| * ρ i j ^ γ := by
  classical
  rw [cliffOrd_eq_linB]
  refine (interference_linB _ _ i (Finset.univ.filter fun j => ρ i j ≤ s) d d'
    (fun j hj => hd j (Finset.mem_filter.mp hj).2)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with hj
  · have : 0 ≤ ρ i j ^ γ := Real.rpow_nonneg (hρ i j) γ
    positivity
  · have hlt : s < ρ i j := lt_of_not_ge fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hge : 1 ≤ s ^ (-γ) * ρ i j ^ γ := by
      rw [Real.rpow_neg hs.le, ← div_eq_inv_mul, ← Real.div_rpow (hρ i j) hs.le]
      exact Real.one_le_rpow ((one_le_div hs).mpr hlt.le) hγ
    rw [abs_mul]
    calc |β| * |V i j| = |β| * |V i j| * 1 := (mul_one _).symm
      _ ≤ |β| * |V i j| * (s ^ (-γ) * ρ i j ^ γ) :=
          mul_le_mul_of_nonneg_left hge (by positivity)
      _ = _ := by ring

/-- Leung's summability requirement `∑ s ψ(s) < ∞` holds for `ψ(s) = s^(−γ)` exactly when
`γ > 2` (Remark 1). -/
theorem summable_rate (γ : ℝ) (hγ : 2 < γ) :
    Summable (fun s : ℕ => (s : ℝ) * (s : ℝ) ^ (-γ)) := by
  have h := (Real.summable_nat_rpow (p := 1 - γ)).mpr (show 1 - γ < -1 by linarith)
  refine h.congr fun s => ?_
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp [Real.zero_rpow (by linarith : (1 - γ) ≠ 0), Real.zero_rpow (by linarith : -γ ≠ 0)]
  · have hs' : (0 : ℝ) < s := by exact_mod_cast hs
    rw [Real.rpow_sub hs', Real.rpow_one, Real.rpow_neg hs'.le, div_eq_mul_inv]

/-! ### The Theorem 2 construction and Assumption 3 -/

omit [Fintype U] in
/-- **A gated outcome violates Assumption 3 inside its gate.** Suppose `Yᵢ(d)` is
[`∏_{j∈G} dⱼ · L(d)`](hyp:hY) and [some gate unit `j₀` lies outside the agreement set
`S`](hyp:hj₀). Then any bound `b` on how much `Yᵢ` can move while `S` is fixed
[(hyp:hb)](hyp:hb) is at least `|L(1)|`. In the proof of Theorem 2 the gate is
`Q(i, rₙ/2)` and `L(1) = ∑ₜ |ψ'(t)|` does not depend on `n`, so as `rₙ → ∞` Assumption 3 would
need `ψ(s) ≥ L(1) > 0` for every `s`, contradicting `∑ s ψ(s) < ∞`
(`not_summable_of_const_le`). -/
theorem gate_interference_lower (G S : Finset U) (L : (U → Bool) → ℝ)
    (Y : (U → Bool) → ℝ)
    (hY : ∀ d, Y d = (∏ j ∈ G, (if d j then (1 : ℝ) else 0)) * L d)
    (j₀ : U) (hj₀G : j₀ ∈ G) (hj₀S : j₀ ∉ S) (b : ℝ)
    (hb : ∀ d d' : U → Bool, (∀ j ∈ S, d j = d' j) → |Y d - Y d'| ≤ b) :
    |L (fun _ => true)| ≤ b := by
  have h := hb (fun _ => true) (Function.update (fun _ => true) j₀ false) (fun j hj => by
    have : j ≠ j₀ := fun e => hj₀S (e ▸ hj)
    simp [Function.update_of_ne this])
  rw [hY, hY] at h
  have h0 : (∏ j ∈ G, (if Function.update (fun _ => true) j₀ false j then (1 : ℝ) else 0)) = 0 :=
    Finset.prod_eq_zero hj₀G (by simp)
  simpa [h0] using h

/-- If `ψ(s)` is bounded below by a positive constant at every integer radius,
`∑ s ψ(s)` diverges. -/
theorem not_summable_of_const_le (ψ : ℕ → ℝ) (c : ℝ) (hc : 0 < c) (h : ∀ s, c ≤ ψ s) :
    ¬ Summable (fun s : ℕ => (s : ℝ) * ψ s) := by
  intro hs
  have h1 : Summable (fun s : ℕ => (s : ℝ) * c) :=
    Summable.of_nonneg_of_le (fun s => by positivity)
      (fun s => mul_le_mul_of_nonneg_left (h s) (Nat.cast_nonneg s)) hs
  have h2 : Summable (fun s : ℕ => (s : ℝ)) := by
    simpa [mul_div_cancel_right₀ _ hc.ne'] using h1.div_const c
  exact not_tendsto_nhds_of_tendsto_atTop tendsto_natCast_atTop_atTop 0 h2.tendsto_atTop_zero

/-! ### Lemma B.1, step 1: covariance of distant summands (finite sample) -/

omit [Fintype C] in
/-- The assignment that follows `z` on [the clusters in `F`](hyp:F) and `z'` elsewhere. -/
def merge (F : Finset C) (z z' : C → Bool) : C → Bool := fun c => if c ∈ F then z c else z' c

/-- The [conditional expectation of `f` given the assignments of the clusters in
`F`](goal): integrate out the other clusters. Under the product design this is Leung's
`E[· | Fᵢ]`. -/
noncomputable def condAvg (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (F : Finset C)
    (f : (C → Bool) → ℝ) (z : C → Bool) : ℝ :=
  (design (C := C) p hp0 hp1).E (fun z' => f (merge F z z'))

/-- `condAvg F f` depends only on the clusters in `F`. -/
theorem condAvg_dep (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (F : Finset C) (f : (C → Bool) → ℝ)
    (z z'' : C → Bool) (h : ∀ c ∈ F, z c = z'' c) :
    condAvg p hp0 hp1 F f z = condAvg p hp0 hp1 F f z'' := by
  unfold condAvg
  congr 1
  funext z'
  congr 1
  funext c
  unfold merge
  split_ifs with hc
  · exact h c hc
  · rfl

/-- If [`f` moves by at most `e` while the clusters in `F` are held fixed](hyp:hf), then `f` is
within `e` of its conditional expectation given `F`, pointwise. -/
theorem abs_sub_condAvg_le (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (F : Finset C)
    (f : (C → Bool) → ℝ) (e : ℝ)
    (hf : ∀ z z' : C → Bool, (∀ c ∈ F, z c = z' c) → |f z - f z'| ≤ e) (z : C → Bool) :
    |f z - condAvg p hp0 hp1 F f z| ≤ e := by
  unfold condAvg
  rw [show f z - (design (C := C) p hp0 hp1).E (fun z' => f (merge F z z'))
      = (design (C := C) p hp0 hp1).E (fun z' => f z - f (merge F z z')) by
    rw [FiniteDesign.E_sub, FiniteDesign.E_const]]
  exact FiniteDesign.abs_E_le _ fun z' =>
    hf z (merge F z z') fun c hc => by simp [merge, hc]

theorem abs_condAvg_le (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (F : Finset C)
    (f : (C → Bool) → ℝ) (M : ℝ) (hM : ∀ z, |f z| ≤ M) (z : C → Bool) :
    |condAvg p hp0 hp1 F f z| ≤ M :=
  FiniteDesign.abs_E_le _ fun _ => hM _

/-- **Covariance of approximately independent summands.** If [`f` and `g` are within `e_f`,
`e_g` of functions of disjoint sets of clusters](hyp:hAB,hXf,hXg,hef,heg) bounded by `M_f`,
`M_g`, then `|Cov(f, g)| ≤ 2 (M_f e_g + e_f M_g + e_f e_g)`. This is the finite-sample core of
step 1 of Leung's Lemma B.1, with `L^∞` in place of `L²`. -/
theorem abs_Cov_le_of_approx (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f g Xf Xg : (C → Bool) → ℝ) (A B : Finset C) (hAB : Disjoint A B)
    (hXf : ∀ z z' : C → Bool, (∀ c ∈ A, z c = z' c) → Xf z = Xf z')
    (hXg : ∀ z z' : C → Bool, (∀ c ∈ B, z c = z' c) → Xg z = Xg z')
    (Mf Mg ef eg : ℝ) (hMf : ∀ z, |Xf z| ≤ Mf) (hMg : ∀ z, |Xg z| ≤ Mg)
    (hef : ∀ z, |f z - Xf z| ≤ ef) (heg : ∀ z, |g z - Xg z| ≤ eg) :
    |(design (C := C) p hp0 hp1).Cov f g| ≤ 2 * (Mf * eg + ef * Mg + ef * eg) := by
  set D := design (C := C) p hp0 hp1
  have hcov0 : D.Cov Xf Xg = 0 := by
    unfold D design clusterDesign bernoulliDesign
    exact FiniteDesign.Cov_prod_disjoint_zero _ A B hAB Xf Xg hXf hXg
  rw [FiniteDesign.Cov_eq] at hcov0 ⊢
  set η : ℝ := Mf * eg + ef * Mg + ef * eg
  have hef0 : 0 ≤ ef := (abs_nonneg _).trans (hef (fun _ => false))
  have heg0 : 0 ≤ eg := (abs_nonneg _).trans (heg (fun _ => false))
  have hMf0 : 0 ≤ Mf := (abs_nonneg _).trans (hMf (fun _ => false))
  have hMg0 : 0 ≤ Mg := (abs_nonneg _).trans (hMg (fun _ => false))
  -- pointwise: |f g − Xf Xg| ≤ η
  have hpt : ∀ z, |f z * g z - Xf z * Xg z| ≤ η := fun z => by
    have e1 : f z * g z - Xf z * Xg z = Xf z * (g z - Xg z) + (f z - Xf z) * Xg z
        + (f z - Xf z) * (g z - Xg z) := by ring
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
    rw [abs_mul, abs_mul, abs_mul]
    have := mul_le_mul (hMf z) (heg z) (abs_nonneg _) hMf0
    have := mul_le_mul (hef z) (hMg z) (abs_nonneg _) hef0
    have := mul_le_mul (hef z) (heg z) (abs_nonneg _) hef0
    linarith
  have hE1 : |D.E (fun z => f z * g z) - D.E (fun z => Xf z * Xg z)| ≤ η := by
    rw [← FiniteDesign.E_sub]; exact FiniteDesign.abs_E_le _ hpt
  -- |E f E g − E Xf E Xg| ≤ η
  have hEf : |D.E f - D.E Xf| ≤ ef := by
    rw [← FiniteDesign.E_sub]; exact FiniteDesign.abs_E_le _ hef
  have hEg : |D.E g - D.E Xg| ≤ eg := by
    rw [← FiniteDesign.E_sub]; exact FiniteDesign.abs_E_le _ heg
  have hBf : |D.E Xf| ≤ Mf := FiniteDesign.abs_E_le _ hMf
  have hBg : |D.E Xg| ≤ Mg := FiniteDesign.abs_E_le _ hMg
  have hE2 : |D.E f * D.E g - D.E Xf * D.E Xg| ≤ η := by
    have e1 : D.E f * D.E g - D.E Xf * D.E Xg = D.E Xf * (D.E g - D.E Xg)
        + (D.E f - D.E Xf) * D.E Xg + (D.E f - D.E Xf) * (D.E g - D.E Xg) := by ring
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
    rw [abs_mul, abs_mul, abs_mul]
    have := mul_le_mul hBf hEg (abs_nonneg _) hMf0
    have := mul_le_mul hEf hBg (abs_nonneg _) hef0
    have := mul_le_mul hEf hEg (abs_nonneg _) hef0
    linarith
  have : D.E (fun z => f z * g z) - D.E f * D.E g
      = (D.E (fun z => f z * g z) - D.E (fun z => Xf z * Xg z))
        - (D.E f * D.E g - D.E Xf * D.E Xg) := by linarith
  rw [this]
  exact (abs_sub _ _).trans (by linarith)

/-- The [summand of Leung's estimator for unit `i`](goal), `Zᵢ = (T₁ᵢ/p₁ᵢ − T₀ᵢ/p₀ᵢ) Yᵢ`. -/
noncomputable def expZ (p : ℝ) (clus : U → C) (Γ : U → Finset C) (μ : U → (U → Bool) → ℝ)
    (i : U) (z : C → Bool) : ℝ :=
  (T1 (Γ i) z / p ^ (Γ i).card - T0 (Γ i) z / (1 - p) ^ (Γ i).card) * μ i (lift clus z)

omit [DecidableEq U] [Fintype C] [DecidableEq C] in
/-- The exposure weight is at most `1/p^k + 1/(1−p)^k` in absolute value. -/
lemma abs_weight_le (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (S : Finset C) (z : C → Bool) :
    |T1 S z / p ^ S.card - T0 S z / (1 - p) ^ S.card|
      ≤ 1 / p ^ S.card + 1 / (1 - p) ^ S.card := by
  have hk1 : (0 : ℝ) < p ^ S.card := pow_pos hp0 _
  have hk0 : (0 : ℝ) < (1 - p) ^ S.card := pow_pos (by linarith) _
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_of_pos hk1]
    rcases T1_eq_one_or_zero S z with ⟨h, _⟩ | h <;> rw [h] <;> simp [hk1.le]
  · rw [abs_div, abs_of_pos hk0]
    rcases T0_eq_one_or_zero S z with ⟨h, _⟩ | h <;> rw [h] <;> simp [hk0.le]

omit [Fintype U] [DecidableEq U] in
/-- **Lemma B.1, step 1 (finite sample).** Let [units `i` and `j`](hyp:i,j) have [disjoint
conditioning sets of clusters](hyp:hF) `Fᵢ ⊇ Γᵢ` and `Fⱼ ⊇ Γⱼ` [(hyp:hΓi,hΓj)](hyp:hΓi,hΓj), and
suppose [each set covers every unit within the unit's interference radius](hyp:hSi,hSj) and
[the outcome moves by at most `ψ` when only other units change](hyp:hψi,hψj). With
[outcomes bounded by `Ymax`](hyp:hY) and exposure weight bounds `Wᵢ = 1/p^{kᵢ} + 1/(1−p)^{kᵢ}`,
`|Cov(Zᵢ, Zⱼ)| ≤ 2 (Mᵢ Wⱼψⱼ + Wᵢψᵢ Mⱼ + Wᵢψᵢ Wⱼψⱼ)` with `M = W · Ymax`.
In Leung's proof `Fᵢ` is the set of clusters within `max(t, κₙ)` (or `s/2 − rₙ`) of `i`. -/
theorem abs_Cov_expZ_le (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (clus : U → C)
    (Γ : U → Finset C) (μ : U → (U → Bool) → ℝ) (i j : U) (Fi Fj : Finset C)
    (hF : Disjoint Fi Fj) (hΓi : Γ i ⊆ Fi) (hΓj : Γ j ⊆ Fj)
    (Si Sj : Finset U) (hSi : ∀ k ∈ Si, clus k ∈ Fi) (hSj : ∀ k ∈ Sj, clus k ∈ Fj)
    (ψi ψj : ℝ)
    (hψi : ∀ d d' : U → Bool, (∀ k ∈ Si, d k = d' k) → |μ i d - μ i d'| ≤ ψi)
    (hψj : ∀ d d' : U → Bool, (∀ k ∈ Sj, d k = d' k) → |μ j d - μ j d'| ≤ ψj)
    (Ymax : ℝ) (hY : ∀ k d, |μ k d| ≤ Ymax) :
    let Wi := 1 / p ^ (Γ i).card + 1 / (1 - p) ^ (Γ i).card
    let Wj := 1 / p ^ (Γ j).card + 1 / (1 - p) ^ (Γ j).card
    |(design (C := C) p hp0.le hp1.le).Cov (expZ p clus Γ μ i) (expZ p clus Γ μ j)|
      ≤ 2 * (Wi * Ymax * (Wj * ψj) + Wi * ψi * (Wj * Ymax) + Wi * ψi * (Wj * ψj)) := by
  intro Wi Wj
  have hW0 : ∀ S : Finset C, 0 ≤ 1 / p ^ S.card + 1 / (1 - p) ^ S.card := fun S => by
    have : (0 : ℝ) < p ^ S.card := pow_pos hp0 _
    have : (0 : ℝ) < (1 - p) ^ S.card := pow_pos (by linarith) _
    positivity
  -- variation of Zₖ while its conditioning set is fixed
  have hvar : ∀ (k : U) (F : Finset C) (S : Finset U) (ψ : ℝ), Γ k ⊆ F →
      (∀ l ∈ S, clus l ∈ F) →
      (∀ d d' : U → Bool, (∀ l ∈ S, d l = d' l) → |μ k d - μ k d'| ≤ ψ) →
      ∀ z z' : C → Bool, (∀ c ∈ F, z c = z' c) →
        |expZ p clus Γ μ k z - expZ p clus Γ μ k z'|
          ≤ (1 / p ^ (Γ k).card + 1 / (1 - p) ^ (Γ k).card) * ψ := by
    intro k F S ψ hΓ hS hψ z z' hzz
    have hT1 : T1 (Γ k) z = T1 (Γ k) z' :=
      Finset.prod_congr rfl fun c hc => by rw [hzz c (hΓ hc)]
    have hT0 : T0 (Γ k) z = T0 (Γ k) z' :=
      Finset.prod_congr rfl fun c hc => by rw [hzz c (hΓ hc)]
    unfold expZ
    rw [hT1, hT0, ← mul_sub, abs_mul]
    exact mul_le_mul (abs_weight_le p hp0 hp1 _ z') (hψ _ _ fun l hl => hzz _ (hS l hl))
      (abs_nonneg _) (hW0 _)
  have hbound : ∀ (k : U) (z : C → Bool),
      |expZ p clus Γ μ k z| ≤ (1 / p ^ (Γ k).card + 1 / (1 - p) ^ (Γ k).card) * Ymax := by
    intro k z
    unfold expZ
    rw [abs_mul]
    exact mul_le_mul (abs_weight_le p hp0 hp1 _ z) (hY k _) (abs_nonneg _) (hW0 _)
  refine abs_Cov_le_of_approx p hp0.le hp1.le _ _
    (condAvg p hp0.le hp1.le Fi (expZ p clus Γ μ i))
    (condAvg p hp0.le hp1.le Fj (expZ p clus Γ μ j)) Fi Fj hF
    (condAvg_dep p hp0.le hp1.le Fi _) (condAvg_dep p hp0.le hp1.le Fj _)
    (Wi * Ymax) (Wj * Ymax) (Wi * ψi) (Wj * ψj)
    (abs_condAvg_le p hp0.le hp1.le Fi _ _ (hbound i))
    (abs_condAvg_le p hp0.le hp1.le Fj _ _ (hbound j))
    (abs_sub_condAvg_le p hp0.le hp1.le Fi _ _ (hvar i Fi Si ψi hΓi hSi hψi))
    (abs_sub_condAvg_le p hp0.le hp1.le Fj _ _ (hvar j Fj Sj ψj hΓj hSj hψj))

/-! ### Section 3.2: rate-optimal numbers of clusters -/

/-- **Worst-case decay (Section 3.2).** With `ψ(s) ≍ s^{−2}` the squared bias is of order
`(m/n)²` and the variance of order `1/m`. For [`n > 0`](hyp:hn) and [any number of clusters
`m > 0`](hyp:hm), the MSE proxy `(m/n)² + 1/m` is at least `3 (4n²)^{−1/3}`, attained at
`m* = (n²/2)^{1/3}`: the optimal design has `m ≍ n^{2/3}` clusters and RMSE `≍ n^{−1/3}`. -/
theorem worstCase_mse_lower (n m : ℝ) (hn : 0 < n) (hm : 0 < m) :
    3 * (4 * n ^ 2) ^ (-(1 / 3 : ℝ)) ≤ (m / n) ^ 2 + 1 / m := by
  -- AM–GM on `(m/n)², 1/(2m), 1/(2m)`.
  have hamgm := Real.geom_mean_le_arith_mean3_weighted (w₁ := 1 / 3) (w₂ := 1 / 3) (w₃ := 1 / 3)
    (p₁ := (m / n) ^ 2) (p₂ := 1 / (2 * m)) (p₃ := 1 / (2 * m)) (by norm_num) (by norm_num)
    (by norm_num) (by positivity) (by positivity) (by positivity) (by norm_num)
  have hprod : ((m / n) ^ 2) ^ (1 / 3 : ℝ) * (1 / (2 * m)) ^ (1 / 3 : ℝ)
      * (1 / (2 * m)) ^ (1 / 3 : ℝ) = (4 * n ^ 2) ^ (-(1 / 3 : ℝ)) := by
    rw [← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity),
      ← Real.inv_rpow (by positivity)]
    congr 1
    field_simp
    ring
  rw [hprod] at hamgm
  have : (1 / 3 : ℝ) * (m / n) ^ 2 + 1 / 3 * (1 / (2 * m)) + 1 / 3 * (1 / (2 * m))
      = ((m / n) ^ 2 + 1 / m) / 3 := by field_simp; ring
  rw [this] at hamgm
  linarith

/-- The worst-case bound is attained at `m* = (n²/2)^{1/3}`. -/
theorem worstCase_mse_attained (n : ℝ) (hn : 0 < n) :
    let m := (n ^ 2 / 2) ^ (1 / 3 : ℝ)
    (m / n) ^ 2 + 1 / m = 3 * (4 * n ^ 2) ^ (-(1 / 3 : ℝ)) := by
  intro m
  have hm : 0 < m := by positivity
  have hm3 : m ^ 3 = n ^ 2 / 2 := by
    rw [show m ^ 3 = m ^ (3 : ℝ) by norm_cast, ← Real.rpow_mul (by positivity)]; norm_num
  have hq : (4 * n ^ 2) ^ (-(1 / 3 : ℝ)) = 1 / (2 * m) := by
    rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity)]
    rw [show (4 * n ^ 2)⁻¹ = (1 / (2 * m)) ^ (3 : ℝ) by
      rw [show (1 / (2 * m)) ^ (3 : ℝ) = (1 / (2 * m)) ^ (3 : ℕ) by norm_cast, div_pow, mul_pow,
        hm3]; field_simp; ring]
    rw [← Real.rpow_mul (by positivity)]; norm_num
  rw [hq]
  have : (m / n) ^ 2 = 1 / (2 * m) := by
    field_simp
    nlinarith [hm3]
  rw [this]; field_simp; ring

/-- **The Viviano-type comparison.** Without neighborhood trimming (Horvitz–Thompson or
difference in means on `Dᵢ`), the bias on a grid is of order the cut share `bₙ ≍ 1/r = √(m/n)`,
so the MSE proxy is `a·m/n + b/m` for [positive constants](hyp:ha,hb). It is at least
`2√(ab/n)`, attained at `m* = √(bn/a)`: `m ≍ √n` clusters and RMSE `≍ n^{−1/4}`, against
Leung's `m ≍ n^{2/3}` and `n^{−1/3}`. -/
theorem untrimmed_mse_lower (n m a b : ℝ) (hn : 0 < n) (hm : 0 < m) (ha : 0 < a)
    (hb : 0 < b) : 2 * Real.sqrt (a * b / n) ≤ a * m / n + b / m := by
  have key : 0 ≤ (Real.sqrt (a * m / n) - Real.sqrt (b / m)) ^ 2 := sq_nonneg _
  have e1 : Real.sqrt (a * m / n) ^ 2 = a * m / n := Real.sq_sqrt (by positivity)
  have e2 : Real.sqrt (b / m) ^ 2 = b / m := Real.sq_sqrt (by positivity)
  have e3 : Real.sqrt (a * m / n) * Real.sqrt (b / m) = Real.sqrt (a * b / n) := by
    rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp
  nlinarith [e1, e2, e3]

theorem untrimmed_mse_attained (n a b : ℝ) (hn : 0 < n) (ha : 0 < a) (hb : 0 < b) :
    let m := Real.sqrt (b * n / a)
    a * m / n + b / m = 2 * Real.sqrt (a * b / n) := by
  intro m
  have hm : 0 < m := Real.sqrt_pos.mpr (by positivity)
  have hmsq : m ^ 2 = b * n / a := Real.sq_sqrt (by positivity)
  have hmsq' : a * m ^ 2 = b * n := by rw [hmsq]; field_simp
  have hs : Real.sqrt (a * b / n) = a * m / n := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    field_simp
    linarith [hmsq']
  rw [hs]
  field_simp
  linarith [hmsq']

/-! ### Tower property of `condAvg` -/

omit [Fintype C] in
lemma merge_merge_swap (F : Finset C) (z z' : C → Bool) :
    merge F (merge F z z') (merge F z' z) = z ∧ merge F (merge F z' z) (merge F z z') = z' := by
  constructor <;> funext c <;> by_cases hc : c ∈ F <;> simp [merge, hc]

/-- **Tower property.** `E[E[f | F]] = E[f]` under the cluster design: swapping the coordinates
outside `F` between two independent copies preserves the product weights. -/
theorem E_condAvg (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (F : Finset C) (f : (C → Bool) → ℝ) :
    (design (C := C) p hp0 hp1).E (condAvg p hp0 hp1 F f) = (design (C := C) p hp0 hp1).E f := by
  set D := design (C := C) p hp0 hp1
  -- the weight of the product design factors over coordinates
  have hw : ∀ z z' : C → Bool, D.p z * D.p z' = D.p (merge F z z') * D.p (merge F z' z) := by
    intro z z'
    simp only [D, design, clusterDesign, bernoulliDesign, prodDesign_p, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun c _ => ?_
    by_cases hc : c ∈ F <;> simp [merge, hc, mul_comm]
  unfold condAvg FiniteDesign.E
  simp only [Finset.mul_sum]
  -- ∑_z ∑_z' p z p z' f(merge z z') = ∑_z ∑_z' p z p z' f z
  rw [Finset.sum_comm]
  have hbij : ∑ z' : C → Bool, ∑ z : C → Bool, D.p z * (D.p z' * f (merge F z z'))
      = ∑ z' : C → Bool, ∑ z : C → Bool, D.p z * (D.p z' * f z) := by
    rw [← Finset.sum_product', ← Finset.sum_product']
    refine Finset.sum_bij' (fun w _ => (merge F w.1 w.2, merge F w.2 w.1))
      (fun w _ => (merge F w.1 w.2, merge F w.2 w.1)) (by simp) (by simp)
      (fun w _ => Prod.ext (merge_merge_swap F w.1 w.2).1 (merge_merge_swap F w.1 w.2).2)
      (fun w _ => Prod.ext (merge_merge_swap F w.1 w.2).1 (merge_merge_swap F w.1 w.2).2)
      (fun w _ => ?_)
    obtain ⟨z', z⟩ := w
    simp only
    rw [← mul_assoc, ← mul_assoc, hw z z']
  rw [hbij, Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  calc ∑ x, D.p z * (D.p x * f z) = (∑ x, D.p x) * (D.p z * f z) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ => by ring
    _ = D.p z * f z := by rw [D.p_sum, one_mul]

end ExperimentLib
