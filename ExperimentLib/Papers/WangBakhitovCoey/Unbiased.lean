/-
Wang, Bakhitov & Coey (arXiv:2410.09267v2), §4.2–§4.3 and Appendix B: the anchor estimator and
its unbiasedness.

* `cov_sum_mul_ind_eq` (**Lemma 1**, stated for any design whose treatment indicators have mean `p`
  and are pairwise uncorrelated, weaker than the paper's pairwise independence):
  `Cov(∑_r s_r(T_r)T_r, ∑_r v_r(T_r)T_r) = p(1 − p) ∑_r s_r(1)v_r(1)`.
* `cov_x_zU`, `cov_x_zU_anchor` (the hand check of §4.3): under `r`-driven edges and Bernoulli(`p`),
  `Cov(x_a, z_a^u) = p(1 − p) ∑_r w_ar u_ar E_ar(𝟏)`, which is `p(1 − p) ∑_r w_ar u_ar` when
  `u` is supported on the anchor graph.
* `E_betaHat` (**eq. (2)**): for any design, `β̂_a^u` is unbiased for `β_a` once
  `Cov(x_a, z_a^u) ≠ 0`. `E_WHat` (**eq. (3)**): under `r`-driven edges the AIPW `𝒲̂_a(𝟏)^c` is
  unbiased for `𝒲_a(𝟏)` for every `c`.
* `E_y_zeta_WHat`: the key product identity `E[y_a (z_a − E z_a) 𝒲̂_a] = β_a Cov(x_a, z_a)
  𝒲_a(𝟏)`. The instrument reads only `V_a = {r : u_ar ≠ 0}`, and `𝒲̂_a` reads only `V_aᶜ`, because
  every `V_a` term of `𝒲̂_a` is the constant `w_ar`. The product of the two factors is therefore
  unbiased without sample splitting.
* `cov_WHat_betaHat_eq_zero` (**Lemma 2**): `Cov(𝒲̂_a, β̂_a) = 0` under (a)–(d) alone.
* `E_muHat_eq` (**Theorem 1, corrected**): `E μ̂ = μ` under (a)–(d) and `∑_r w_ar u_ar ≠ 0`, with
  the footnote's weaker anchor condition `E_ar(𝟏) = 1` on `G`. `muHat_undefined_counterexample`:
  under the printed (a)–(f) (and Theorem 2's extra (a)–(c)), `Cov(x_a, z_a^u) = 0`, so `β̂` is
  undefined (and with Lean's `x/0 = 0`, `E μ̂ = 0 ≠ 1 = μ`).
  `sumWU_pos`: positive `w` on `V_a`, `u ≥ 0` and `V_a ≠ ∅` give `∑_r w_ar u_ar > 0`.
* `E_muHatUni_eq_tte` (**Corollary 1**, the unipartite case, with the same correction).
-/
module

public import ExperimentLib.Statistics.DesignBased.Designs
public import ExperimentLib.Papers.WangBakhitovCoey.Setting
public import Causalean.Experimentation.DesignBased.Designs.Bernoulli
public import Causalean.Experimentation.DesignBased.ProductBlock

@[expose] public section

set_option linter.unusedSectionVars false

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib
namespace WangBakhitovCoey

open Bipartite (ind ind_true ind_false)

variable {A R : Type*} [Fintype A] [Fintype R] [DecidableEq R]

/-! ### Lemma 1 -/

lemma ind_sq (b : Bool) : ind b * ind b = ind b := by cases b <;> simp

lemma mul_ind_eq_true (s : Bool → ℝ) (b : Bool) : s b * ind b = s true * ind b := by
  cases b <;> simp

/-- **Lemma 1.** For [any design](hyp:D) whose [treatment indicators have mean `p`](hyp:hE) and
are [pairwise uncorrelated](hyp:hC), and [any functions `s_r`, `v_r` of `T_r`](hyp:s,v),
[`Cov(∑_r s_r(T_r)T_r, ∑_r v_r(T_r)T_r) = p(1 − p) ∑_r s_r(1)v_r(1)`](goal). -/
theorem cov_sum_mul_ind_eq (D : FiniteDesign (R → Bool)) (p : ℝ)
    (hE : ∀ r, D.E (fun z => ind (z r)) = p)
    (hC : ∀ r r', r ≠ r' → D.Cov (fun z => ind (z r)) (fun z => ind (z r')) = 0)
    (s v : R → Bool → ℝ) :
    D.Cov (fun z => ∑ r, s r (z r) * ind (z r)) (fun z => ∑ r, v r (z r) * ind (z r))
      = p * (1 - p) * ∑ r, s r true * v r true := by
  rw [D.Cov_congr (X' := fun z => ∑ r, s r true * ind (z r))
      (Y' := fun z => ∑ r, v r true * ind (z r))
      (fun z => Finset.sum_congr rfl fun r _ => mul_ind_eq_true _ _)
      (fun z => Finset.sum_congr rfl fun r _ => mul_ind_eq_true _ _)]
  rw [D.Cov_sum_left]
  have hvar : ∀ r, D.Cov (fun z => ind (z r)) (fun z => ind (z r)) = p * (1 - p) := by
    intro r
    rw [D.Cov_eq, D.E_congr (fun z => ind_sq (z r)), hE]
    ring
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [D.Cov_const_mul_left, D.Cov_sum_right]
  rw [Finset.sum_eq_single r]
  · rw [D.Cov_const_mul_right, hvar]; ring
  · intro r' _ hr'
    rw [D.Cov_const_mul_right, hC r r' (Ne.symm hr'), mul_zero]
  · intro h; exact absurd (Finset.mem_univ r) h

/-! ### The Bernoulli design -/

/-- The [Bernoulli(`p`) design on the randomization units](goal). -/
noncomputable abbrev bern (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : FiniteDesign (R → Bool) :=
  Statistics.DesignBased.bernUniform R p h0 h1

lemma bern_E_ind {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (r : R) :
    (bern p h0 h1).E (fun z => ind (z r)) = p :=
  bernoulliDesign_E_treat (fun _ : R => p) (fun _ => h0) (fun _ => h1) r

lemma bern_Cov_ind {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {r r' : R} (h : r ≠ r') :
    (bern p h0 h1).Cov (fun z => ind (z r)) (fun z => ind (z r')) = 0 :=
  bernoulliDesign_Cov_treatInd (fun _ : R => p) (fun _ => h0) (fun _ => h1) h

/-- Functions of a block and of its complement factor under Bernoulli(`p`). -/
lemma bern_E_block {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (B : Finset R) (f g : (R → Bool) → ℝ)
    (hf : ∀ z z' : R → Bool, (∀ r ∈ B, z r = z' r) → f z = f z')
    (hg : ∀ z z' : R → Bool, (∀ r ∉ B, z r = z' r) → g z = g z') :
    (bern p h0 h1).E (fun z => f z * g z) = (bern p h0 h1).E f * (bern p h0 h1).E g :=
  FiniteDesign.E_prod_block_mul (fun _ : R => coinDesign p h0 h1) B f g hf hg

/-! ### Estimators -/

/-- The [instrument](goal) `z_a^u = ∑_r u_ar T_r`. -/
def zU (u : A → R → ℝ) (a : A) (z : R → Bool) : ℝ := ∑ r, u a r * ind (z r)

/-- The [slope estimator](goal) `β̂_a^u = y_a (z_a^u − E z_a^u)/Cov(x_a, z_a^u)` (eq. (2)) for
[observed outcomes `Y`](hyp:Y) under [the design `D`](hyp:D). -/
noncomputable def betaHat (D : FiniteDesign (R → Bool)) (E : A → R → (R → Bool) → Bool)
    (w u : A → R → ℝ) (Y : A → (R → Bool) → ℝ) (a : A) (z : R → Bool) : ℝ :=
  Y a z * (zU u a z - D.E (zU u a)) / D.Cov (xExp E w a) (zU u a)

/-- The [AIPW roll-out degree](goal)
`𝒲̂_a(𝟏)^c = ∑_r [T_r w_ar (e_ar − c_ar)/p + w_ar c_ar]` (eq. (3)). -/
noncomputable def WHat (p : ℝ) (E : A → R → (R → Bool) → Bool) (w c : A → R → ℝ) (a : A)
    (z : R → Bool) : ℝ :=
  ∑ r, (ind (z r) * w a r * (ind (E a r z) - c a r) / p + w a r * c a r)

/-- The [anchor estimator](goal) `μ̂^{u,c} = n_a⁻¹ ∑_a β̂_a^u 𝒲̂_a(𝟏)^c` (eq. (4)). -/
noncomputable def muHat (D : FiniteDesign (R → Bool)) (p : ℝ) (E : A → R → (R → Bool) → Bool)
    (w u c : A → R → ℝ) (Y : A → (R → Bool) → ℝ) (z : R → Bool) : ℝ :=
  (1 / (Fintype.card A : ℝ)) * ∑ a, betaHat D E w u Y a z * WHat p E w c a z

/-- Theorem 1 (d): [`c_ar = 𝟙((a, r) ∈ G)`](goal). -/
def cAnchor (G : A → R → Bool) (a : A) (r : R) : ℝ := ind (G a r)

/-! ### `r`-driven edges -/

omit [Fintype A] [Fintype R] [DecidableEq R] in
/-- Under [`r`-driven edges](hyp:hRD), [`T_r e_ar(T) = T_r E_ar(𝟏)`](goal). -/
lemma ind_mul_ind_rd {E : A → R → (R → Bool) → Bool} (hRD : RDriven E) (a : A) (r : R)
    (z : R → Bool) : ind (z r) * ind (E a r z) = ind (z r) * ind (E a r one) := by
  cases h : z r
  · simp
  · rw [hRD a r z one (by rw [h]; rfl)]

omit [Fintype A] [DecidableEq R] in
lemma xExp_rd {E : A → R → (R → Bool) → Bool} (hRD : RDriven E) (w : A → R → ℝ) (a : A)
    (z : R → Bool) : xExp E w a z = ∑ r, (w a r * ind (E a r one)) * ind (z r) := by
  unfold xExp
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [ind_mul_ind_rd hRD]; ring

omit [Fintype A] in
/-- The hand check of §4.3: under [`r`-driven edges](hyp:hRD) and Bernoulli(`p`),
[`Cov(x_a, z_a^u) = p(1 − p) ∑_r w_ar u_ar E_ar(𝟏)`](goal). -/
theorem cov_x_zU {E : A → R → (R → Bool) → Bool} (hRD : RDriven E) {p : ℝ} (h0 : 0 ≤ p)
    (h1 : p ≤ 1) (w u : A → R → ℝ) (a : A) :
    (bern p h0 h1).Cov (xExp E w a) (zU u a)
      = p * (1 - p) * ∑ r, w a r * u a r * ind (E a r one) := by
  have h := cov_sum_mul_ind_eq (bern p h0 h1) p (bern_E_ind h0 h1)
    (fun r r' h => bern_Cov_ind h0 h1 h) (fun r _ => w a r * ind (E a r one)) (fun r _ => u a r)
  have hc : (bern p h0 h1).Cov (xExp E w a) (zU u a) = (bern p h0 h1).Cov
      (fun z => ∑ r, (w a r * ind (E a r one)) * ind (z r)) (fun z => ∑ r, u a r * ind (z r)) :=
    (bern p h0 h1).Cov_congr (xExp_rd hRD w a) (fun _ => rfl)
  rw [hc, h]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

/-- With [`u` supported on an anchor graph](hyp:hu,hG), [`Cov(x_a, z_a^u) = p(1 − p) ∑_r w_ar
u_ar`](goal). -/
theorem cov_x_zU_anchor {E : A → R → (R → Bool) → Bool} (hRD : RDriven E) {G : A → R → Bool}
    (hG : AnchorAtOne E G) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (w u : A → R → ℝ)
    (hu : ∀ a r, u a r ≠ 0 → G a r = true) (a : A) :
    (bern p h0 h1).Cov (xExp E w a) (zU u a) = p * (1 - p) * ∑ r, w a r * u a r := by
  rw [cov_x_zU hRD h0 h1]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases h : u a r = 0
  · simp [h]
  · rw [hG a r (hu a r h)]; simp

/-! ### Eq. (2) and eq. (3) -/

omit [Fintype A] in
lemma E_zeta (D : FiniteDesign (R → Bool)) (u : A → R → ℝ) (a : A) :
    D.E (fun z => zU u a z - D.E (zU u a)) = 0 := by
  rw [D.E_sub, D.E_const, sub_self]

omit [Fintype A] in
/-- **Eq. (2).** Under [any design](hyp:D) and the linear model, [`E[y_a (z_a − E z_a)] =
β_a Cov(x_a, z_a)`](goal). -/
theorem E_y_zeta (D : FiniteDesign (R → Bool)) (E : A → R → (R → Bool) → Bool)
    (w u : A → R → ℝ) (α β : A → ℝ) (a : A) :
    D.E (fun z => yLin E w α β a z * (zU u a z - D.E (zU u a)))
      = β a * D.Cov (xExp E w a) (zU u a) := by
  have h1 : (fun z => yLin E w α β a z * (zU u a z - D.E (zU u a)))
      = fun z => α a * (zU u a z - D.E (zU u a))
        + β a * (xExp E w a z * (zU u a z - D.E (zU u a))) := by
    funext z; unfold yLin; ring
  rw [h1, D.E_add, D.E_const_mul, D.E_const_mul, E_zeta, D.Cov_eq]
  have h2 : D.E (fun z => xExp E w a z * (zU u a z - D.E (zU u a)))
      = D.E (fun z => xExp E w a z * zU u a z) - D.E (xExp E w a) * D.E (zU u a) := by
    rw [← D.E_mul_const, ← D.E_sub]
    exact D.E_congr fun z => by ring
  rw [h2]; ring

omit [Fintype A] in
/-- **Eq. (2).** Under [any design](hyp:D) and the linear model, if [`Cov(x_a, z_a^u) ≠
0`](hyp:hC) then [`E β̂_a^u = β_a`](goal). -/
theorem E_betaHat (D : FiniteDesign (R → Bool)) (E : A → R → (R → Bool) → Bool)
    (w u : A → R → ℝ) (α β : A → ℝ) (a : A) (hC : D.Cov (xExp E w a) (zU u a) ≠ 0) :
    D.E (betaHat D E w u (yLin E w α β) a) = β a := by
  unfold betaHat
  simp only [div_eq_mul_inv]
  rw [D.E_mul_const, E_y_zeta, mul_assoc, mul_inv_cancel₀ hC, mul_one]

omit [Fintype A] in
/-- **Eq. (3).** Under [`r`-driven edges](hyp:hRD) and Bernoulli(`p`) with [`p > 0`](hyp:hp),
[`E 𝒲̂_a(𝟏)^c = 𝒲_a(𝟏)`](goal) for [every `c`](hyp:c). -/
theorem E_WHat {E : A → R → (R → Bool) → Bool} (hRD : RDriven E) {p : ℝ} (hp : 0 < p)
    (h1 : p ≤ 1) (w c : A → R → ℝ) (a : A) :
    (bern p hp.le h1).E (WHat p E w c a) = W1 E w a := by
  unfold WHat W1
  rw [FiniteDesign.E_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have : (fun z : R → Bool => ind (z r) * w a r * (ind (E a r z) - c a r) / p + w a r * c a r)
      = fun z => ((w a r * (ind (E a r one) - c a r)) / p) * ind (z r) + w a r * c a r := by
    funext z
    have h := ind_mul_ind_rd hRD a r z
    field_simp
    linear_combination w a r * h
  rw [this, FiniteDesign.E_add, FiniteDesign.E_const_mul, bern_E_ind, FiniteDesign.E_const]
  field_simp
  ring

/-! ### The product identity -/

/-- The [support `V_a = {r : u_ar ≠ 0}` of the instrument](goal). -/
noncomputable def Vset (u : A → R → ℝ) (a : A) : Finset R := by
  classical exact univ.filter fun r => u a r ≠ 0

omit [Fintype A] [DecidableEq R] in
lemma mem_Vset {u : A → R → ℝ} {a : A} {r : R} : r ∈ Vset u a ↔ u a r ≠ 0 := by
  classical
  unfold Vset
  simp

omit [Fintype A] [DecidableEq R] in
lemma zU_reads (u : A → R → ℝ) (a : A) (z z' : R → Bool)
    (h : ∀ r ∈ Vset u a, z r = z' r) : zU u a z = zU u a z' := by
  unfold zU
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hr : u a r = 0
  · simp [hr]
  · rw [h r (mem_Vset.2 hr)]

omit [Fintype A] in
/-- Under (a), (c), (d) and the anchor condition, [every `V_a` term of `𝒲̂_a` is the constant
`w_ar`, so `𝒲̂_a` reads only `V_aᶜ`](goal). -/
lemma WHat_reads {E : A → R → (R → Bool) → Bool} (hRD : RDriven E) {G : A → R → Bool}
    (hG : AnchorAtOne E G) (u : A → R → ℝ) (hu : ∀ a r, u a r ≠ 0 → G a r = true) (p : ℝ)
    (w : A → R → ℝ) (a : A) (z z' : R → Bool) (h : ∀ r ∉ Vset u a, z r = z' r) :
    WHat p E w (cAnchor G) a z = WHat p E w (cAnchor G) a z' := by
  unfold WHat
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hr : r ∈ Vset u a
  · have hGr : G a r = true := hu a r (mem_Vset.1 hr)
    have hE1 : E a r one = true := hG a r hGr
    have key : ∀ y : R → Bool, ind (y r) * w a r * (ind (E a r y) - cAnchor G a r) = 0 := by
      intro y
      have := ind_mul_ind_rd hRD a r y
      rw [hE1] at this
      simp only [cAnchor, hGr, ind_true] at this ⊢
      linear_combination w a r * this
    rw [key z, key z']
  · have hz := h r hr
    rw [hz, hRD a r z z' hz]

omit [Fintype A] in
/-- **The product identity.** Under (a)–(d), Bernoulli(`p`) with `0 < p`, and the anchor
condition, for [any extra outcome term `h` reading only `V_aᶜ`](hyp:hh),
[`E[(y_a + h)(z_a − E z_a) 𝒲̂_a] = β_a Cov(x_a, z_a) 𝒲_a(𝟏)`](goal). -/
theorem E_y_zeta_WHat {E : A → R → (R → Bool) → Bool} (hRD : RDriven E) {G : A → R → Bool}
    (hG : AnchorAtOne E G) {p : ℝ} (hp : 0 < p) (h1 : p ≤ 1) (w u : A → R → ℝ)
    (hu : ∀ a r, u a r ≠ 0 → G a r = true) (α β : A → ℝ) (a : A) (h : (R → Bool) → ℝ)
    (hh : ∀ z z' : R → Bool, (∀ r ∉ Vset u a, z r = z' r) → h z = h z') :
    (bern p hp.le h1).E (fun z => (yLin E w α β a z + h z) *
        (zU u a z - (bern p hp.le h1).E (zU u a)) * WHat p E w (cAnchor G) a z)
      = β a * (bern p hp.le h1).Cov (xExp E w a) (zU u a) * W1 E w a := by
  classical
  set D := bern (R := R) p hp.le h1
  set V := Vset u a
  set ζ : (R → Bool) → ℝ := fun z => zU u a z - D.E (zU u a) with hζ
  set Wh : (R → Bool) → ℝ := WHat p E w (cAnchor G) a
  set xB : (R → Bool) → ℝ := fun z => ∑ r ∈ V, (w a r * ind (E a r one)) * ind (z r)
  set xC : (R → Bool) → ℝ := fun z => ∑ r ∈ univ.filter (fun r => r ∉ V),
    (w a r * ind (E a r one)) * ind (z r)
  have hx : ∀ z, xExp E w a z = xB z + xC z := by
    intro z
    rw [xExp_rd hRD]
    have := Finset.sum_filter_add_sum_filter_not univ (fun r => r ∈ V)
      (fun r => (w a r * ind (E a r one)) * ind (z r))
    rw [← this, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hζB : ∀ z z' : R → Bool, (∀ r ∈ V, z r = z' r) → ζ z = ζ z' := by
    intro z z' hz; simp only [hζ, zU_reads u a z z' hz]
  have hxB : ∀ z z' : R → Bool, (∀ r ∈ V, z r = z' r) → xB z = xB z' := by
    intro z z' hz
    exact Finset.sum_congr rfl fun r hr => by rw [hz r hr]
  have hxC : ∀ z z' : R → Bool, (∀ r ∉ V, z r = z' r) → xC z = xC z' := by
    intro z z' hz
    exact Finset.sum_congr rfl fun r hr => by rw [hz r (Finset.mem_filter.1 hr).2]
  have hW : ∀ z z' : R → Bool, (∀ r ∉ V, z r = z' r) → Wh z = Wh z' :=
    WHat_reads hRD hG u hu p w a
  have hEζ : D.E ζ = 0 := E_zeta D u a
  -- split the integrand
  have hsplit : (fun z => (yLin E w α β a z + h z) * ζ z * Wh z)
      = fun z => ((α a + β a * xB z) * ζ z) * Wh z + ζ z * ((β a * xC z + h z) * Wh z) := by
    funext z; unfold yLin; rw [hx]; ring
  have hF : ∀ z z' : R → Bool, (∀ r ∈ V, z r = z' r) →
      (α a + β a * xB z) * ζ z = (α a + β a * xB z') * ζ z' := by
    intro z z' hz; rw [hxB z z' hz, hζB z z' hz]
  have hH : ∀ z z' : R → Bool, (∀ r ∉ V, z r = z' r) →
      (β a * xC z + h z) * Wh z = (β a * xC z' + h z') * Wh z' := by
    intro z z' hz; rw [hxC z z' hz, hh z z' hz, hW z z' hz]
  change D.E (fun z => (yLin E w α β a z + h z) * ζ z * Wh z) = _
  rw [hsplit, FiniteDesign.E_add, bern_E_block hp.le h1 V _ _ hF hW,
    bern_E_block hp.le h1 V _ _ hζB hH, hEζ, zero_mul, add_zero,
    E_WHat hRD hp h1 w (cAnchor G) a]
  -- `E[(α + β xB) ζ] = β Cov(x, z)`
  have hcov : D.Cov (xExp E w a) (zU u a) = D.E (fun z => xB z * ζ z) := by
    rw [D.Cov_eq]
    have e1 : D.E (fun z => xExp E w a z * zU u a z) - D.E (xExp E w a) * D.E (zU u a)
        = D.E (fun z => xExp E w a z * ζ z) := by
      rw [← D.E_mul_const, ← D.E_sub]; exact D.E_congr fun z => by simp only [hζ]; ring
    rw [e1, D.E_congr (fun z => (by rw [hx]; ring :
        xExp E w a z * ζ z = xB z * ζ z + xC z * ζ z)), D.E_add,
      D.E_congr (fun z => mul_comm (xC z) (ζ z)), bern_E_block hp.le h1 V _ _ hζB hxC, hEζ,
      zero_mul, add_zero]
  rw [hcov, D.E_congr (fun z => by ring :
      ∀ z, (α a + β a * xB z) * ζ z = α a * ζ z + β a * (xB z * ζ z)),
    D.E_add, D.E_const_mul, D.E_const_mul, hEζ]
  ring

/-! ### Lemma 2 and Theorem 1 -/

/-- **Lemma 2.** Under (a) `r`-driven edges, (b) Bernoulli(`p`), (c) `u` supported on `G`,
(d) `c = 𝟙_G`, and the anchor condition, [`Cov(𝒲̂_a(𝟏)^c, β̂_a^u) = 0`](goal). Neither (e) nor
(f) is needed. -/
theorem cov_WHat_betaHat_eq_zero {E : A → R → (R → Bool) → Bool} (hRD : RDriven E)
    {G : A → R → Bool} (hG : AnchorAtOne E G) {p : ℝ} (hp : 0 < p) (h1 : p ≤ 1) (w u : A → R → ℝ)
    (hu : ∀ a r, u a r ≠ 0 → G a r = true) (α β : A → ℝ) (a : A) :
    (bern p hp.le h1).Cov (WHat p E w (cAnchor G) a)
      (betaHat (bern p hp.le h1) E w u (yLin E w α β) a) = 0 := by
  set D := bern (R := R) p hp.le h1
  set k := D.Cov (xExp E w a) (zU u a)
  have hfun : betaHat D E w u (yLin E w α β) a
      = fun z => k⁻¹ * (yLin E w α β a z * (zU u a z - D.E (zU u a))) := by
    funext z; unfold betaHat; rw [div_eq_mul_inv]; ring
  rw [hfun, D.Cov_const_mul_right, D.Cov_eq]
  have hkey := E_y_zeta_WHat hRD hG hp h1 w u hu α β a (fun _ => 0) (fun _ _ _ => rfl)
  simp only [add_zero] at hkey
  rw [D.E_congr (fun z => by ring :
      ∀ z, WHat p E w (cAnchor G) a z * (yLin E w α β a z * (zU u a z - D.E (zU u a)))
        = yLin E w α β a z * (zU u a z - D.E (zU u a)) * WHat p E w (cAnchor G) a z),
    hkey, E_y_zeta, E_WHat hRD hp h1]
  ring

/-- **Theorem 1, corrected.** Under (a) [`r`-driven edges](hyp:hRD), (b) Bernoulli(`p`) with
[`0 < p < 1`](hyp:hp,hp1), (c) [`u` supported on `G`](hyp:hu), (d) `c = 𝟙_G`, [the anchor
condition `E_ar(𝟏) = 1` on `G`](hyp:hG) (the footnote's relaxation), and [`∑_r w_ar u_ar ≠ 0` for
every `a`](hyp:hU) in place of (e)–(f), [`E μ̂^{u,c} = n_a⁻¹ ∑_a 𝒲_a(𝟏) β_a`](goal), the TTE of
eq. (1). -/
theorem E_muHat_eq {E : A → R → (R → Bool) → Bool} (hRD : RDriven E) {G : A → R → Bool}
    (hG : AnchorAtOne E G) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (w u : A → R → ℝ)
    (hu : ∀ a r, u a r ≠ 0 → G a r = true) (hU : ∀ a, ∑ r, w a r * u a r ≠ 0) (α β : A → ℝ) :
    (bern p hp.le hp1.le).E (muHat (bern p hp.le hp1.le) p E w u (cAnchor G) (yLin E w α β))
      = (1 / (Fintype.card A : ℝ)) * ∑ a, W1 E w a * β a := by
  set D := bern (R := R) p hp.le hp1.le
  unfold muHat
  rw [D.E_const_mul, FiniteDesign.E_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  have hk : D.Cov (xExp E w a) (zU u a) ≠ 0 := by
    rw [cov_x_zU_anchor hRD hG hp.le hp1.le w u hu a]
    exact mul_ne_zero (mul_ne_zero hp.ne' (sub_ne_zero.2 hp1.ne')) (hU a)
  have hkey := E_y_zeta_WHat hRD hG hp hp1.le w u hu α β a (fun _ => 0) (fun _ _ _ => rfl)
  simp only [add_zero] at hkey
  unfold betaHat
  rw [D.E_congr (fun z => by rw [div_eq_mul_inv]; ring :
      ∀ z, yLin E w α β a z * (zU u a z - D.E (zU u a)) / D.Cov (xExp E w a) (zU u a)
          * WHat p E w (cAnchor G) a z
        = (yLin E w α β a z * (zU u a z - D.E (zU u a)) * WHat p E w (cAnchor G) a z)
          * (D.Cov (xExp E w a) (zU u a))⁻¹),
    D.E_mul_const, hkey]
  field_simp
  rw [mul_right_comm]

/-- Theorem 1 with [the anchor subgraph of Definition 3](hyp:hG) (the printed hypothesis). -/
theorem E_muHat_eq_tte_of_isAnchor {E : A → R → (R → Bool) → Bool} (hRD : RDriven E)
    {G : A → R → Bool} (hG : IsAnchor E G) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (w u : A → R → ℝ)
    (hu : ∀ a r, u a r ≠ 0 → G a r = true) (hU : ∀ a, ∑ r, w a r * u a r ≠ 0) (α β : A → ℝ) :
    (bern p hp.le hp1.le).E (muHat (bern p hp.le hp1.le) p E w u (cAnchor G) (yLin E w α β))
      = tte (yLin E w α β) := by
  rw [E_muHat_eq hRD hG.atOne hp hp1 w u hu hU α β, tte_linear]

omit [Fintype A] [DecidableEq R] in
/-- A sufficient condition for `∑_r w_ar u_ar ≠ 0`: [`u ≥ 0`](hyp:hu0), [`w > 0` on
`V_a`](hyp:hw) and [`V_a ≠ ∅`](hyp:hV) give [`∑_r w_ar u_ar > 0`](goal). -/
theorem sumWU_pos (w u : A → R → ℝ) (a : A) (hu0 : ∀ r, 0 ≤ u a r)
    (hw : ∀ r, u a r ≠ 0 → 0 < w a r) (hV : ∃ r, u a r ≠ 0) : 0 < ∑ r, w a r * u a r := by
  obtain ⟨r₀, hr₀⟩ := hV
  refine Finset.sum_pos' (fun r _ => ?_) ⟨r₀, Finset.mem_univ _, ?_⟩
  · by_cases h : u a r = 0
    · simp [h]
    · exact (mul_pos (hw r h) (lt_of_le_of_ne (hu0 r) (Ne.symm h))).le
  · exact mul_pos (hw r₀ hr₀) (lt_of_le_of_ne (hu0 r₀) (Ne.symm hr₀))

/-! ### The counterexample to Theorem 1 as printed -/

namespace Thm1CE

/-- Every edge exists under every assignment (so `G = 𝒜 × 𝓡` is an anchor graph). -/
def E : Unit → Fin 3 → (Fin 3 → Bool) → Bool := fun _ _ _ => true
/-- The anchor graph: everything. -/
def G : Unit → Fin 3 → Bool := fun _ _ => true
/-- Weights `w = (1, −1, 1)`, all nonzero, `|w| = 3/|𝓡_a|`. -/
def w : Unit → Fin 3 → ℝ := fun _ r => if r = 1 then -1 else 1
/-- Instrument weights `u = (1, 1, 0)`, nonnegative, supported on `G`. -/
def u : Unit → Fin 3 → ℝ := fun _ r => if r = 2 then 0 else 1

lemma rDriven : RDriven E := fun _ _ _ _ _ => rfl
lemma anchor : IsAnchor E G := fun _ _ _ _ => rfl

/-- **Theorem 1 as printed fails.** [The edges are `r`-driven and `G` is an anchor graph, `u` is
supported on `G` with `|V_a| = 2 > 0` and `u ≥ 0`, `w ≠ 0` on `G` with `|w_ar| = 3/|𝓡_a|`, and
yet `Cov(x_a, z_a^u) = 0` under Bernoulli(1/2), so `β̂_a^u` is undefined. With Lean's `x/0 = 0`
the estimator is identically `0`, while the TTE is `1`](goal). -/
theorem muHat_undefined_counterexample :
    RDriven E ∧ IsAnchor E G ∧ (∀ a r, u a r ≠ 0 → G a r = true) ∧ (∀ a r, G a r = true → w a r ≠ 0)
      ∧ (∀ a, ∃ r, u a r ≠ 0) ∧ (∀ a r, 0 ≤ u a r) ∧ (∀ a r, |w a r| = 3 / 3)
      ∧ (bern (1 / 2 : ℝ) (by norm_num) (by norm_num)).Cov (xExp E w ()) (zU u ()) = 0
      ∧ (bern (1 / 2 : ℝ) (by norm_num) (by norm_num)).E
          (muHat (bern (1 / 2 : ℝ) (by norm_num) (by norm_num)) (1 / 2) E w u (cAnchor G)
            (yLin E w (fun _ => 0) (fun _ => 1))) = 0
      ∧ tte (yLin E w (fun _ => 0) (fun _ => 1)) = 1 := by
  have hcov : (bern (1 / 2 : ℝ) (by norm_num) (by norm_num)).Cov (xExp E w ()) (zU u ()) = 0 := by
    rw [cov_x_zU_anchor rDriven anchor.atOne _ _ w u (fun _ _ _ => rfl) ()]
    simp [w, u, Fin.sum_univ_three]
  refine ⟨rDriven, anchor, fun _ _ _ => rfl, fun _ r _ => ?_, fun _ => ⟨0, by simp [u]⟩,
    fun _ r => ?_, fun _ r => ?_, hcov, ?_, ?_⟩
  · unfold w; split_ifs <;> norm_num
  · unfold u; split_ifs <;> norm_num
  · unfold w; split_ifs <;> norm_num
  · have : muHat (bern (1 / 2 : ℝ) (by norm_num) (by norm_num)) (1 / 2) E w u (cAnchor G)
        (yLin E w (fun _ => 0) (fun _ => 1)) = fun _ => 0 := by
      funext z
      unfold muHat
      rw [Finset.sum_eq_zero, mul_zero]
      intro a _
      cases a
      unfold betaHat
      rw [hcov]
      simp
    rw [this, FiniteDesign.E_const]
  · rw [tte_linear]
    simp [W1, w, E, Fin.sum_univ_three]

end Thm1CE

namespace Thm1SignedUCE

/-- Every edge exists under every assignment. -/
def E : Unit → Fin 2 → (Fin 2 → Bool) → Bool := fun _ _ _ => true
/-- The anchor graph: everything. -/
def G : Unit → Fin 2 → Bool := fun _ _ => true
/-- The paper's default weights, `w_ar = 1/(# pre-treatment edges) = 1/2`. -/
noncomputable def w : Unit → Fin 2 → ℝ := fun _ _ => 1 / 2
/-- Instrument weights `u = (1, −1)`, which Theorem 1 allows. -/
def u : Unit → Fin 2 → ℝ := fun _ r => if r = 0 then 1 else -1

/-- **Theorem 1 as printed also fails with the paper's default weights**, if `u` has mixed signs:
with `w = (1/2, 1/2)` and `u = (1, −1)`, [every printed condition holds, `Cov(x_a, z_a^u) = 0`, so
`β̂_a^u` is undefined, and the TTE is `1`](goal). -/
theorem cov_eq_zero_counterexample :
    RDriven E ∧ IsAnchor E G ∧ (∀ a r, u a r ≠ 0 → G a r = true) ∧ (∀ a r, G a r = true → w a r ≠ 0)
      ∧ (∀ a, ∃ r, u a r ≠ 0) ∧ (∀ a r, 0 < w a r)
      ∧ (bern (1 / 2 : ℝ) (by norm_num) (by norm_num)).Cov (xExp E w ()) (zU u ()) = 0
      ∧ tte (yLin E w (fun _ => 0) (fun _ => 1)) = 1 := by
  refine ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => ?_,
    fun _ => ⟨0, by simp [u]⟩, fun _ _ => ?_, ?_, ?_⟩
  · norm_num [w]
  · norm_num [w]
  · rw [cov_x_zU_anchor (G := G) (fun _ _ _ _ _ => rfl) (fun _ _ _ => rfl) _ _ w u
      (fun _ _ _ => rfl) ()]
    simp [w, u, Fin.sum_univ_two]
  · rw [tte_linear]
    simp [W1, w, E]

end Thm1SignedUCE

/-! ### Corollary 1 (unipartite) -/

section Unipartite

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The [unipartite outcome](goal) `y_a = α_a + β_a x_a + γ_a T_a`. -/
def yUni (E : U → U → (U → Bool) → Bool) (w : U → U → ℝ) (α β γ : U → ℝ) (a : U)
    (z : U → Bool) : ℝ :=
  yLin E w α β a z + γ a * ind (z a)

/-- The [direct-effect estimator](goal) `γ̂_a = T_a y_a/p − (1 − T_a) y_a/(1 − p)`. -/
noncomputable def gammaHat (p : ℝ) (Y : U → (U → Bool) → ℝ) (a : U) (z : U → Bool) : ℝ :=
  ind (z a) * Y a z / p - (1 - ind (z a)) * Y a z / (1 - p)

/-- The [unipartite estimator](goal) `μ̂_uni = n⁻¹ ∑_a [β̂_a 𝒲̂_a + γ̂_a]` (eq. (6)). -/
noncomputable def muHatUni (D : FiniteDesign (U → Bool)) (p : ℝ) (E : U → U → (U → Bool) → Bool)
    (w u c : U → U → ℝ) (Y : U → (U → Bool) → ℝ) (z : U → Bool) : ℝ :=
  (1 / (Fintype.card U : ℝ)) * ∑ a, (betaHat D E w u Y a z * WHat p E w c a z + gammaHat p Y a z)

omit [DecidableEq U] in
/-- The unipartite TTE is [`n⁻¹ ∑_a [𝒲_a(𝟏) β_a + γ_a]`](goal). -/
theorem tte_uni (E : U → U → (U → Bool) → Bool) (w : U → U → ℝ) (α β γ : U → ℝ) :
    tte (yUni E w α β γ) = (1 / (Fintype.card U : ℝ)) * ∑ a, (W1 E w a * β a + γ a) := by
  have h := tte_linear E w α β
  unfold tte yUni at *
  rw [Finset.sum_congr rfl (fun a _ => by
      rw [show yLin E w α β a one + γ a * ind (one a) - (yLin E w α β a zero + γ a * ind (zero a))
          = (yLin E w α β a one - yLin E w α β a zero) + γ a by simp [one, zero]; ring]),
    Finset.sum_add_distrib, mul_add, h, Finset.sum_add_distrib, mul_add]

/-- **Corollary 1, corrected.** Under the hypotheses of `E_muHat_eq` on `𝒜 = 𝓡` (including
[`∑_r w_ar u_ar ≠ 0`](hyp:hU)) and [`w_aa = u_aa = 0`](hyp:hw,hu'), [`E μ̂_uni = μ`](goal) for the
outcome `y_a = α_a + β_a x_a + γ_a T_a`. -/
theorem E_muHatUni_eq_tte {E : U → U → (U → Bool) → Bool} (hRD : RDriven E) {G : U → U → Bool}
    (hG : AnchorAtOne E G) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (w u : U → U → ℝ)
    (hu : ∀ a r, u a r ≠ 0 → G a r = true) (hU : ∀ a, ∑ r, w a r * u a r ≠ 0)
    (hw : ∀ a, w a a = 0) (hu' : ∀ a, u a a = 0) (α β γ : U → ℝ) :
    (bern p hp.le hp1.le).E
        (muHatUni (bern p hp.le hp1.le) p E w u (cAnchor G) (yUni E w α β γ))
      = tte (yUni E w α β γ) := by
  set D := bern (R := U) p hp.le hp1.le
  rw [tte_uni]
  unfold muHatUni
  rw [D.E_const_mul, FiniteDesign.E_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [FiniteDesign.E_add]
  congr 1
  · have hk : D.Cov (xExp E w a) (zU u a) ≠ 0 := by
      rw [cov_x_zU_anchor hRD hG hp.le hp1.le w u hu a]
      exact mul_ne_zero (mul_ne_zero hp.ne' (sub_ne_zero.2 hp1.ne')) (hU a)
    have haV : a ∉ Vset u a := fun h => mem_Vset.1 h (hu' a)
    have hkey := E_y_zeta_WHat hRD hG hp hp1.le w u hu α β a (fun z => γ a * ind (z a))
      (fun z z' h => by rw [h a haV])
    unfold betaHat yUni
    rw [D.E_congr (fun z => by rw [div_eq_mul_inv]; ring :
        ∀ z, (yLin E w α β a z + γ a * ind (z a)) * (zU u a z - D.E (zU u a))
            / D.Cov (xExp E w a) (zU u a) * WHat p E w (cAnchor G) a z
          = ((yLin E w α β a z + γ a * ind (z a)) * (zU u a z - D.E (zU u a))
              * WHat p E w (cAnchor G) a z) * (D.Cov (xExp E w a) (zU u a))⁻¹),
      D.E_mul_const, hkey]
    field_simp
    rw [mul_right_comm]
  · -- `E γ̂_a = γ_a`: `x_a` reads only `{a}ᶜ` because `w_aa = 0`
    have hxa : ∀ z z' : U → Bool, (∀ r ∉ ({a} : Finset U), z r = z' r) →
        xExp E w a z = xExp E w a z' := by
      intro z z' h
      rw [xExp_rd hRD, xExp_rd hRD]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hr : r = a
      · subst hr; simp [hw]
      · rw [h r (by simpa using hr)]
    have hT : ∀ z z' : U → Bool, (∀ r ∈ ({a} : Finset U), z r = z' r) →
        ind (z a) = ind (z' a) := fun z z' h => by rw [h a (Finset.mem_singleton_self a)]
    have hT' : ∀ z z' : U → Bool, (∀ r ∈ ({a} : Finset U), z r = z' r) →
        1 - ind (z a) = 1 - ind (z' a) := fun z z' h => by rw [hT z z' h]
    have hEx1 := bern_E_block hp.le hp1.le {a} _ _ hT hxa
    have hEx0 := bern_E_block hp.le hp1.le {a} _ _ hT' hxa
    have hEind : D.E (fun z => ind (z a)) = p := bern_E_ind hp.le hp1.le a
    have hE1m : D.E (fun z => 1 - ind (z a)) = 1 - p := by
      rw [D.E_sub, D.E_const, hEind]
    rw [hEind] at hEx1
    rw [hE1m] at hEx0
    unfold gammaHat yUni yLin
    have hfun : (fun z => ind (z a) * (α a + β a * xExp E w a z + γ a * ind (z a)) / p
        - (1 - ind (z a)) * (α a + β a * xExp E w a z + γ a * ind (z a)) / (1 - p))
        = fun z => (α a / p) * ind (z a) + (β a / p) * (ind (z a) * xExp E w a z)
          + (γ a / p) * ind (z a)
          - ((α a / (1 - p)) * (1 - ind (z a))
            + (β a / (1 - p)) * ((1 - ind (z a)) * xExp E w a z)) := by
      funext z
      cases h : z a <;> simp only [ind_true, ind_false] <;> ring
    rw [hfun, FiniteDesign.E_sub, FiniteDesign.E_add, FiniteDesign.E_add, FiniteDesign.E_add,
      FiniteDesign.E_const_mul, FiniteDesign.E_const_mul, FiniteDesign.E_const_mul,
      FiniteDesign.E_const_mul, FiniteDesign.E_const_mul, hEind, hE1m, hEx1, hEx0]
    have hp1' : (1 - p) ≠ 0 := sub_ne_zero.2 hp1.ne'
    field_simp
    ring

end Unipartite

namespace Cor1CE

/-- The complete graph with self-loops on four units, unaffected by treatment. -/
def E : Fin 4 → Fin 4 → (Fin 4 → Bool) → Bool := fun _ _ _ => true
/-- The anchor graph: every edge except the self-loops. -/
def G : Fin 4 → Fin 4 → Bool := fun a r => decide (a ≠ r)
/-- Integer weights: `0` on the diagonal, `1, −1, 1` on the three other units in cyclic order. -/
def wZ : Fin 4 → Fin 4 → ℤ := fun a r => if r = a then 0 else if r = a + 2 then -1 else 1
/-- Integer instrument weights: `1, 1, 0` on the three other units in cyclic order. -/
def uZ : Fin 4 → Fin 4 → ℤ := fun a r => if r = a ∨ r = a + 3 then 0 else 1
/-- The exposure weights. -/
def w : Fin 4 → Fin 4 → ℝ := fun a r => wZ a r
/-- The instrument weights. -/
def u : Fin 4 → Fin 4 → ℝ := fun a r => uZ a r

/-- **Corollary 1 as printed fails.** On four units with every edge always present, [every printed
condition holds, with `u ≥ 0`, but `Cov(x_a, z_a^u) = 0` for every `a`, so the estimator is
undefined, while the TTE of `y_a = x_a` is `1`](goal). -/
theorem cov_eq_zero_counterexample :
    RDriven E ∧ IsAnchor E G ∧ (∀ a r, u a r ≠ 0 → G a r = true) ∧ (∀ a r, G a r = true → w a r ≠ 0)
      ∧ (∀ a, ∃ r, u a r ≠ 0) ∧ (∀ a r, 0 ≤ u a r) ∧ (∀ a, w a a = 0) ∧ (∀ a, u a a = 0)
      ∧ (∀ a, (bern (1 / 2 : ℝ) (by norm_num) (by norm_num)).Cov (xExp E w a) (zU u a) = 0)
      ∧ tte (yUni E w (fun _ => 0) (fun _ => 1) (fun _ => 0)) = 1 := by
  have hu : ∀ a r, u a r ≠ 0 → G a r = true := fun a r h => by
    have h' : uZ a r ≠ 0 := fun h0 => h (by simp [u, h0])
    clear h; revert h'; revert a r; decide
  refine ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ => rfl, hu, fun a r h => ?_, fun a => ?_,
    fun a r => ?_, fun a => ?_, fun a => ?_, fun a => ?_, ?_⟩
  · have h' : wZ a r ≠ 0 := by revert h; revert a r; decide
    simpa [w] using h'
  · have h' : ∃ r, uZ a r ≠ 0 := by revert a; decide
    obtain ⟨r, hr⟩ := h'
    exact ⟨r, by simpa [u] using hr⟩
  · have h' : 0 ≤ uZ a r := by revert a r; decide
    simpa [u] using h'
  · simp [w, wZ]
  · simp [u, uZ]
  · rw [cov_x_zU_anchor (G := G) (fun _ _ _ _ _ => rfl) (fun _ _ _ => rfl) _ _ w u hu a]
    have h' : ∑ r, wZ a r * uZ a r = 0 := by revert a; decide
    have h'' : ∑ r, w a r * u a r = 0 := by
      unfold w u
      exact_mod_cast h'
    rw [h'', mul_zero]
  · rw [tte_uni]
    have h' : ∀ a, W1 E w a = 1 := fun a => by
      have h1 : ∑ r, wZ a r = 1 := by revert a; decide
      have h2 : W1 E w a = ∑ r, (wZ a r : ℝ) := by simp [W1, E, w]
      rw [h2]
      exact_mod_cast h1
    simp [h']

end Cor1CE

end WangBakhitovCoey
end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.WangBakhitovCoey

@[deprecated (since := "2026-12-13")] alias lemma1 := cov_sum_mul_ind_eq
@[deprecated (since := "2026-12-13")] alias lemma2 := cov_WHat_betaHat_eq_zero
@[deprecated (since := "2026-12-13")] alias theorem1 := E_muHat_eq
@[deprecated (since := "2026-12-13")] alias theorem1_anchor := E_muHat_eq_tte_of_isAnchor
@[deprecated (since := "2026-12-13")] alias corollary1 := E_muHatUni_eq_tte

end ExperimentLib.WangBakhitovCoey

namespace ExperimentLib.WangBakhitovCoey.Thm1CE

@[deprecated (since := "2026-12-13")]
alias theorem1_counterexample := muHat_undefined_counterexample

end ExperimentLib.WangBakhitovCoey.Thm1CE
