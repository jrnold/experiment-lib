/-
M23 (continued): the leading term of Hájek's ratio bias is leading. With no interference under
Bernoulli(`p`) cluster randomization, `E[DIM | both arms nonempty] − τ` is `hajekLead` up to
`O((s/n) H + H²)`, which is `O(1/K²)` for clusters of bounded size (`HajekRatio.lean` bounds the
remainder only by `O(H)`). See `docs/notes/hajek-ratio-bias.md`.

* `E_ratio_eq3`: a third-order Hartley–Ross expansion for any design,
  `E r = R + L + M₃/(E v)³ − M₄/(E v)⁴ + E[(r − R)(v − E v)⁴]/(E v)⁴` with
  `M_k = E[(u − Rv)(v − E v)^{k−1}]`.
* `E_coinSum_mul_cube` and friends: the mixed moments of `X = ∑ aₖ εₖ`, `Y = ∑ bₖ εₖ` for
  independent centered coins `εₖ = Wₖ − p` (`E[XY²] = κ₃ ∑ a b²`,
  `E[XY³] = (κ₄ − 3σ⁴) ∑ a b³ + 3σ⁴ (∑ a b)(∑ b²)`), by induction on the set of clusters.
* `hajek_treated_lead_le`, `hajek_control_lead_le`: the arm remainders.
* `hajek_dim_lead_le`: the difference in means; `hajek_dim_lead_le_div_K_sq`: with clusters of
  at most `s` units the remainder is at most `leadConst p Y s / K'²` plus the exponentially small
  empty-arm terms (`K'` nonempty clusters).
-/
module

public import ExperimentLib.Results.Hajek.HajekRatio
@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased
open ExperimentLib.Statistics.DesignBased (condE abs_E_le_E)

namespace ExperimentLib

/-! ### A third-order expansion of a ratio -/

section Ratio3

variable {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω)

/-- **Third-order Hartley–Ross expansion.** For [statistics with `r v = u`](hyp:hr) and [`E v ≠
0`](hyp:hv), with `R = E u/E v` and `L = ratioLead D u v`, [`E r = R + L + M₃/(E v)³ − M₄/(E v)⁴
+ E[(r − R)(v − E v)⁴]/(E v)⁴`](goal), where `M_k = E[(u − R v)(v − E v)^{k−1}]`. -/
theorem E_ratio_eq3 (u v r : Ω → ℝ) (hv : D.E v ≠ 0) (hr : ∀ z, r z * v z = u z) :
    D.E r = D.E u / D.E v + ratioLead D u v
      + D.E (fun z => (u z - D.E u / D.E v * v z) * (v z - D.E v) ^ 2) / D.E v ^ 3
      - D.E (fun z => (u z - D.E u / D.E v * v z) * (v z - D.E v) ^ 3) / D.E v ^ 4
      + D.E (fun z => (r z - D.E u / D.E v) * (v z - D.E v) ^ 4) / D.E v ^ 4 := by
  rw [E_ratio_eq D u v r hv hr]
  set d := D.E v
  set R := D.E u / d
  have hpt : ∀ z, (r z - R) * (v z - d) ^ 2
      = (1 / d) * ((u z - R * v z) * (v z - d) ^ 2)
        + (-(1 / d ^ 2)) * ((u z - R * v z) * (v z - d) ^ 3)
        + (1 / d ^ 2) * ((r z - R) * (v z - d) ^ 4) := fun z => by
    rw [← hr z]
    field_simp
    ring
  rw [D.E_congr hpt, FiniteDesign.E_add, FiniteDesign.E_add, FiniteDesign.E_const_mul,
    FiniteDesign.E_const_mul, FiniteDesign.E_const_mul]
  field_simp
  ring

/-- **The third-order remainder.** If [`|r − R| ≤ c` pointwise](hyp:hc) and [`E v > 0`](hyp:hv),
[`|E r − R − L| ≤ |M₃|/(E v)³ + |M₄|/(E v)⁴ + c E[(v − E v)⁴]/(E v)⁴`](goal). -/
theorem abs_E_ratio_sub_lead_le3 (u v r : Ω → ℝ) (hv : 0 < D.E v) (hr : ∀ z, r z * v z = u z)
    (c : ℝ) (hc : ∀ z, |r z - D.E u / D.E v| ≤ c) :
    |D.E r - D.E u / D.E v - ratioLead D u v|
      ≤ |D.E (fun z => (u z - D.E u / D.E v * v z) * (v z - D.E v) ^ 2)| / D.E v ^ 3
        + |D.E (fun z => (u z - D.E u / D.E v * v z) * (v z - D.E v) ^ 3)| / D.E v ^ 4
        + c * D.E (fun z => (v z - D.E v) ^ 4) / D.E v ^ 4 := by
  rw [E_ratio_eq3 D u v r hv.ne' hr]
  set d := D.E v
  set R := D.E u / d
  have hd3 : 0 < d ^ 3 := by positivity
  have hd4 : 0 < d ^ 4 := by positivity
  have h4 : |D.E (fun z => (r z - R) * (v z - d) ^ 4)| ≤ c * D.E (fun z => (v z - d) ^ 4) := by
    refine (abs_E_le_E D (Y := fun z => c * (v z - d) ^ 4) fun z => ?_).trans
      (le_of_eq (FiniteDesign.E_const_mul ..))
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (v z - d) ^ 4)]
    exact mul_le_mul_of_nonneg_right (hc z) (by positivity)
  have e : R + ratioLead D u v + D.E (fun z => (u z - R * v z) * (v z - d) ^ 2) / d ^ 3
      - D.E (fun z => (u z - R * v z) * (v z - d) ^ 3) / d ^ 4
      + D.E (fun z => (r z - R) * (v z - d) ^ 4) / d ^ 4 - R - ratioLead D u v
      = D.E (fun z => (u z - R * v z) * (v z - d) ^ 2) / d ^ 3
        - D.E (fun z => (u z - R * v z) * (v z - d) ^ 3) / d ^ 4
        + D.E (fun z => (r z - R) * (v z - d) ^ 4) / d ^ 4 := by ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [abs_div, abs_of_pos hd3]
  · rw [abs_div, abs_of_pos hd4]
  · rw [abs_div, abs_of_pos hd4]
    exact div_le_div_of_nonneg_right h4 hd4.le

end Ratio3

/-! ### Mixed moments of sums of independent centered coins -/

section IndepMoments

variable {C : Type*} [Fintype C] [DecidableEq C] (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)

/-- The [centered coin](goal) `ε_c = W_c − p` of [cluster `c`](hyp:c) at [an assignment](hyp:z). -/
noncomputable def cen (c : C) (z : C → Bool) : ℝ := treatInd c z - p

/-- The [weighted sum of centered coins](goal) `∑_{c ∈ T} a_c ε_c` over [a set of clusters](hyp:T)
with [weights `a`](hyp:a). -/
noncomputable def coinSum (a : C → ℝ) (T : Finset C) (z : C → Bool) : ℝ := ∑ c ∈ T, a c * cen p c z

omit [Fintype C] [DecidableEq C] in
lemma coinSum_dep (a : C → ℝ) (T : Finset C) (w w' : C → Bool) (h : ∀ x ∈ T, w x = w' x) :
    coinSum p a T w = coinSum p a T w' :=
  Finset.sum_congr rfl fun c hc => by simp [cen, treatInd, h c hc]

omit [Fintype C] in
lemma coinSum_insert (a : C → ℝ) (T : Finset C) (c : C) (hc : c ∉ T) (z : C → Bool) :
    coinSum p a (insert c T) z = coinSum p a T z + a c * cen p c z := by
  unfold coinSum; rw [Finset.sum_insert hc, add_comm]

include hp0 hp1 in
lemma E_coord_fun (c : C) (g : Bool → ℝ) :
    (design (C := C) p hp0.le hp1.le).E (fun z => g (z c)) = p * g true + (1 - p) * g false := by
  have h := E_prod_coords (C := C) p hp0.le hp1.le (fun x b => if x = c then g b else 1)
  have e : (fun z : C → Bool => ∏ x, (fun x b => if x = c then g b else 1) x (z x))
      = fun z => g (z c) := by
    funext z; simp
  rw [e] at h
  rw [h, Finset.prod_congr rfl (g := fun x => if x = c then p * g true + (1 - p) * g false else 1)
    (fun x _ => by split_ifs <;> ring)]
  simp

/-- A function of [the coins in `T`](hyp:hF) and [a function of a coin outside `T`](hyp:hc) are
[independent](goal). -/
lemma E_mul_coord (T : Finset C) (c : C) (hc : c ∉ T) (F : (C → Bool) → ℝ)
    (hF : ∀ w w', (∀ x ∈ T, w x = w' x) → F w = F w') (g : Bool → ℝ) :
    (design (C := C) p hp0.le hp1.le).E (fun z => F z * g (z c))
      = (design (C := C) p hp0.le hp1.le).E F * (p * g true + (1 - p) * g false) := by
  have hcov : (design (C := C) p hp0.le hp1.le).Cov F (fun z => g (z c)) = 0 := by
    have hd : Disjoint T {c} := Finset.disjoint_singleton_right.mpr hc
    unfold design clusterDesign bernoulliDesign
    exact FiniteDesign.Cov_prod_disjoint_zero _ _ _ hd _ _ hF
      (fun w w' hw => by simp only [hw c (Finset.mem_singleton_self c)])
  rw [FiniteDesign.Cov_eq, E_coord_fun p hp0 hp1] at hcov
  linarith

/-- The [`k`-th moment of a centered coin](goal) `μₖ = p(1 − p)ᵏ + (1 − p)(−p)ᵏ`. -/
noncomputable def cmom (k : ℕ) : ℝ := p * (1 - p) ^ k + (1 - p) * (-p) ^ k

/-- **One more coin.** For [functions `F₁, …, F₄` of the coins in `T`](hyp:h1,h2,h3,h4), any
`F₀`, and
[a coin `c ∉ T`](hyp:hc), [`E[∑ₖ Fₖ εₖᶜ] = ∑ₖ E[Fₖ] μₖ`](goal). -/
lemma E_poly_coord (T : Finset C) (c : C) (hc : c ∉ T) (F0 F1 F2 F3 F4 : (C → Bool) → ℝ)
    (h1 : ∀ w w', (∀ x ∈ T, w x = w' x) → F1 w = F1 w')
    (h2 : ∀ w w', (∀ x ∈ T, w x = w' x) → F2 w = F2 w')
    (h3 : ∀ w w', (∀ x ∈ T, w x = w' x) → F3 w = F3 w')
    (h4 : ∀ w w', (∀ x ∈ T, w x = w' x) → F4 w = F4 w') :
    (design (C := C) p hp0.le hp1.le).E (fun z => F0 z + F1 z * cen p c z
        + F2 z * cen p c z ^ 2 + F3 z * cen p c z ^ 3 + F4 z * cen p c z ^ 4)
      = (design (C := C) p hp0.le hp1.le).E F0
        + (design (C := C) p hp0.le hp1.le).E F1 * cmom p 1
        + (design (C := C) p hp0.le hp1.le).E F2 * cmom p 2
        + (design (C := C) p hp0.le hp1.le).E F3 * cmom p 3
        + (design (C := C) p hp0.le hp1.le).E F4 * cmom p 4 := by
  have hk : ∀ (k : ℕ) (F : (C → Bool) → ℝ), (∀ w w', (∀ x ∈ T, w x = w' x) → F w = F w') →
      (design (C := C) p hp0.le hp1.le).E (fun z => F z * cen p c z ^ k)
        = (design (C := C) p hp0.le hp1.le).E F * cmom p k := fun k F hF => by
    have := E_mul_coord p hp0 hp1 T c hc F hF (fun b => ((if b then (1 : ℝ) else 0) - p) ^ k)
    simp only [if_true, Bool.false_eq_true, if_false, zero_sub] at this
    rw [show (fun z => F z * cen p c z ^ k)
        = fun z => F z * (fun b : Bool => ((if b then (1 : ℝ) else 0) - p) ^ k) (z c) from
      funext fun z => by simp [cen, treatInd], this]
    unfold cmom; ring_nf
  have hk1 := hk 1 F1 h1
  simp only [pow_one] at hk1
  rw [FiniteDesign.E_add, FiniteDesign.E_add, FiniteDesign.E_add, FiniteDesign.E_add,
    hk1, hk 2 F2 h2, hk 3 F3 h3, hk 4 F4 h4]

lemma cmom_one : cmom p 1 = 0 := by unfold cmom; ring

lemma cmom_two : cmom p 2 = p * (1 - p) := by unfold cmom; ring

lemma cmom_three : cmom p 3 = p * (1 - p) * (1 - 2 * p) := by unfold cmom; ring

lemma cmom_four : cmom p 4 = p * (1 - p) * (1 - 3 * (p * (1 - p))) := by unfold cmom; ring

/-- `E[∑ aₖ εₖ] = 0`. -/
theorem E_coinSum (a : C → ℝ) (T : Finset C) :
    (design (C := C) p hp0.le hp1.le).E (coinSum p a T) = 0 := by
  unfold coinSum
  rw [FiniteDesign.E_sum]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [FiniteDesign.E_const_mul]
  unfold cen
  rw [FiniteDesign.E_sub, E_treatInd_design p hp0 hp1, FiniteDesign.E_const]
  ring

/-- [`E[XY] = σ² ∑ aₖ bₖ`](goal) for `X = ∑ aₖ εₖ`, `Y = ∑ bₖ εₖ` over [`T`](hyp:T). -/
theorem E_coinSum_mul (a b : C → ℝ) (T : Finset C) :
    (design (C := C) p hp0.le hp1.le).E (fun z => coinSum p a T z * coinSum p b T z)
      = p * (1 - p) * ∑ c ∈ T, a c * b c := by
  induction T using Finset.induction_on with
  | empty => simp [coinSum]
  | insert c T hc ih =>
    have e : (fun z => coinSum p a (insert c T) z * coinSum p b (insert c T) z) = fun z =>
        coinSum p a T z * coinSum p b T z + (b c * coinSum p a T z + a c * coinSum p b T z)
          * cen p c z
        + (fun _ => a c * b c) z * cen p c z ^ 2 + (fun _ => (0 : ℝ)) z * cen p c z ^ 3
        + (fun _ => (0 : ℝ)) z * cen p c z ^ 4 := by
      funext z; rw [coinSum_insert p a T c hc, coinSum_insert p b T c hc]; ring
    rw [e, E_poly_coord p hp0 hp1 T c hc _ _ _ _ _
      (fun w w' h => by simp only [coinSum_dep p a T w w' h, coinSum_dep p b T w w' h])
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl), ih, cmom_one, cmom_two,
      Finset.sum_insert hc, FiniteDesign.E_const, FiniteDesign.E_const]
    ring

/-- [`E[XY²] = κ₃ ∑ aₖ bₖ²`](goal) with `κ₃ = p(1 − p)(1 − 2p)`. -/
theorem E_coinSum_mul_sq (a b : C → ℝ) (T : Finset C) :
    (design (C := C) p hp0.le hp1.le).E (fun z => coinSum p a T z * coinSum p b T z ^ 2)
      = p * (1 - p) * (1 - 2 * p) * ∑ c ∈ T, a c * b c ^ 2 := by
  induction T using Finset.induction_on with
  | empty => simp [coinSum]
  | insert c T hc ih =>
    have e : (fun z => coinSum p a (insert c T) z * coinSum p b (insert c T) z ^ 2) = fun z =>
        coinSum p a T z * coinSum p b T z ^ 2
        + (2 * b c * (coinSum p a T z * coinSum p b T z) + a c * coinSum p b T z ^ 2) * cen p c z
        + (b c ^ 2 * coinSum p a T z + 2 * a c * b c * coinSum p b T z) * cen p c z ^ 2
        + (fun _ => a c * b c ^ 2) z * cen p c z ^ 3
        + (fun _ => (0 : ℝ)) z * cen p c z ^ 4 := by
      funext z; rw [coinSum_insert p a T c hc, coinSum_insert p b T c hc]; ring
    rw [e, E_poly_coord p hp0 hp1 T c hc _ _ _ _ _
      (fun w w' h => by simp only [coinSum_dep p a T w w' h, coinSum_dep p b T w w' h])
      (fun w w' h => by simp only [coinSum_dep p a T w w' h, coinSum_dep p b T w w' h])
      (fun _ _ _ => rfl) (fun _ _ _ => rfl), ih, cmom_one, cmom_two, cmom_three,
      Finset.sum_insert hc]
    simp only [FiniteDesign.E_const, FiniteDesign.E_add, FiniteDesign.E_const_mul,
      E_coinSum p hp0 hp1]
    ring

/-- [`E[XY³] = (κ₄ − 3σ⁴) ∑ aₖ bₖ³ + 3σ⁴ (∑ aₖ bₖ)(∑ bₖ²)`](goal), with `σ² = p(1 − p)` and
`κ₄ = σ²(1 − 3σ²)`. -/
theorem E_coinSum_mul_cube (a b : C → ℝ) (T : Finset C) :
    (design (C := C) p hp0.le hp1.le).E (fun z => coinSum p a T z * coinSum p b T z ^ 3)
      = p * (1 - p) * (1 - 6 * (p * (1 - p))) * ∑ c ∈ T, a c * b c ^ 3
        + 3 * (p * (1 - p)) ^ 2 * (∑ c ∈ T, a c * b c) * ∑ c ∈ T, b c ^ 2 := by
  induction T using Finset.induction_on with
  | empty => simp [coinSum]
  | insert c T hc ih =>
    have e : (fun z => coinSum p a (insert c T) z * coinSum p b (insert c T) z ^ 3) = fun z =>
        coinSum p a T z * coinSum p b T z ^ 3
        + (3 * b c * (coinSum p a T z * coinSum p b T z ^ 2) + a c * coinSum p b T z ^ 3)
        * cen p c z
        + (3 * b c ^ 2 * (coinSum p a T z * coinSum p b T z)
            + 3 * a c * b c * (coinSum p b T z * coinSum p b T z)) * cen p c z ^ 2
        + (b c ^ 3 * coinSum p a T z + 3 * a c * b c ^ 2 * coinSum p b T z) * cen p c z ^ 3
        + (fun _ => a c * b c ^ 3) z * cen p c z ^ 4 := by
      funext z; rw [coinSum_insert p a T c hc, coinSum_insert p b T c hc]; ring
    rw [e, E_poly_coord p hp0 hp1 T c hc _ _ _ _ _
      (fun w w' h => by simp only [coinSum_dep p a T w w' h, coinSum_dep p b T w w' h])
      (fun w w' h => by simp only [coinSum_dep p a T w w' h, coinSum_dep p b T w w' h])
      (fun w w' h => by simp only [coinSum_dep p a T w w' h, coinSum_dep p b T w w' h])
      (fun _ _ _ => rfl), ih, cmom_one, cmom_two, cmom_three, cmom_four,
      Finset.sum_insert hc, Finset.sum_insert hc, Finset.sum_insert hc]
    simp only [FiniteDesign.E_const, FiniteDesign.E_add, FiniteDesign.E_const_mul,
      E_coinSum p hp0 hp1, E_coinSum_mul p hp0 hp1 a b T, E_coinSum_mul p hp0 hp1 b b T]
    ring_nf

lemma sigma2_le : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]

include hp0 hp1 in
lemma sigma2_pos : 0 < p * (1 - p) := mul_pos hp0 (by linarith)

/-- [`|E[XY²]| ≤ σ² G ∑ bₖ³`](goal) when [`|aₖ| ≤ G bₖ`](hyp:hG). -/
theorem abs_E_coinSum_mul_sq_le (a b : C → ℝ) (G : ℝ) (hG : ∀ c, |a c| ≤ G * b c) :
    |(design (C := C) p hp0.le hp1.le).E (fun z => coinSum p a univ z * coinSum p b univ z ^ 2)|
      ≤ p * (1 - p) * G * ∑ c, b c ^ 3 := by
  rw [E_coinSum_mul_sq p hp0 hp1, abs_mul]
  have hs := sigma2_pos p hp0 hp1
  have h1 : |p * (1 - p) * (1 - 2 * p)| ≤ p * (1 - p) := by
    rw [abs_mul, abs_of_pos hs]
    exact mul_le_of_le_one_right hs.le (abs_le.mpr ⟨by linarith, by linarith⟩)
  have h2 : |∑ c, a c * b c ^ 2| ≤ G * ∑ c, b c ^ 3 := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ b c ^ 2)]
    have := mul_le_mul_of_nonneg_right (hG c) (by positivity : (0 : ℝ) ≤ b c ^ 2)
    nlinarith
  have hG0 : 0 ≤ G * ∑ c, b c ^ 3 := (abs_nonneg _).trans h2
  calc _ ≤ p * (1 - p) * (G * ∑ c, b c ^ 3) :=
        mul_le_mul h1 h2 (abs_nonneg _) hs.le
    _ = _ := by ring

/-- [`|E[XY³]| ≤ σ² G ∑ bₖ⁴ + 3σ⁴ G (∑ bₖ²)²`](goal) when [`|aₖ| ≤ G bₖ`](hyp:hG) with
[`bₖ ≥ 0`](hyp:hb). -/
theorem abs_E_coinSum_mul_cube_le (a b : C → ℝ) (G : ℝ) (hG : ∀ c, |a c| ≤ G * b c)
    (hb : ∀ c, 0 ≤ b c) :
    |(design (C := C) p hp0.le hp1.le).E (fun z => coinSum p a univ z * coinSum p b univ z ^ 3)|
      ≤ p * (1 - p) * G * ∑ c, b c ^ 4 + 3 * (p * (1 - p)) ^ 2 * G * (∑ c, b c ^ 2) ^ 2 := by
  rw [E_coinSum_mul_cube p hp0 hp1]
  have hs := sigma2_pos p hp0 hp1
  have hs4 := sigma2_le p
  have h1 : |p * (1 - p) * (1 - 6 * (p * (1 - p)))| ≤ p * (1 - p) := by
    rw [abs_mul, abs_of_pos hs]
    exact mul_le_of_le_one_right hs.le (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hsum : ∀ k : ℕ, |∑ c, a c * b c ^ k| ≤ G * ∑ c, b c ^ (k + 1) := fun k => by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
    rw [abs_mul, abs_of_nonneg (pow_nonneg (hb c) k), pow_succ]
    have := mul_le_mul_of_nonneg_right (hG c) (pow_nonneg (hb c) k)
    nlinarith
  have h3 : |∑ c, a c * b c ^ 3| ≤ G * ∑ c, b c ^ 4 := hsum 3
  have h1' : |∑ c, a c * b c ^ 1| ≤ G * ∑ c, b c ^ 2 := hsum 1
  simp only [pow_one] at h1'
  have hS2 : 0 ≤ ∑ c, b c ^ 2 := Finset.sum_nonneg fun c _ => sq_nonneg _
  have hs2 : (0 : ℝ) ≤ 3 * (p * (1 - p)) ^ 2 := by positivity
  have t1 : |p * (1 - p) * (1 - 6 * (p * (1 - p))) * ∑ c, a c * b c ^ 3|
      ≤ p * (1 - p) * (G * ∑ c, b c ^ 4) := by
    rw [abs_mul]; exact mul_le_mul h1 h3 (abs_nonneg _) hs.le
  have t2 : |3 * (p * (1 - p)) ^ 2 * (∑ c, a c * b c) * ∑ c, b c ^ 2|
      ≤ 3 * (p * (1 - p)) ^ 2 * (G * ∑ c, b c ^ 2) * ∑ c, b c ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hs2, abs_of_nonneg hS2]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1' hs2) hS2
  exact (abs_add_le _ _).trans ((add_le_add t1 t2).trans (le_of_eq (by ring)))

/-- [`E[Y⁴] ≤ σ² ∑ bₖ⁴ + 3σ⁴ (∑ bₖ²)²`](goal) for [`bₖ ≥ 0`](hyp:hb). -/
theorem E_coinSum_pow_four_le (b : C → ℝ) (hb : ∀ c, 0 ≤ b c) :
    (design (C := C) p hp0.le hp1.le).E (fun z => coinSum p b univ z ^ 4)
      ≤ p * (1 - p) * ∑ c, b c ^ 4 + 3 * (p * (1 - p)) ^ 2 * (∑ c, b c ^ 2) ^ 2 := by
  have h := abs_E_coinSum_mul_cube_le p hp0 hp1 b b 1 (fun c => by
    rw [abs_of_nonneg (hb c), one_mul]) hb
  have e : (fun z => coinSum p b univ z ^ 4) = fun z =>
    coinSum p b univ z * coinSum p b univ z ^ 3 := by
    funext z; ring
  rw [e]
  refine (le_abs_self _).trans (h.trans (le_of_eq ?_))
  ring

end IndepMoments

/-! ### The Hájek arms with no interference -/

section Arms

variable {U C : Type*} [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C]
variable (clus : U → C) (y1 y0 : U → ℝ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)

omit [DecidableEq U] in
lemma sum_clusterTotal (a : U → ℝ) : ∑ c, clusterTotal clus a c = ∑ i, a i := by
  unfold clusterTotal
  exact Finset.sum_fiberwise univ clus a

omit [DecidableEq U] in
lemma sum_mul_unitTreatInd (a : U → ℝ) (z : C → Bool) :
    ∑ i, a i * unitTreatInd clus i z = ∑ c, clusterTotal clus a c * treatInd c z := by
  rw [← Finset.sum_fiberwise univ clus (fun i => a i * unitTreatInd clus i z)]
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold clusterTotal
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [unitTreatInd, (Finset.mem_filter.mp hi).2]

omit [DecidableEq U] in
/-- `∑ᵢ aᵢ Dᵢ − p ∑ᵢ aᵢ = ∑ₖ Aₖ εₖ` with `Aₖ` the cluster totals of [`a`](hyp:a). -/
lemma sum_mul_unitTreatInd_sub (a : U → ℝ) (z : C → Bool) :
    ∑ i, a i * unitTreatInd clus i z - p * ∑ i, a i = coinSum p (clusterTotal clus a) univ z := by
  rw [sum_mul_unitTreatInd, ← sum_clusterTotal clus a, Finset.mul_sum, ← Finset.sum_sub_distrib]
  unfold coinSum cen
  exact Finset.sum_congr rfl fun c _ => by ring

omit [DecidableEq U] [Fintype C] in
lemma clusterTotal_const_one (c : C) : clusterTotal clus (fun _ => (1 : ℝ)) c
    = clusterSize clus c := by
  simp [clusterTotal, clusterSize]

omit [DecidableEq U] [Fintype C] in
/-- Cluster totals of values within `G` of zero are at most `G` times the cluster size. -/
lemma abs_clusterTotal_le (a : U → ℝ) (G : ℝ) (ha : ∀ i, |a i| ≤ G) (c : C) :
    |clusterTotal clus a c| ≤ G * clusterSize clus c := by
  unfold clusterTotal clusterSize
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => ha i).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

omit [DecidableEq U] in
lemma E_armTot1_noInterference :
    (design (C := C) p hp0.le hp1.le).E (armTot1 clus (noInterference y1 y0)) = p * ∑ i, y1 i := by
  rw [(design (C := C) p hp0.le hp1.le).E_congr (armTot1_noInterference clus y1 y0),
    FiniteDesign.E_sum]
  have hEt : ∀ j, (design (C := C) p hp0.le hp1.le).E (unitTreatInd clus j) = p :=
    E_unitTreatInd_design clus p hp0 hp1
  simp only [FiniteDesign.E_const_mul, hEt, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

omit [DecidableEq U] in
lemma E_armTot0_noInterference :
    (design (C := C) p hp0.le hp1.le).E (armTot0 clus (noInterference y1 y0))
      = (1 - p) * ∑ i, y0 i := by
  rw [(design (C := C) p hp0.le hp1.le).E_congr (armTot0_noInterference clus y1 y0),
    FiniteDesign.E_sub, FiniteDesign.E_const, FiniteDesign.E_sum]
  have hEt : ∀ j, (design (C := C) p hp0.le hp1.le).E (unitTreatInd clus j) = p :=
    E_unitTreatInd_design clus p hp0 hp1
  simp only [FiniteDesign.E_const_mul, hEt, ← Finset.sum_mul]
  ring

omit [DecidableEq U] in
/-- The centered count is a sum of centered coins: `B₁ − pn = ∑ₖ nₖ εₖ`. -/
lemma armCnt1_sub (z : C → Bool) :
    armCnt1 clus z - p * Fintype.card U
      = coinSum p (fun c => (clusterSize clus c : ℝ)) univ z := by
  have h := sum_mul_unitTreatInd_sub clus p (fun _ => (1 : ℝ)) z
  simp only [one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  unfold armCnt1
  rw [h, show clusterTotal clus (fun _ => (1 : ℝ)) = fun c => (clusterSize clus c : ℝ) from
    funext (clusterTotal_const_one clus)]

omit [DecidableEq U] in
/-- With `R = m₁`, the treated residual is a sum of centered coins:
`A₁ − R B₁ = ∑ₖ gₖ εₖ` with `gₖ` the cluster totals of `y₁ − R`. -/
lemma armTot1_sub (hU : 0 < Fintype.card U) (z : C → Bool) :
    armTot1 clus (noInterference y1 y0) z
        - (1 / (Fintype.card U : ℝ)) * (∑ i, y1 i) * armCnt1 clus z
      = coinSum p (clusterTotal clus fun i => y1 i - (1 / (Fintype.card U : ℝ)) * ∑ j, y1 j) univ
      z := by
  have hn : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast hU.ne'
  rw [← sum_mul_unitTreatInd_sub, armTot1_noInterference]
  have h0 : ∑ i, (y1 i - (1 / (Fintype.card U : ℝ)) * ∑ j, y1 j) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
    ring
  rw [h0, mul_zero, sub_zero]
  unfold armCnt1
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

omit [DecidableEq U] in
/-- **Treated arm, third order.** With no interference and [outcomes bounded by
`Y`](hyp:hY1,hY0), the treated mean's ratio bias is its leading term up to
[`2Yσ² ∑ₖ nₖ³/(pn)³ + (4Yσ² ∑ₖ nₖ⁴ + 12Yσ⁴ (∑ₖ nₖ²)²)/(pn)⁴`](goal), `σ² = p(1 − p)`. -/
theorem hajek_treated_lead_le (Y : ℝ) (hY : 0 ≤ Y) (hY1 : ∀ i, |y1 i| ≤ Y)
    (hY0 : ∀ i, |y0 i| ≤ Y) (hU : 0 < Fintype.card U) :
    |(design (C := C) p hp0.le hp1.le).E (treatedMean clus (noInterference y1 y0))
        - (design (C := C) p hp0.le hp1.le).E (armTot1 clus (noInterference y1 y0))
          / (design (C := C) p hp0.le hp1.le).E (armCnt1 clus)
        - ratioLead (design (C := C) p hp0.le hp1.le) (armTot1 clus (noInterference y1 y0))
            (armCnt1 clus)|
      ≤ 2 * Y * (p * (1 - p)) * (∑ c, (clusterSize clus c : ℝ) ^ 3) / (p * Fintype.card U) ^ 3
        + (4 * Y * (p * (1 - p)) * ∑ c, (clusterSize clus c : ℝ) ^ 4
          + 12 * Y * (p * (1 - p)) ^ 2 * (∑ c, (clusterSize clus c : ℝ) ^ 2) ^ 2)
          / (p * Fintype.card U) ^ 4 := by
  have hn : (0 : ℝ) < Fintype.card U := by exact_mod_cast hU
  have hs := sigma2_pos p hp0 hp1
  have hE : (design (C := C) p hp0.le hp1.le).E (armCnt1 clus) = p * Fintype.card U :=
    E_armCnt1 clus p hp0 hp1
  have hEpos : 0 < (design (C := C) p hp0.le hp1.le).E (armCnt1 clus) := by rw [hE]; positivity
  have hR : (design (C := C) p hp0.le hp1.le).E (armTot1 clus (noInterference y1 y0))
      / (design (C := C) p hp0.le hp1.le).E (armCnt1 clus)
      = (1 / (Fintype.card U : ℝ)) * ∑ i, y1 i := by
    rw [E_armTot1_noInterference clus y1 y0 p hp0 hp1, hE]
    field_simp
  have hm : |(1 / (Fintype.card U : ℝ)) * ∑ i, y1 i| ≤ Y := by
    have : |∑ i, y1 i| ≤ Fintype.card U * Y :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hY1 i).trans (by simp))
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / Fintype.card U), one_div,
      inv_mul_le_iff₀ hn]
    exact this
  have hμ : ∀ i d, |noInterference y1 y0 i d| ≤ Y := fun i d => by
    unfold noInterference; split_ifs
    · exact hY1 i
    · exact hY0 i
  have hc : ∀ z, |treatedMean clus (noInterference y1 y0) z
      - (design (C := C) p hp0.le hp1.le).E (armTot1 clus (noInterference y1 y0))
        / (design (C := C) p hp0.le hp1.le).E (armCnt1 clus)| ≤ 2 * Y := fun z => by
    rw [hR]
    exact (abs_sub _ _).trans (by linarith [abs_treatedMean_le clus _ Y hY hμ z])
  have hbound := abs_E_ratio_sub_lead_le3 (design (C := C) p hp0.le hp1.le) _ _ _ hEpos
    (treatedMean_mul_armCnt1 clus (noInterference y1 y0)) (2 * Y) hc
  rw [hR, hE] at hbound
  -- the residual and the centered count as sums of centered coins
  set nn : C → ℝ := fun c => (clusterSize clus c : ℝ)
  set g : C → ℝ := clusterTotal clus fun i => y1 i - (1 / (Fintype.card U : ℝ)) * ∑ j, y1 j
  have hg : ∀ c, |g c| ≤ 2 * Y * nn c := fun c =>
    abs_clusterTotal_le clus _ (2 * Y) (fun i => (abs_sub _ _).trans (by linarith [hY1 i])) c
  have hnn : ∀ c, 0 ≤ nn c := fun c => Nat.cast_nonneg _
  have e3 : (fun z => (armTot1 clus (noInterference y1 y0) z
        - (1 / (Fintype.card U : ℝ)) * (∑ i, y1 i) * armCnt1 clus z)
        * (armCnt1 clus z - p * Fintype.card U) ^ 2)
      = fun z => coinSum p g univ z * coinSum p nn univ z ^ 2 := by
    funext z; rw [armTot1_sub clus y1 y0 p hU z, armCnt1_sub clus p z]
  have e4 : (fun z => (armTot1 clus (noInterference y1 y0) z
        - (1 / (Fintype.card U : ℝ)) * (∑ i, y1 i) * armCnt1 clus z)
        * (armCnt1 clus z - p * Fintype.card U) ^ 3)
      = fun z => coinSum p g univ z * coinSum p nn univ z ^ 3 := by
    funext z; rw [armTot1_sub clus y1 y0 p hU z, armCnt1_sub clus p z]
  have e5 : (fun z => (armCnt1 clus z - p * Fintype.card U) ^ 4)
      = fun z => coinSum p nn univ z ^ 4 := by
    funext z; rw [armCnt1_sub clus p z]
  rw [e3, e4, e5] at hbound
  have b3 := abs_E_coinSum_mul_sq_le p hp0 hp1 g nn (2 * Y) hg
  have b4 := abs_E_coinSum_mul_cube_le p hp0 hp1 g nn (2 * Y) hg hnn
  have b5 := E_coinSum_pow_four_le p hp0 hp1 nn hnn
  have hd : (0 : ℝ) < p * Fintype.card U := by positivity
  rw [hR]
  refine hbound.trans ?_
  have t3 := div_le_div_of_nonneg_right b3 (by positivity : (0 : ℝ) ≤ (p * Fintype.card U) ^ 3)
  have t4 := div_le_div_of_nonneg_right b4 (by positivity : (0 : ℝ) ≤ (p * Fintype.card U) ^ 4)
  have t5 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left b5 (by positivity :
    (0 : ℝ) ≤ 2 * Y)) (by positivity : (0 : ℝ) ≤ (p * Fintype.card U) ^ 4)
  calc _ ≤ p * (1 - p) * (2 * Y) * (∑ c, nn c ^ 3) / (p * Fintype.card U) ^ 3
        + (p * (1 - p) * (2 * Y) * ∑ c, nn c ^ 4
          + 3 * (p * (1 - p)) ^ 2 * (2 * Y) * (∑ c, nn c ^ 2) ^ 2) / (p * Fintype.card U) ^ 4
        + 2 * Y * (p * (1 - p) * ∑ c, nn c ^ 4 + 3 * (p * (1 - p)) ^ 2 * (∑ c, nn c ^ 2) ^ 2)
          / (p * Fintype.card U) ^ 4 := add_le_add (add_le_add t3 t4) t5
    _ = _ := by simp only [nn]; ring

omit [DecidableEq U] in
/-- `B₀ − (1 − p)n = −∑ₖ nₖ εₖ`. -/
lemma armCnt0_sub (z : C → Bool) :
    armCnt0 clus z - (1 - p) * Fintype.card U
      = -coinSum p (fun c => (clusterSize clus c : ℝ)) univ z := by
  rw [← armCnt1_sub clus p z, armCnt0_eq]
  ring

omit [DecidableEq U] in
/-- With `R = m₀`, `A₀ − R B₀ = −∑ₖ gₖ εₖ` with `gₖ` the cluster totals of `y₀ − R`. -/
lemma armTot0_sub (hU : 0 < Fintype.card U) (z : C → Bool) :
    armTot0 clus (noInterference y1 y0) z
        - (1 / (Fintype.card U : ℝ)) * (∑ i, y0 i) * armCnt0 clus z
      = -coinSum p (clusterTotal clus fun i => y0 i - (1 / (Fintype.card U : ℝ)) * ∑ j, y0 j)
          univ z := by
  have hn : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast hU.ne'
  rw [← sum_mul_unitTreatInd_sub, armTot0_noInterference, armCnt0_eq]
  have h0 : ∑ i, (y0 i - (1 / (Fintype.card U : ℝ)) * ∑ j, y0 j) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
    ring
  rw [h0, mul_zero, sub_zero]
  unfold armCnt1
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  field_simp
  ring

omit [DecidableEq U] in
/-- **Control arm, third order.** As `hajek_treated_lead_le` with `p` and `1 − p` exchanged:
[`2Yσ² ∑ₖ nₖ³/((1 − p)n)³ + (4Yσ² ∑ₖ nₖ⁴ + 12Yσ⁴ (∑ₖ nₖ²)²)/((1 − p)n)⁴`](goal). -/
theorem hajek_control_lead_le (Y : ℝ) (hY : 0 ≤ Y) (hY1 : ∀ i, |y1 i| ≤ Y)
    (hY0 : ∀ i, |y0 i| ≤ Y) (hU : 0 < Fintype.card U) :
    |(design (C := C) p hp0.le hp1.le).E (controlMean clus (noInterference y1 y0))
        - (design (C := C) p hp0.le hp1.le).E (armTot0 clus (noInterference y1 y0))
          / (design (C := C) p hp0.le hp1.le).E (armCnt0 clus)
        - ratioLead (design (C := C) p hp0.le hp1.le) (armTot0 clus (noInterference y1 y0))
            (armCnt0 clus)|
      ≤ 2 * Y * (p * (1 - p)) * (∑ c, (clusterSize clus c : ℝ) ^ 3)
          / ((1 - p) * Fintype.card U) ^ 3
        + (4 * Y * (p * (1 - p)) * ∑ c, (clusterSize clus c : ℝ) ^ 4
          + 12 * Y * (p * (1 - p)) ^ 2 * (∑ c, (clusterSize clus c : ℝ) ^ 2) ^ 2)
          / ((1 - p) * Fintype.card U) ^ 4 := by
  have hn : (0 : ℝ) < Fintype.card U := by exact_mod_cast hU
  have h1p : 0 < 1 - p := by linarith
  have hE : (design (C := C) p hp0.le hp1.le).E (armCnt0 clus) = (1 - p) * Fintype.card U :=
    E_armCnt0 clus p hp0 hp1
  have hEpos : 0 < (design (C := C) p hp0.le hp1.le).E (armCnt0 clus) := by rw [hE]; positivity
  have hR : (design (C := C) p hp0.le hp1.le).E (armTot0 clus (noInterference y1 y0))
      / (design (C := C) p hp0.le hp1.le).E (armCnt0 clus)
      = (1 / (Fintype.card U : ℝ)) * ∑ i, y0 i := by
    rw [E_armTot0_noInterference clus y1 y0 p hp0 hp1, hE]
    field_simp
  have hm : |(1 / (Fintype.card U : ℝ)) * ∑ i, y0 i| ≤ Y := by
    have : |∑ i, y0 i| ≤ Fintype.card U * Y :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hY0 i).trans (by simp))
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / Fintype.card U), one_div,
      inv_mul_le_iff₀ hn]
    exact this
  have hμ : ∀ i d, |noInterference y1 y0 i d| ≤ Y := fun i d => by
    unfold noInterference; split_ifs
    · exact hY1 i
    · exact hY0 i
  have hc : ∀ z, |controlMean clus (noInterference y1 y0) z
      - (design (C := C) p hp0.le hp1.le).E (armTot0 clus (noInterference y1 y0))
        / (design (C := C) p hp0.le hp1.le).E (armCnt0 clus)| ≤ 2 * Y := fun z => by
    rw [hR]
    exact (abs_sub _ _).trans (by linarith [abs_controlMean_le clus _ Y hY hμ z])
  have hbound := abs_E_ratio_sub_lead_le3 (design (C := C) p hp0.le hp1.le) _ _ _ hEpos
    (controlMean_mul_armCnt0 clus (noInterference y1 y0)) (2 * Y) hc
  rw [hR, hE] at hbound
  set nn : C → ℝ := fun c => (clusterSize clus c : ℝ)
  set g : C → ℝ := clusterTotal clus fun i => y0 i - (1 / (Fintype.card U : ℝ)) * ∑ j, y0 j
  have hg : ∀ c, |g c| ≤ 2 * Y * nn c := fun c =>
    abs_clusterTotal_le clus _ (2 * Y) (fun i => (abs_sub _ _).trans (by linarith [hY0 i])) c
  have hnn : ∀ c, 0 ≤ nn c := fun c => Nat.cast_nonneg _
  have e3 : (fun z => (armTot0 clus (noInterference y1 y0) z
        - (1 / (Fintype.card U : ℝ)) * (∑ i, y0 i) * armCnt0 clus z)
        * (armCnt0 clus z - (1 - p) * Fintype.card U) ^ 2)
      = fun z => -(coinSum p g univ z * coinSum p nn univ z ^ 2) := by
    funext z; rw [armTot0_sub clus y1 y0 p hU z, armCnt0_sub clus p z]; ring
  have e4 : (fun z => (armTot0 clus (noInterference y1 y0) z
        - (1 / (Fintype.card U : ℝ)) * (∑ i, y0 i) * armCnt0 clus z)
        * (armCnt0 clus z - (1 - p) * Fintype.card U) ^ 3)
      = fun z => coinSum p g univ z * coinSum p nn univ z ^ 3 := by
    funext z; rw [armTot0_sub clus y1 y0 p hU z, armCnt0_sub clus p z]; ring
  have e5 : (fun z => (armCnt0 clus z - (1 - p) * Fintype.card U) ^ 4)
      = fun z => coinSum p nn univ z ^ 4 := by
    funext z; rw [armCnt0_sub clus p z]; ring
  rw [e3, e4, e5, FiniteDesign.E_neg, abs_neg] at hbound
  have b3 := abs_E_coinSum_mul_sq_le p hp0 hp1 g nn (2 * Y) hg
  have b4 := abs_E_coinSum_mul_cube_le p hp0 hp1 g nn (2 * Y) hg hnn
  have b5 := E_coinSum_pow_four_le p hp0 hp1 nn hnn
  rw [hR]
  refine hbound.trans ?_
  have t3 := div_le_div_of_nonneg_right b3
    (by positivity : (0 : ℝ) ≤ ((1 - p) * Fintype.card U) ^ 3)
  have t4 := div_le_div_of_nonneg_right b4
    (by positivity : (0 : ℝ) ≤ ((1 - p) * Fintype.card U) ^ 4)
  have t5 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left b5 (by positivity :
    (0 : ℝ) ≤ 2 * Y)) (by positivity : (0 : ℝ) ≤ ((1 - p) * Fintype.card U) ^ 4)
  calc _ ≤ p * (1 - p) * (2 * Y) * (∑ c, nn c ^ 3) / ((1 - p) * Fintype.card U) ^ 3
        + (p * (1 - p) * (2 * Y) * ∑ c, nn c ^ 4
          + 3 * (p * (1 - p)) ^ 2 * (2 * Y) * (∑ c, nn c ^ 2) ^ 2)
          / ((1 - p) * Fintype.card U) ^ 4
        + 2 * Y * (p * (1 - p) * ∑ c, nn c ^ 4 + 3 * (p * (1 - p)) ^ 2 * (∑ c, nn c ^ 2) ^ 2)
          / ((1 - p) * Fintype.card U) ^ 4 := add_le_add (add_le_add t3 t4) t5
    _ = _ := by simp only [nn]; ring

end Arms

/-! ### The difference in means -/

section Main

variable {U C : Type*} [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C]
variable (clus : U → C) (y1 y0 : U → ℝ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)

/-- The [third-order remainder bound of one arm](goal),
`2Yσ² S₃/(πn)³ + (4Yσ² S₄ + 12Yσ⁴ S₂²)/(πn)⁴` with `S_k = ∑ₖ nₖᵏ`, for [an arm
probability](hyp:π). -/
noncomputable def armRem (Y σ2 π n S2 S3 S4 : ℝ) : ℝ :=
  2 * Y * σ2 * S3 / (π * n) ^ 3 + (4 * Y * σ2 * S4 + 12 * Y * σ2 ^ 2 * S2 ^ 2) / (π * n) ^ 4

omit [DecidableEq U] in
/-- **The leading term is leading.** With no interference under Bernoulli(`p`) cluster
randomization, [outcomes bounded by `Y`](hyp:hY1,hY0), [a nonempty population](hyp:hU) and
[`q = (1 − p)^{K'} + p^{K'} < 1`](hyp:hq), [`E[DIM | both arms nonempty] − τ − hajekLead` is at
most the two arms' third-order remainders plus `Y q + 2Y q/(1 − q)`](goal). The remainders are
`O((s/n) H + H²)` (`hajek_dim_lead_le_div_K_sq`). -/
theorem hajek_dim_lead_le (Y : ℝ) (hY : 0 ≤ Y) (hY1 : ∀ i, |y1 i| ≤ Y)
    (hY0 : ∀ i, |y0 i| ≤ Y) (hU : 0 < Fintype.card U)
    (hq : (1 - p) ^ (univ.image clus).card + p ^ (univ.image clus).card < 1) :
    |condE (design (C := C) p hp0.le hp1.le) (BothArms clus) (dim clus (noInterference y1 y0))
        - gate (noInterference y1 y0) - hajekLead clus y1 y0 p|
      ≤ armRem Y (p * (1 - p)) p (Fintype.card U) (∑ c, (clusterSize clus c : ℝ) ^ 2)
          (∑ c, (clusterSize clus c : ℝ) ^ 3) (∑ c, (clusterSize clus c : ℝ) ^ 4)
        + armRem Y (p * (1 - p)) (1 - p) (Fintype.card U) (∑ c, (clusterSize clus c : ℝ) ^ 2)
          (∑ c, (clusterSize clus c : ℝ) ^ 3) (∑ c, (clusterSize clus c : ℝ) ^ 4)
        + Y * ((1 - p) ^ (univ.image clus).card + p ^ (univ.image clus).card)
        + 2 * Y * ((1 - p) ^ (univ.image clus).card + p ^ (univ.image clus).card)
          / (1 - ((1 - p) ^ (univ.image clus).card + p ^ (univ.image clus).card)) := by
  set D := design (C := C) p hp0.le hp1.le
  set μ := noInterference y1 y0
  set q := (1 - p) ^ (univ.image clus).card + p ^ (univ.image clus).card
  set P := D.Pr (BothArms clus)
  have hμ : ∀ i d, |μ i d| ≤ Y := fun i d => by
    simp only [μ, noInterference]; split_ifs
    · exact hY1 i
    · exact hY0 i
  have hqP : 1 - P ≤ q := pr_not_bothArms_le clus p hp0 hp1
  have hP : 0 < P := by linarith
  have hP1 : P ≤ 1 := D.Pr_le_one _
  have h1 := hajek_treated_lead_le clus y1 y0 p hp0 hp1 Y hY hY1 hY0 hU
  have h0 := hajek_control_lead_le clus y1 y0 p hp0 hp1 Y hY hY1 hY0 hU
  have hmeans : |D.E (fun z => treatedMean clus μ z - controlMean clus μ z)
      - gate μ - hajekLead clus y1 y0 p|
      ≤ armRem Y (p * (1 - p)) p (Fintype.card U) (∑ c, (clusterSize clus c : ℝ) ^ 2)
          (∑ c, (clusterSize clus c : ℝ) ^ 3) (∑ c, (clusterSize clus c : ℝ) ^ 4)
        + armRem Y (p * (1 - p)) (1 - p) (Fintype.card U) (∑ c, (clusterSize clus c : ℝ) ^ 2)
          (∑ c, (clusterSize clus c : ℝ) ^ 3) (∑ c, (clusterSize clus c : ℝ) ^ 4) := by
    rw [← E_tauHat_noInterference clus y1 y0 p hp0 hp1 hU,
      ← lead_noInterference clus y1 y0 p hp0 hp1 hU, FiniteDesign.E_sub,
      E_tauHat_eq_ratios clus μ p hp0 hp1 hU]
    unfold hajekLeadGen armRem
    calc _ = |(D.E (treatedMean clus μ) - D.E (armTot1 clus μ) / D.E (armCnt1 clus)
            - ratioLead D (armTot1 clus μ) (armCnt1 clus))
          - (D.E (controlMean clus μ) - D.E (armTot0 clus μ) / D.E (armCnt0 clus)
            - ratioLead D (armTot0 clus μ) (armCnt0 clus))| := by congr 1; ring
      _ ≤ _ := (abs_sub _ _).trans (add_le_add h1 h0)
  have hdim := abs_E_dim_sub_le clus μ D Y hY hμ
  have hcond := abs_condE_dim_sub_le clus μ D Y hY hμ hP
  have hfrac : 2 * Y * (1 - P) / P ≤ 2 * Y * q / (1 - q) := by
    rw [div_le_div_iff₀ hP (by linarith)]
    nlinarith
  calc _ = |(condE D (BothArms clus) (dim clus μ) - D.E (dim clus μ))
          + (D.E (dim clus μ) - D.E (fun z => treatedMean clus μ z - controlMean clus μ z))
          + (D.E (fun z => treatedMean clus μ z - controlMean clus μ z) - gate μ
            - hajekLead clus y1 y0 p)| := by congr 1; ring
    _ ≤ _ := by
      refine (abs_add_le _ _).trans ?_
      have := abs_add_le (condE D (BothArms clus) (dim clus μ) - D.E (dim clus μ))
        (D.E (dim clus μ) - D.E (fun z => treatedMean clus μ z - controlMean clus μ z))
      nlinarith

/-- One arm's remainder is `O(1/n²)` when [cluster sizes are at most `s`](hyp:h2,h3,h4). -/
lemma armRem_le (Y σ2 π n s S2 S3 S4 : ℝ) (hY : 0 ≤ Y) (hσ : 0 ≤ σ2) (hπ : 0 < π)
    (hn : 1 ≤ n) (hS2 : 0 ≤ S2) (h2 : S2 ≤ s * n) (h3 : S3 ≤ s ^ 2 * n) (h4 : S4 ≤ s ^ 3 * n) :
    armRem Y σ2 π n S2 S3 S4
      ≤ (2 * Y * σ2 * s ^ 2 / π ^ 3 + 4 * Y * σ2 * s ^ 3 / π ^ 4
          + 12 * Y * σ2 ^ 2 * s ^ 2 / π ^ 4) / n ^ 2 := by
  have hn0 : 0 < n := by linarith
  have hs : 0 ≤ s * n := hS2.trans h2
  have hs0 : 0 ≤ s := nonneg_of_mul_nonneg_left hs hn0
  unfold armRem
  have t1 : 2 * Y * σ2 * S3 / (π * n) ^ 3 ≤ 2 * Y * σ2 * s ^ 2 / π ^ 3 / n ^ 2 := by
    calc _ ≤ 2 * Y * σ2 * (s ^ 2 * n) / (π * n) ^ 3 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by positivity))
            (by positivity)
      _ = _ := by field_simp
  have t2 : 4 * Y * σ2 * S4 / (π * n) ^ 4 ≤ 4 * Y * σ2 * s ^ 3 / π ^ 4 / n ^ 2 := by
    calc _ ≤ 4 * Y * σ2 * (s ^ 3 * n) / (π * n) ^ 4 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (by positivity))
            (by positivity)
      _ = 4 * Y * σ2 * s ^ 3 / π ^ 4 / n ^ 2 / n := by field_simp
      _ ≤ _ := div_le_self (by positivity) hn
  have t3 : 12 * Y * σ2 ^ 2 * S2 ^ 2 / (π * n) ^ 4 ≤ 12 * Y * σ2 ^ 2 * s ^ 2 / π ^ 4 / n ^ 2 := by
    calc _ ≤ 12 * Y * σ2 ^ 2 * (s * n) ^ 2 / (π * n) ^ 4 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hS2 h2 2) (by positivity)) (by positivity)
      _ = _ := by field_simp
  have e1 : (4 * Y * σ2 * S4 + 12 * Y * σ2 ^ 2 * S2 ^ 2) / (π * n) ^ 4
      = 4 * Y * σ2 * S4 / (π * n) ^ 4 + 12 * Y * σ2 ^ 2 * S2 ^ 2 / (π * n) ^ 4 := add_div _ _ _
  have e2 : (2 * Y * σ2 * s ^ 2 / π ^ 3 + 4 * Y * σ2 * s ^ 3 / π ^ 4
        + 12 * Y * σ2 ^ 2 * s ^ 2 / π ^ 4) / n ^ 2
      = 2 * Y * σ2 * s ^ 2 / π ^ 3 / n ^ 2 + 4 * Y * σ2 * s ^ 3 / π ^ 4 / n ^ 2
        + 12 * Y * σ2 ^ 2 * s ^ 2 / π ^ 4 / n ^ 2 := by ring
  rw [e1, e2]
  linarith

/-- The [constant of the `O(1/K²)` remainder](goal) for [arm probability `p`](hyp:p), [outcome
bound `Y`](hyp:Y) and [cluster size bound `s`](hyp:s). -/
noncomputable def leadConst (p Y s : ℝ) : ℝ :=
  (2 * Y * (p * (1 - p)) * s ^ 2 / p ^ 3 + 4 * Y * (p * (1 - p)) * s ^ 3 / p ^ 4
      + 12 * Y * (p * (1 - p)) ^ 2 * s ^ 2 / p ^ 4)
    + (2 * Y * (p * (1 - p)) * s ^ 2 / (1 - p) ^ 3 + 4 * Y * (p * (1 - p)) * s ^ 3 / (1 - p) ^ 4
      + 12 * Y * (p * (1 - p)) ^ 2 * s ^ 2 / (1 - p) ^ 4)

omit [DecidableEq U] in
/-- **The remainder is `O(1/K²)`.** With no interference, [outcomes bounded by
`Y`](hyp:hY1,hY0) and [clusters of at most `s` units](hyp:hs), [`E[DIM | both arms nonempty]`
is `τ + hajekLead` up to `leadConst p Y s / K'²` plus the exponentially small
`Y q + 2Y q/(1 − q)`](goal), where `K'` is the number of nonempty clusters and [`q = (1 − p)^{K'}
+ p^{K'} < 1`](hyp:hq). Since `hajekLead` is of order `H ≈ 1/K` (`abs_hajekLead_le`), it is the
leading term. -/
theorem hajek_dim_lead_le_div_K_sq (Y : ℝ) (hY : 0 ≤ Y) (hY1 : ∀ i, |y1 i| ≤ Y)
    (hY0 : ∀ i, |y0 i| ≤ Y) (hU : 0 < Fintype.card U) (s : ℕ)
    (hs : ∀ c, clusterSize clus c ≤ s)
    (hq : (1 - p) ^ (univ.image clus).card + p ^ (univ.image clus).card < 1) :
    |condE (design (C := C) p hp0.le hp1.le) (BothArms clus) (dim clus (noInterference y1 y0))
        - gate (noInterference y1 y0) - hajekLead clus y1 y0 p|
      ≤ leadConst p Y s / ((univ.image clus).card : ℝ) ^ 2
        + Y * ((1 - p) ^ (univ.image clus).card + p ^ (univ.image clus).card)
        + 2 * Y * ((1 - p) ^ (univ.image clus).card + p ^ (univ.image clus).card)
          / (1 - ((1 - p) ^ (univ.image clus).card + p ^ (univ.image clus).card)) := by
  have hn : (1 : ℝ) ≤ Fintype.card U := by exact_mod_cast hU
  have h1p : 0 < 1 - p := by linarith
  have hK : 0 < (univ.image clus).card := by
    obtain ⟨i⟩ : Nonempty U := Fintype.card_pos_iff.mp hU
    exact Finset.card_pos.mpr ⟨clus i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  have hKn : ((univ.image clus).card : ℝ) ≤ Fintype.card U := by
    exact_mod_cast (Finset.card_image_le).trans (le_of_eq Finset.card_univ)
  have hK' : (0 : ℝ) < (univ.image clus).card := by exact_mod_cast hK
  set nn : C → ℝ := fun c => (clusterSize clus c : ℝ)
  have hnn : ∀ c, 0 ≤ nn c := fun c => Nat.cast_nonneg _
  have hns : ∀ c, nn c ≤ s := fun c => by simp only [nn]; exact_mod_cast hs c
  have hsum1 : ∑ c, nn c = Fintype.card U := by
    have := Finset.card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := clus)
      (fun _ _ => Finset.mem_univ _)
    simp only [nn, clusterSize]
    exact_mod_cast this.symm
  have hS2 : 0 ≤ ∑ c, nn c ^ 2 := Finset.sum_nonneg fun c _ => sq_nonneg _
  have h2 : ∑ c, nn c ^ 2 ≤ s * Fintype.card U := by
    rw [← hsum1, Finset.mul_sum]
    exact Finset.sum_le_sum fun c _ => by nlinarith [hnn c, hns c]
  have h3 : ∑ c, nn c ^ 3 ≤ (s : ℝ) ^ 2 * Fintype.card U := by
    rw [← hsum1, Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ => ?_
    have := hnn c; have := hns c
    have : nn c ^ 2 ≤ (s : ℝ) ^ 2 := pow_le_pow_left₀ (hnn c) (hns c) 2
    nlinarith
  have h4 : ∑ c, nn c ^ 4 ≤ (s : ℝ) ^ 3 * Fintype.card U := by
    rw [← hsum1, Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ => ?_
    have : nn c ^ 3 ≤ (s : ℝ) ^ 3 := pow_le_pow_left₀ (hnn c) (hns c) 3
    have := hnn c
    nlinarith
  have hs2 := sigma2_pos p hp0 hp1
  have r1 := armRem_le Y (p * (1 - p)) p (Fintype.card U) s _ _ _ hY hs2.le hp0 hn hS2 h2 h3 h4
  have r0 := armRem_le Y (p * (1 - p)) (1 - p) (Fintype.card U) s _ _ _ hY hs2.le h1p hn hS2 h2
    h3 h4
  have hmain := hajek_dim_lead_le clus y1 y0 p hp0 hp1 Y hY hY1 hY0 hU hq
  have hc0 : 0 ≤ leadConst p Y s := by unfold leadConst; positivity
  have hnK : leadConst p Y s / (Fintype.card U : ℝ) ^ 2
      ≤ leadConst p Y s / ((univ.image clus).card : ℝ) ^ 2 :=
    div_le_div_of_nonneg_left hc0 (by positivity) (pow_le_pow_left₀ hK'.le hKn 2)
  have hsum : armRem Y (p * (1 - p)) p (Fintype.card U) (∑ c, nn c ^ 2) (∑ c, nn c ^ 3)
        (∑ c, nn c ^ 4)
      + armRem Y (p * (1 - p)) (1 - p) (Fintype.card U) (∑ c, nn c ^ 2) (∑ c, nn c ^ 3)
        (∑ c, nn c ^ 4) ≤ leadConst p Y s / (Fintype.card U : ℝ) ^ 2 := by
    refine (add_le_add r1 r0).trans (le_of_eq ?_)
    unfold leadConst
    ring
  linarith

end Main

end ExperimentLib
