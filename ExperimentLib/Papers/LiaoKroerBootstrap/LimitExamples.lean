module

public import ExperimentLib.Optimization.ConeQuadratic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Liao and Kroer (2024): closed forms of the limit law

The limit of the multipliers of a sampled pacing equilibrium is `h(G)`, where `G` is normal and
`h(g) = coneArgmin H A B g` projects `-H⁻¹ g` onto a cone. Here `A` holds the unpaced buyers with
leftover budget (`I_{=>}`) and `B` the unpaced buyers without (`I_{==}`). This file proves the
closed forms of `h(g)`, for each value `g`.

## Main results

* `coneArgmin_eq_one`: one degenerate buyer (Example 1).
* `coneArgmin_eq_none`: no degenerate buyer (Example 5).
* `coneArgmin_eq_two`: two degenerate buyers (Example 6).
* `coneArgmin_eq_candidate`, `sum_candidates_eq`, `ae_sum_candidates_eq`: the combinatorial form
  (Equation (24)). The printed sum counts tied candidates more than once.

## References

* [liao2024bootstrapping] Liao and Kroer, "Bootstrapping Fisher Market Equilibrium and First-Price
  Pacing Equilibrium" (arXiv:2402.02303), Section 4.1 and Appendix A.6.
-/

@[expose] public section

open Matrix MeasureTheory ExperimentLib.Optimization

namespace ExperimentLib.LiaoKroerBootstrap

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℝ}

/-- The entries of `D = Diag(H⁻¹)^(1/2)`. -/
noncomputable def hessScale (H : Matrix ι ι ℝ) (i : ι) : ℝ := √(H⁻¹ i i)

/-- The entries of `ρ = D⁻¹ H⁻¹ D⁻¹`. -/
noncomputable def hessCorr (H : Matrix ι ι ℝ) (i k : ι) : ℝ :=
  H⁻¹ i k / (hessScale H i * hessScale H k)

/-- The entries of `Z = -D⁻¹ H⁻¹ g`. -/
noncomputable def stdScore (H : Matrix ι ι ℝ) (g : ι → ℝ) (i : ι) : ℝ :=
  -((H⁻¹ *ᵥ g) i / hessScale H i)

theorem hessScale_pos (hH : H.PosDef) (i : ι) : 0 < hessScale H i :=
  Real.sqrt_pos.mpr hH.inv.diag_pos

theorem hessScale_sq (hH : H.PosDef) (i : ι) : hessScale H i ^ 2 = H⁻¹ i i :=
  Real.sq_sqrt hH.inv.diag_pos.le

theorem scale_mul_stdScore (hH : H.PosDef) (g : ι → ℝ) (i : ι) :
    hessScale H i * stdScore H g i = -(H⁻¹ *ᵥ g) i := by
  have := (hessScale_pos hH i).ne'
  rw [stdScore]; field_simp

theorem inv_eq_corr (hH : H.PosDef) (i k : ι) :
    H⁻¹ i k = hessCorr H i k * (hessScale H i * hessScale H k) := by
  have := (hessScale_pos hH i).ne'
  have := (hessScale_pos hH k).ne'
  rw [hessCorr]; field_simp

theorem hessCorr_self (hH : H.PosDef) (i : ι) : hessCorr H i i = 1 := by
  have := (hessScale_pos hH i).ne'
  rw [hessCorr, ← hessScale_sq hH, sq, div_self (mul_ne_zero this this)]

theorem hessCorr_comm (hH : H.PosDef) (i k : ι) : hessCorr H i k = hessCorr H k i := by
  have h : H⁻¹ k i = H⁻¹ i k := by simpa using hH.inv.1.apply i k
  rw [hessCorr, hessCorr, h, mul_comm (hessScale H i)]

/-- [The normalized entries lie strictly between `-1` and `1`](goal). -/
theorem hessCorr_sq_lt_one (hH : H.PosDef) {i k : ι} (hik : i ≠ k) : hessCorr H i k ^ 2 < 1 := by
  set ρ := hessCorr H i k with hρ
  have h1 := hessScale_pos hH i
  have h2 := hessScale_pos hH k
  set z : ι → ℝ := Pi.single i (ρ / hessScale H i) - Pi.single k (1 / hessScale H k) with hz
  have hz0 : z ≠ 0 := fun h => by
    have := congrFun h k
    simp [hz, hik.symm, h2.ne'] at this
  have h3 := quad_pos hH.inv hz0
  have h4 : z ⬝ᵥ H⁻¹ *ᵥ z = 1 - ρ ^ 2 := by
    have e1 := inv_eq_corr hH i i
    have e2 := inv_eq_corr hH k k
    have e3 := inv_eq_corr hH i k
    have e4 := inv_eq_corr hH k i
    rw [hessCorr_self hH] at e1 e2
    rw [hessCorr_comm hH k i] at e4
    rw [hz, mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct]
    simp only [single_dotProduct, mulVec_single, Pi.smul_apply, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, Matrix.col_apply, e1, e2, e3, e4, ← hρ]
    field_simp
    ring
  linarith

/-- The point with gradient `-m`. -/
theorem gradient_eq_neg (hH : H.PosDef) (g m : ι → ℝ) :
    g + H *ᵥ (-(H⁻¹ *ᵥ (g + m))) = -m := by
  rw [mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hH.isUnit),
    one_mulVec]
  abel

/-- [A solution from its multipliers](goal): if `m ≥ 0` is supported on the constraints that bind at
the feasible point `-H⁻¹ (g + m)`, that point is the solution. -/
theorem eq_coneArgmin_of_multiplier (hH : H.PosDef) {B : Set ι} {g m : ι → ℝ}
    (hm : ∀ i ∉ B, m i = 0) (hm0 : ∀ i, 0 ≤ m i) (hf : ∀ i ∈ B, (-(H⁻¹ *ᵥ (g + m))) i ≤ 0)
    (hc : ∀ i ∈ B, (-(H⁻¹ *ᵥ (g + m))) i < 0 → m i = 0) :
    coneArgmin H ∅ B g = -(H⁻¹ *ᵥ (g + m)) := by
  refine (IsConeArgmin.eq_coneArgmin hH ((isConeArgmin_iff hH).mpr
    ⟨⟨fun _ h => absurd h (Set.notMem_empty _), hf⟩, fun i _ hi => ?_, fun i _ hi =>
      ⟨?_, fun h => ?_⟩⟩)).symm <;> rw [gradient_eq_neg hH, Pi.neg_apply]
  · rw [hm i hi, neg_zero]
  · exact neg_nonpos.mpr (hm0 i)
  · rw [hc i hi h, neg_zero]

/-- **Example 1.** Let [`H` be positive definite](hyp:hH), with no buyer in `I_{=>}` and one buyer
`a` in `I_{==}`. [If `Z_a < 0`, then `h(g) = -H⁻¹ g`; if `Z_a ≥ 0`, then `h(g)_a = 0` and `h(g)_i =
D_i (Z_i - ρ_{ai} Z_a)` for the other buyers](goal). -/
theorem coneArgmin_eq_one (hH : H.PosDef) (a : ι) (g : ι → ℝ) :
    (stdScore H g a < 0 → coneArgmin H ∅ {a} g = -(H⁻¹ *ᵥ g)) ∧
      (0 ≤ stdScore H g a → coneArgmin H ∅ {a} g = fun i => if i = a then 0 else
        hessScale H i * (stdScore H g i - hessCorr H a i * stdScore H g a)) := by
  have hD := hessScale_pos hH a
  constructor
  · intro hZ
    have h1 := eq_coneArgmin_of_multiplier hH (B := {a}) (g := g) (m := 0) (fun _ _ => rfl)
      (fun _ => le_rfl) ?_ fun _ _ _ => rfl
    · rwa [add_zero] at h1
    · rintro i rfl
      rw [add_zero, Pi.neg_apply, ← scale_mul_stdScore hH]
      exact mul_nonpos_of_nonneg_of_nonpos hD.le hZ.le
  · intro hZ
    set m : ι → ℝ := Pi.single a (stdScore H g a / hessScale H a) with hm
    have key : ∀ i, (-(H⁻¹ *ᵥ (g + m))) i =
        hessScale H i * (stdScore H g i - hessCorr H a i * stdScore H g a) := fun i => by
      rw [mulVec_add, Pi.neg_apply, Pi.add_apply, neg_add, ← scale_mul_stdScore hH, hm,
        mulVec_single]
      simp only [Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, Matrix.col_apply]
      rw [inv_eq_corr hH i a, hessCorr_comm hH i a]
      field_simp
      ring
    have h0 : (-(H⁻¹ *ᵥ (g + m))) a = 0 := by rw [key, hessCorr_self hH]; ring
    have h1 := eq_coneArgmin_of_multiplier hH (B := {a}) (g := g) (m := m)
      (fun i hi => Pi.single_eq_of_ne hi _)
      (fun i => by
        by_cases hi : i = a
        · subst hi; simpa [hm] using div_nonneg hZ hD.le
        · simp [hm, hi])
      (by rintro i rfl; exact h0.le) (by rintro i rfl h; exact absurd h0 h.ne)
    rw [h1]
    funext i
    by_cases hi : i = a
    · rw [ite_eq_left hi, hi, h0]
    · rw [ite_eq_right hi, key]

/-- [Off `S`, the solution on a face solves the equation of the block `H_{SᶜSᶜ}`](goal). -/
theorem faceArgmin_restrict (hH : H.PosDef) (S : Set ι) [DecidablePred (· ∈ S)] (g : ι → ℝ) :
    (fun i : {i // i ∉ S} => faceArgmin H S g i) =
      -((H.submatrix Subtype.val Subtype.val)⁻¹ *ᵥ fun i : {i // i ∉ S} => g i) := by
  obtain ⟨h1, h2⟩ := faceArgmin_spec hH S g
  set h := faceArgmin H S g
  set K : Matrix {i // i ∉ S} {i // i ∉ S} ℝ := H.submatrix Subtype.val Subtype.val with hK
  have hKu : IsUnit K.det :=
    (isUnit_iff_isUnit_det _).mp (hH.submatrix Subtype.val_injective).isUnit
  have h3 : K *ᵥ (fun i : {i // i ∉ S} => h i) = -fun i : {i // i ∉ S} => g i := by
    funext i
    have h4 := h2 i i.2
    have h5 : (H *ᵥ h) i = ∑ k : {k // k ∉ S}, H i k * h k := by
      refine (Finset.sum_filter_of_ne (s := Finset.univ) (p := (· ∉ S))
        fun k _ hk hkS => hk ?_).symm.trans (Finset.sum_subtype _ (by simp) _)
      rw [h1 k hkS, mul_zero]
    rw [Pi.add_apply, h5] at h4
    rw [Pi.neg_apply]
    change ∑ k : {k // k ∉ S}, H i k * h k = -g i
    linarith
  rw [← mulVec_neg, ← h3, mulVec_mulVec, nonsing_inv_mul _ hKu, one_mulVec]

/-- **Example 5.** Let [`H` be positive definite](hyp:hH), with no buyer in `I_{==}`. [Then `h(g)`
is `0` on `A = I_{=>}` and `-H̃⁻¹ g̃` on the other buyers, where `H̃` and `g̃` are the restrictions
of `H` and `g` to them, and it equals `-(P H P)⁺ g`](goal). -/
theorem coneArgmin_eq_none (hH : H.PosDef) (A : Set ι) [DecidablePred (· ∈ A)] (g : ι → ℝ) :
    (∀ i ∈ A, coneArgmin H A ∅ g i = 0) ∧
      (fun i : {i // i ∉ A} => coneArgmin H A ∅ g i) =
        -((H.submatrix Subtype.val Subtype.val)⁻¹ *ᵥ fun i : {i // i ∉ A} => g i) ∧
      coneArgmin H A ∅ g = -(moorePenrose (coordProj Aᶜ * H * coordProj Aᶜ) *ᵥ g) := by
  have h : coneArgmin H A ∅ g = faceArgmin H A g :=
    ((isConeArgmin_faceArgmin hH A g).eq_coneArgmin hH).symm
  refine ⟨?_, ?_, coneArgmin_empty_right hH A g⟩
  · rw [h]; exact (faceArgmin_spec hH A g).1
  · rw [h]; exact faceArgmin_restrict hH A g

/-- The case of Example 6 in which only the constraint of `a` binds. -/
theorem coneArgmin_eq_two_aux (hH : H.PosDef) {a c : ι} (hac : a ≠ c) (g : ι → ℝ)
    (hZ : 0 ≤ stdScore H g a) (hZ' : stdScore H g c - hessCorr H a c * stdScore H g a < 0) :
    coneArgmin H ∅ {a, c} g = fun i => if i = a then 0 else
      hessScale H i * (stdScore H g i - hessCorr H a i * stdScore H g a) := by
  have h1 := (coneArgmin_eq_one hH a g).2 hZ
  rw [← h1]
  obtain ⟨h2, h3, h4⟩ := (isConeArgmin_iff hH).mp (isConeArgmin_coneArgmin hH ∅ {a} g)
  have hc : coneArgmin H ∅ {a} g c ≤ 0 := by
    rw [h1]
    simp only [ite_eq_right hac.symm]
    exact mul_nonpos_of_nonneg_of_nonpos (hessScale_pos hH c).le hZ'.le
  have hca : c ∉ ({a} : Set ι) := fun h => hac h.symm
  refine (IsConeArgmin.eq_coneArgmin hH ((isConeArgmin_iff hH).mpr ⟨⟨h2.1, ?_⟩, ?_, ?_⟩)).symm
  · rintro i (rfl | rfl)
    · exact h2.2 _ rfl
    · exact hc
  · intro i hi hi'
    exact h3 i hi fun h => hi' (Or.inl h)
  · rintro i hi (rfl | rfl)
    · exact h4 _ hi rfl
    · have := h3 i hi hca
      exact ⟨this.le, fun _ => this⟩

/-- **Example 6.** Let [`H` be positive definite](hyp:hH), with no buyer in `I_{=>}` and [two buyers
`a ≠ c`](hyp:hac) in `I_{==}`. [The four cases of the closed form](goal): neither constraint binds,
only that of `a`, only that of `c`, or both. -/
theorem coneArgmin_eq_two (hH : H.PosDef) {a c : ι} (hac : a ≠ c) (g : ι → ℝ) :
    (stdScore H g a < 0 ∧ stdScore H g c < 0 → coneArgmin H ∅ {a, c} g = -(H⁻¹ *ᵥ g)) ∧
    (0 ≤ stdScore H g a ∧ stdScore H g c - hessCorr H a c * stdScore H g a < 0 →
      coneArgmin H ∅ {a, c} g = fun i => if i = a then 0 else
        hessScale H i * (stdScore H g i - hessCorr H a i * stdScore H g a)) ∧
    (0 ≤ stdScore H g c ∧ stdScore H g a - hessCorr H c a * stdScore H g c < 0 →
      coneArgmin H ∅ {a, c} g = fun i => if i = c then 0 else
        hessScale H i * (stdScore H g i - hessCorr H c i * stdScore H g c)) ∧
    (¬(stdScore H g a < 0 ∧ stdScore H g c < 0) →
      ¬(0 ≤ stdScore H g a ∧ stdScore H g c - hessCorr H a c * stdScore H g a < 0) →
      ¬(0 ≤ stdScore H g c ∧ stdScore H g a - hessCorr H c a * stdScore H g c < 0) →
      coneArgmin H ∅ {a, c} g a = 0 ∧ coneArgmin H ∅ {a, c} g c = 0 ∧
        (fun i : {i // i ∉ ({a, c} : Set ι)} => coneArgmin H ∅ {a, c} g i) =
          -((H.submatrix Subtype.val Subtype.val)⁻¹ *ᵥ
            fun i : {i // i ∉ ({a, c} : Set ι)} => g i)) := by
  have hDa := hessScale_pos hH a
  have hDc := hessScale_pos hH c
  refine ⟨?_, fun h => coneArgmin_eq_two_aux hH hac g h.1 h.2, fun h => ?_, ?_⟩
  · rintro ⟨h1, h2⟩
    have h3 := eq_coneArgmin_of_multiplier hH (B := {a, c}) (g := g) (m := 0) (fun _ _ => rfl)
      (fun _ => le_rfl) ?_ fun _ _ _ => rfl
    · rwa [add_zero] at h3
    · rintro i (rfl | rfl) <;> rw [add_zero, Pi.neg_apply, ← scale_mul_stdScore hH]
      · exact mul_nonpos_of_nonneg_of_nonpos hDa.le h1.le
      · exact mul_nonpos_of_nonneg_of_nonpos hDc.le h2.le
  · rw [Set.pair_comm]; exact coneArgmin_eq_two_aux hH hac.symm g h.1 h.2
  · intro h1 h2 h3
    set x := stdScore H g a with hx
    set y := stdScore H g c with hy
    set ρ := hessCorr H a c with hρ
    rw [hessCorr_comm hH c a, ← hρ] at h3
    have hρ1 : ρ ^ 2 < 1 := hessCorr_sq_lt_one hH hac
    have hq : 0 < 1 - ρ ^ 2 := by linarith
    -- both multipliers are nonnegative
    have hneg : ∀ {r p q : ℝ}, r ^ 2 < 1 → 0 ≤ p → q < 0 → 0 ≤ q - r * p → 0 ≤ p - r * q := by
      intro r p q hr hp hq h
      rcases le_total 0 r with h0 | h0
      · nlinarith [mul_nonneg h0 hp]
      · nlinarith [mul_nonneg (neg_nonneg.mpr h0) h, mul_nonneg hp (sub_nonneg.mpr hr.le)]
    have hxy : 0 ≤ x - ρ * y ∧ 0 ≤ y - ρ * x := by
      by_cases hx0 : 0 ≤ x
      · have e1 : 0 ≤ y - ρ * x := by
          by_contra h; exact h2 ⟨hx0, not_le.mp h⟩
        refine ⟨?_, e1⟩
        by_cases hy0 : 0 ≤ y
        · by_contra h; exact h3 ⟨hy0, not_le.mp h⟩
        · exact hneg hρ1 hx0 (not_le.mp hy0) e1
      · have hy0 : 0 ≤ y := by
          by_contra h; exact h1 ⟨not_le.mp hx0, not_le.mp h⟩
        have e1 : 0 ≤ x - ρ * y := by
          by_contra h; exact h3 ⟨hy0, not_le.mp h⟩
        exact ⟨e1, hneg hρ1 hy0 (not_le.mp hx0) e1⟩
    set ma := (x - ρ * y) / (hessScale H a * (1 - ρ ^ 2)) with hma
    set mc := (y - ρ * x) / (hessScale H c * (1 - ρ ^ 2)) with hmc
    set m : ι → ℝ := Pi.single a ma + Pi.single c mc with hm
    have ha1 : m a = ma := by simp [hm, hac]
    have hc1 : m c = mc := by simp [hm, hac.symm]
    have ho : ∀ i, i ∉ ({a, c} : Set ι) → m i = 0 := fun i hi => by
      have e1 : i ≠ a := fun h => hi (Or.inl h)
      have e2 : i ≠ c := fun h => hi (Or.inr h)
      simp [hm, e1, e2]
    have key : ∀ i, (-(H⁻¹ *ᵥ (g + m))) i =
        hessScale H i * stdScore H g i - (H⁻¹ i a * ma + H⁻¹ i c * mc) := fun i => by
      rw [mulVec_add, Pi.neg_apply, Pi.add_apply, neg_add, ← scale_mul_stdScore hH, hm, mulVec_add,
        mulVec_single, mulVec_single]
      simp only [Pi.add_apply, Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
        Matrix.col_apply]
      ring
    have hza : (-(H⁻¹ *ᵥ (g + m))) a = 0 := by
      rw [key, inv_eq_corr hH a a, inv_eq_corr hH a c, hessCorr_self hH, ← hρ, ← hx, hma, hmc]
      field_simp
      ring
    have hzc : (-(H⁻¹ *ᵥ (g + m))) c = 0 := by
      rw [key, inv_eq_corr hH c c, inv_eq_corr hH c a, hessCorr_self hH, hessCorr_comm hH c a, ← hρ,
        ← hy, hma, hmc]
      field_simp
      ring
    have h4 := eq_coneArgmin_of_multiplier hH (B := {a, c}) (g := g) (m := m) ho
      (fun i => by
        by_cases hi : i ∈ ({a, c} : Set ι)
        · rcases hi with rfl | rfl
          · rw [ha1]; exact div_nonneg hxy.1 (mul_nonneg hDa.le hq.le)
          · rw [hc1]; exact div_nonneg hxy.2 (mul_nonneg hDc.le hq.le)
        · rw [ho i hi])
      (by rintro i (rfl | rfl); exacts [hza.le, hzc.le])
      (by rintro i (rfl | rfl) h; exacts [absurd hza h.ne, absurd hzc h.ne])
    have h5 : coneArgmin H ∅ {a, c} g = faceArgmin H {a, c} g := by
      rw [h4]
      refine eq_faceArgmin hH (by rintro i (rfl | rfl); exacts [hza, hzc]) fun i hi => ?_
      rw [gradient_eq_neg hH, Pi.neg_apply, ho i hi, neg_zero]
    refine ⟨by rw [h4, hza], by rw [h4, hzc], ?_⟩
    rw [h5]
    exact faceArgmin_restrict hH _ g

/-! ### The combinatorial form -/

/-- The matrix `Γ` whose rows are the unit vectors of the buyers in `S`. -/
def rowSelect (S : Finset ι) : Matrix S ι ℝ := Matrix.of fun i k => if (i : ι) = k then 1 else 0

/-- The projection `P = I - H⁻¹ Γᵀ (Γ H⁻¹ Γᵀ)⁻¹ Γ`. -/
noncomputable def candidateProj (H : Matrix ι ι ℝ) (S : Finset ι) : Matrix ι ι ℝ :=
  1 - H⁻¹ * (rowSelect S)ᵀ * (rowSelect S * H⁻¹ * (rowSelect S)ᵀ)⁻¹ * rowSelect S

/-- The candidate solution `h_j = -P_j H⁻¹ g` with the constraints in `S` turned into
equalities. -/
noncomputable def candidate (H : Matrix ι ι ℝ) (S : Finset ι) (g : ι → ℝ) : ι → ℝ :=
  -(candidateProj H S *ᵥ H⁻¹ *ᵥ g)

/-- Its value `Q_j = ‖h_j + H⁻¹ g‖²_H`. -/
noncomputable def candidateValue (H : Matrix ι ι ℝ) (S : Finset ι) (g : ι → ℝ) : ℝ :=
  (candidate H S g + H⁻¹ *ᵥ g) ⬝ᵥ H *ᵥ (candidate H S g + H⁻¹ *ᵥ g)

theorem rowSelect_mulVec (S : Finset ι) (z : ι → ℝ) (i : S) : (rowSelect S *ᵥ z) i = z i := by
  simp [rowSelect, mulVec, dotProduct]

omit [Fintype ι] in
theorem rowSelect_transpose_mulVec (S : Finset ι) (z : S → ℝ) {i : ι} (hi : i ∉ S) :
    ((rowSelect S)ᵀ *ᵥ z) i = 0 := by
  simp only [rowSelect, mulVec, dotProduct, transpose_apply, of_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [ite_eq_right (fun h : (k : ι) = i => hi (h ▸ k.2)), zero_mul]

theorem isUnit_det_candidate (hH : H.PosDef) (S : Finset ι) :
    IsUnit (rowSelect S * H⁻¹ * (rowSelect S)ᵀ).det := by
  have : rowSelect S * H⁻¹ * (rowSelect S)ᵀ = H⁻¹.submatrix Subtype.val Subtype.val := by
    ext i k
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply, transpose_apply]
    simp [rowSelect]
  rw [this]
  exact (isUnit_iff_isUnit_det _).mp (hH.inv.submatrix Subtype.val_injective).isUnit

/-- [The candidate `-P_j H⁻¹ g` solves the program with equality constraints](goal). -/
theorem candidate_eq_faceArgmin (hH : H.PosDef) (S : Finset ι) (g : ι → ℝ) :
    candidate H S g = faceArgmin H S g := by
  set Γ := rowSelect S
  set M := Γ * H⁻¹ * Γᵀ
  have hM : M * M⁻¹ = 1 := mul_nonsing_inv _ (isUnit_det_candidate hH S)
  set w := H⁻¹ *ᵥ g
  set u : S → ℝ := M⁻¹ *ᵥ Γ *ᵥ w
  have h1 : candidate H S g = -(w - H⁻¹ *ᵥ Γᵀ *ᵥ u) := by
    simp only [candidate, candidateProj, sub_mulVec, one_mulVec, ← mulVec_mulVec]
    rfl
  refine eq_faceArgmin hH (fun i hi => ?_) fun i hi => ?_
  · have h2 : Γ *ᵥ H⁻¹ *ᵥ Γᵀ *ᵥ u = Γ *ᵥ w := by
      calc Γ *ᵥ H⁻¹ *ᵥ Γᵀ *ᵥ u = (M * M⁻¹) *ᵥ Γ *ᵥ w := by
            simp only [u, M, mulVec_mulVec, Matrix.mul_assoc]
        _ = Γ *ᵥ w := by rw [hM, one_mulVec]
    have h3 := congrFun h2 ⟨i, hi⟩
    rw [rowSelect_mulVec, rowSelect_mulVec] at h3
    rw [h1, Pi.neg_apply, Pi.sub_apply, h3, sub_self, neg_zero]
  · have h2 : g + H *ᵥ candidate H S g = Γᵀ *ᵥ u := by
      have hu := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hH.isUnit)
      rw [h1, mulVec_neg, mulVec_sub, mulVec_mulVec, mulVec_mulVec, hu, one_mulVec, one_mulVec]
      abel
    rw [h2]
    exact rowSelect_transpose_mulVec S u hi

/-- [The printed form of the value](goal):
`Q_j = (H⁻¹ g)ᵀ Γᵀ (Γ H⁻¹ Γᵀ)⁻¹ Γ (H⁻¹ g) = ‖(I - P_j) H⁻¹ g‖²_H`. -/
theorem candidateValue_eq (hH : H.PosDef) (S : Finset ι) (g : ι → ℝ) :
    candidateValue H S g = (H⁻¹ *ᵥ g) ⬝ᵥ (rowSelect S)ᵀ *ᵥ
        (rowSelect S * H⁻¹ * (rowSelect S)ᵀ)⁻¹ *ᵥ rowSelect S *ᵥ H⁻¹ *ᵥ g ∧
      candidateValue H S g = ((1 - candidateProj H S) *ᵥ H⁻¹ *ᵥ g) ⬝ᵥ
        H *ᵥ (1 - candidateProj H S) *ᵥ H⁻¹ *ᵥ g := by
  set Γ := rowSelect S
  set M := Γ * H⁻¹ * Γᵀ
  have hM : M * M⁻¹ = 1 := mul_nonsing_inv _ (isUnit_det_candidate hH S)
  set w := H⁻¹ *ᵥ g
  set u : S → ℝ := M⁻¹ *ᵥ Γ *ᵥ w with hu
  have h0 : candidate H S g + w = (1 - candidateProj H S) *ᵥ w := by
    rw [sub_mulVec, one_mulVec, candidate]; abel
  have h1 : (1 - candidateProj H S) *ᵥ w = H⁻¹ *ᵥ Γᵀ *ᵥ u := by
    simp only [candidateProj, sub_sub_cancel, ← mulVec_mulVec]
    rfl
  have h2 : candidateValue H S g = ((1 - candidateProj H S) *ᵥ w) ⬝ᵥ
      H *ᵥ (1 - candidateProj H S) *ᵥ w := by
    change (candidate H S g + w) ⬝ᵥ H *ᵥ (candidate H S g + w) = _
    rw [h0]
  refine ⟨?_, h2⟩
  have hv := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hH.isUnit)
  have h3 : Γ *ᵥ H⁻¹ *ᵥ Γᵀ *ᵥ u = Γ *ᵥ w := by
    calc Γ *ᵥ H⁻¹ *ᵥ Γᵀ *ᵥ u = (M * M⁻¹) *ᵥ Γ *ᵥ w := by
          simp only [hu, M, mulVec_mulVec, Matrix.mul_assoc]
      _ = Γ *ᵥ w := by rw [hM, one_mulVec]
  have h4 : ∀ z : ι → ℝ, z ⬝ᵥ Γᵀ *ᵥ u = (Γ *ᵥ z) ⬝ᵥ u := fun z => by
    rw [dotProduct_mulVec, vecMul_transpose]
  rw [h2, h1, mulVec_mulVec (Γᵀ *ᵥ u) H H⁻¹, hv, one_mulVec, h4, h3, ← h4]

/-- The candidates `J ⊆ B` that are feasible, `B h_j ≤ 0`, and have the smallest value among the
feasible ones. -/
def IsBestCandidate (H : Matrix ι ι ℝ) (A B : Finset ι) (g : ι → ℝ) (J : Finset ι) : Prop :=
  (∀ i ∈ B, candidate H (A ∪ J) g i ≤ 0) ∧
    ∀ K ∈ B.powerset, candidateValue H (A ∪ J) g ≤ candidateValue H (A ∪ K) g ∨
      ¬∀ i ∈ B, candidate H (A ∪ K) g i ≤ 0

theorem candidate_mem_signCone (hH : H.PosDef) {A B J : Finset ι} {g : ι → ℝ} :
    candidate H (A ∪ J) g ∈ signCone (A : Set ι) B ↔
      ∀ i ∈ B, candidate H (A ∪ J) g i ≤ 0 := by
  refine ⟨fun h => h.2, fun h => ⟨fun i hi => ?_, h⟩⟩
  rw [candidate_eq_faceArgmin hH]
  exact (faceArgmin_spec hH _ g).1 i (Finset.mem_union_left J hi)

theorem candidateValue_le_iff (hH : H.PosDef) (S T : Finset ι) (g : ι → ℝ) :
    candidateValue H S g ≤ candidateValue H T g ↔
      coneQuad H g (candidate H S g) ≤ coneQuad H g (candidate H T g) := by
  rw [coneQuad_eq_norm hH, coneQuad_eq_norm hH, candidateValue, candidateValue]
  constructor <;> intro h <;> linarith

/-- **Equation (24), the selected candidate.** [Some candidate is feasible with the smallest value,
and every such candidate equals `h(g)`](goal). -/
theorem coneArgmin_eq_candidate (hH : H.PosDef) (A B : Finset ι) (g : ι → ℝ) :
    (∃ J ∈ B.powerset, IsBestCandidate H A B g J) ∧
      ∀ J ∈ B.powerset, IsBestCandidate H A B g J →
        coneArgmin H A B g = -(candidateProj H (A ∪ J) *ᵥ H⁻¹ *ᵥ g) := by
  have hs := isConeArgmin_coneArgmin hH (A : Set ι) B g
  have hface : ∀ J : Finset ι, faceArgmin H ((A : Set ι) ∪ J) g = candidate H (A ∪ J) g :=
    fun J => by rw [candidate_eq_faceArgmin hH, Finset.coe_union]
  constructor
  · obtain ⟨J, hJ, he⟩ := exists_coneArgmin_eq_faceArgmin hH (A : Set ι) B g
    lift J to Finset ι using J.toFinite
    rw [hface] at he
    refine ⟨J, Finset.mem_powerset.mpr (Finset.coe_subset.mp hJ), ?_, fun K hK => ?_⟩
    · rw [← he]; exact hs.1.2
    · refine or_iff_not_imp_right.mpr fun hK' => ?_
      rw [candidateValue_le_iff hH, ← he]
      exact hs.2 _ ((candidate_mem_signCone hH).mpr (not_not.mp hK'))
  · intro J hJ hbest
    have h1 := faceArgmin_eq_coneArgmin hH (A := (A : Set ι)) (B := B) (g := g) (J := J)
      (by rw [hface]; exact (candidate_mem_signCone hH).mpr hbest.1) fun K hK hf => by
        lift K to Finset ι using K.toFinite
        rw [hface] at hf
        rw [hface, hface, ← candidateValue_le_iff hH]
        exact (hbest.2 K (Finset.mem_powerset.mpr (Finset.coe_subset.mp hK))).resolve_right
          (not_not.mpr ((candidate_mem_signCone hH).mp hf))
    rw [← h1, hface]
    rfl

open Classical in
/-- **Equation (24), the sum.** [The printed sum over all best candidates is `h(g)` times the number
of best candidates](goal), so it is `h(g)` exactly when `h(g) = 0` or one candidate is best. -/
theorem sum_candidates_eq (hH : H.PosDef) (A B : Finset ι) (g : ι → ℝ) :
    ∑ J ∈ B.powerset, -((if IsBestCandidate H A B g J then (1 : ℝ) else 0) •
        (candidateProj H (A ∪ J) *ᵥ H⁻¹ *ᵥ g)) =
      ((B.powerset.filter (IsBestCandidate H A B g)).card : ℝ) • coneArgmin H A B g := by
  have h : ∀ J ∈ B.powerset, -((if IsBestCandidate H A B g J then (1 : ℝ) else 0) •
      (candidateProj H (A ∪ J) *ᵥ H⁻¹ *ᵥ g)) =
        if IsBestCandidate H A B g J then coneArgmin H A B g else 0 := fun J hJ => by
    split_ifs with hb
    · rw [one_smul, (coneArgmin_eq_candidate hH A B g).2 J hJ hb]
    · rw [zero_smul, neg_zero]
  rw [Finset.sum_congr rfl h, ← Finset.sum_filter, Finset.sum_const, Nat.cast_smul_eq_nsmul]

/-- Two different best candidates put `g` on one of finitely many hyperplanes. -/
theorem exists_faceArgmin_eq_zero (hH : H.PosDef) {A B J K : Finset ι} {g : ι → ℝ}
    (hAB : Disjoint A B) (hJ : J ∈ B.powerset) (hK : K ∈ B.powerset) (hne : J ≠ K)
    (h1 : IsBestCandidate H A B g J) (h2 : IsBestCandidate H A B g K) :
    ∃ L ∈ B.powerset, ∃ i ∉ A ∪ L, faceArgmin H ((A ∪ L : Finset ι) : Set ι) g i = 0 := by
  have hs := coneArgmin_eq_candidate hH A B g
  have e1 : coneArgmin H A B g = candidate H (A ∪ J) g := hs.2 J hJ h1
  have e2 : coneArgmin H A B g = candidate H (A ∪ K) g := hs.2 K hK h2
  have key : ∀ {J K : Finset ι}, J ∈ B.powerset → K ∈ B.powerset → ¬K ⊆ J →
      candidate H (A ∪ J) g = candidate H (A ∪ K) g →
      ∃ L ∈ B.powerset, ∃ i ∉ A ∪ L, faceArgmin H ((A ∪ L : Finset ι) : Set ι) g i = 0 := by
    intro J K hJ hK hKJ he
    obtain ⟨i, hiK, hiJ⟩ := Finset.not_subset.mp hKJ
    refine ⟨J, hJ, i, fun h => ?_, ?_⟩
    · rcases Finset.mem_union.mp h with h | h
      · exact Finset.disjoint_left.mp hAB h (Finset.mem_powerset.mp hK hiK)
      · exact hiJ h
    · rw [← candidate_eq_faceArgmin hH, he, candidate_eq_faceArgmin hH]
      exact (faceArgmin_spec hH _ g).1 i (Finset.mem_union_right A hiK)
  by_cases hKJ : K ⊆ J
  · exact key hK hJ (fun h => hne (Finset.Subset.antisymm h hKJ)) (e2.symm.trans e1)
  · exact key hJ hK hKJ (e1.symm.trans e2)

open Classical in
/-- **Equation (24), the sum, almost surely.** Let [`ν` give probability zero to every
hyperplane](hyp:hν), as a normal law with nonsingular covariance does, and let [`A` and `B` be
disjoint](hyp:hAB). Then [the printed sum is `h(g)` for `ν`-almost every `g`](goal). -/
theorem ae_sum_candidates_eq (hH : H.PosDef) {A B : Finset ι} (hAB : Disjoint A B)
    {ν : Measure (ι → ℝ)} (hν : ∀ c : ι → ℝ, c ≠ 0 → ν {g | c ⬝ᵥ g = 0} = 0) :
    ∀ᵐ g ∂ν, coneArgmin H A B g = ∑ J ∈ B.powerset,
      -((if IsBestCandidate H A B g J then (1 : ℝ) else 0) •
        (candidateProj H (A ∪ J) *ᵥ H⁻¹ *ᵥ g)) := by
  have h1 : ∀ᵐ g ∂ν, ∀ L ∈ B.powerset, ∀ i, i ∉ A ∪ L →
      faceArgmin H ((A ∪ L : Finset ι) : Set ι) g i ≠ 0 := by
    refine (ae_ball_iff B.powerset.countable_toSet).mpr fun L _ => ae_all_iff.mpr fun i => ?_
    by_cases hi : i ∈ A ∪ L
    · exact .of_forall fun _ h => absurd hi h
    set X := projInv ((A ∪ L : Finset ι) : Set ι)ᶜ H
    have hX : ∀ g, faceArgmin H ((A ∪ L : Finset ι) : Set ι) g i = -(X i ⬝ᵥ g) := fun g => rfl
    have hX0 : X i ≠ 0 := fun h0 => by
      -- the functional takes the value one at `-H eᵢ`
      have e1 : Pi.single i (1 : ℝ) = faceArgmin H ((A ∪ L : Finset ι) : Set ι)
          (-(H *ᵥ Pi.single i 1)) :=
        eq_faceArgmin hH (fun k hk => Pi.single_eq_of_ne (by rintro rfl; exact hi hk) _)
          fun k _ => by rw [neg_add_cancel, Pi.zero_apply]
      have e2 := congrFun e1 i
      rw [hX, h0, zero_dotProduct, Pi.single_eq_same, neg_zero] at e2
      exact one_ne_zero e2
    have h2 := hν _ hX0
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h2] with g hg _ h
    rw [hX, neg_eq_zero] at h
    exact hg h
  filter_upwards [h1] with g hg
  have h2 : (B.powerset.filter (IsBestCandidate H A B g)).card = 1 := by
    obtain ⟨J, hJ, hb⟩ := (coneArgmin_eq_candidate hH A B g).1
    refine Finset.card_eq_one.mpr ⟨J, Finset.eq_singleton_iff_unique_mem.mpr
      ⟨Finset.mem_filter.mpr ⟨hJ, hb⟩, fun K hK => ?_⟩⟩
    obtain ⟨hK, hbK⟩ := Finset.mem_filter.mp hK
    by_contra hne
    obtain ⟨L, hL, i, hi, h0⟩ := exists_faceArgmin_eq_zero hH hAB hK hJ hne hbK hb
    exact hg L hL i hi h0
  rw [sum_candidates_eq hH, h2, Nat.cast_one, one_smul]

/-- **Ties are counted twice.** With `H = I`, `I_{==} = {1}`, and `G = (0, 1)`, [`h(G) = (0, -1)`,
and the printed sum is `(0, -2)`](goal). -/
theorem sum_candidates_tie :
    coneArgmin (1 : Matrix (Fin 2) (Fin 2) ℝ) ((∅ : Finset (Fin 2)) : Set (Fin 2))
        (({0} : Finset (Fin 2)) : Set (Fin 2)) ![0, 1] = ![0, -1] ∧
      (open Classical in ∑ J ∈ ({0} : Finset (Fin 2)).powerset,
        -((if IsBestCandidate (1 : Matrix (Fin 2) (Fin 2) ℝ) ∅ {0} ![0, 1] J then (1 : ℝ) else 0) •
          (candidateProj 1 (∅ ∪ J) *ᵥ (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ *ᵥ ![0, 1]))) =
        ![0, -2] := by
  classical
  have hH : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := PosDef.one
  have h1 : ∀ S : Set (Fin 2), 1 ∉ S →
      (![0, -1] : Fin 2 → ℝ) = faceArgmin 1 S ![0, 1] := fun S hS =>
    eq_faceArgmin hH (fun i hi => by fin_cases i; exacts [rfl, absurd hi hS])
      fun i _ => by fin_cases i <;> simp
  have h2 : (![0, -1] : Fin 2 → ℝ) = coneArgmin 1 ((∅ : Finset (Fin 2)) : Set (Fin 2))
      (({0} : Finset (Fin 2)) : Set (Fin 2)) ![0, 1] :=
    IsConeArgmin.eq_coneArgmin hH ((isConeArgmin_iff hH).mpr
      ⟨⟨by simp, by simp⟩, fun i _ _ => by fin_cases i <;> simp, fun i _ _ => by
        fin_cases i <;> simp⟩)
  refine ⟨h2.symm, ?_⟩
  have h3 : ∀ J ∈ ({0} : Finset (Fin 2)).powerset,
      candidate 1 (∅ ∪ J) ![0, 1] = (![0, -1] : Fin 2 → ℝ) := fun J hJ => by
    rw [candidate_eq_faceArgmin hH]
    refine (h1 _ fun h => ?_).symm
    rw [Finset.empty_union] at h
    have := Finset.mem_powerset.mp hJ h
    simp at this
  have h4 : (({0} : Finset (Fin 2)).powerset.filter
      (IsBestCandidate (1 : Matrix (Fin 2) (Fin 2) ℝ) ∅ {0} ![0, 1])).card = 2 := by
    rw [Finset.filter_true_of_mem fun J hJ => ?_]
    · simp
    · refine ⟨fun i hi => ?_, fun K hK => Or.inl ?_⟩
      · rw [h3 J hJ, Finset.mem_singleton.mp hi]; simp
      · rw [candidateValue, candidateValue, h3 J hJ, h3 K hK]
  rw [sum_candidates_eq hH, h4, ← h2]
  funext i
  fin_cases i <;> norm_num

end ExperimentLib.LiaoKroerBootstrap
