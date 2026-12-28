module

public import ExperimentLib.ForMathlib.LinearAlgebra.Matrix.ProjectedInverse
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Order.Compact

/-!
# Quadratic programs over a cone of sign constraints

For a positive definite matrix `H`, a vector `g`, and two sets of coordinates `A` and `B`, the
program

  minimize `g · h + (1/2) h · H h` over `h` with `h i = 0` on `A` and `h i ≤ 0` on `B`

has exactly one solution, `coneArgmin H A B g`. It is the projection of `-H⁻¹ g` onto the cone in
the norm of `H`. The solution is the limit law of a constrained M-estimator as a function of the
score `g`: `A` holds the strongly active constraints and `B` the weakly active ones.

## Main definitions

* `signCone A B`: the cone.
* `coneQuad H g`: the objective.
* `IsConeArgmin H A B g`: solutions.
* `coneArgmin H A B g`: the solution.
* `faceArgmin H S g`: the solution with `h i = 0` on `S` and no other constraint.

## Main results

* `isConeArgmin_iff`: the optimality conditions.
* `isConeArgmin_coneArgmin`, `IsConeArgmin.unique`: existence and uniqueness.
* `coneArgmin_smul`, `continuous_coneArgmin`: positive homogeneity and continuity.
* `coneArgmin_empty_right`: the linear case, `-(P H P)⁺ g`.
* `exists_coneArgmin_eq_faceArgmin`, `faceArgmin_eq_coneArgmin`: the solution is the best feasible
  solution among the faces of the cone.

## References

* [liao2024bootstrapping] Liao and Kroer, "Bootstrapping Fisher Market Equilibrium and First-Price
  Pacing Equilibrium" (arXiv:2402.02303), Equations (10) and (24).
-/

@[expose] public section

open Matrix Finset Filter Topology

namespace ExperimentLib.Optimization

variable {ι : Type*} [Fintype ι]

/-- The [cone of vectors that vanish on `A` and are nonpositive on `B`](goal). -/
def signCone (A B : Set ι) : Set (ι → ℝ) := {h | (∀ i ∈ A, h i = 0) ∧ ∀ i ∈ B, h i ≤ 0}

/-- The [quadratic objective `g · h + (1/2) h · H h`](goal). -/
noncomputable def coneQuad (H : Matrix ι ι ℝ) (g h : ι → ℝ) : ℝ :=
  g ⬝ᵥ h + 2⁻¹ * (h ⬝ᵥ H *ᵥ h)

/-- [`h` minimizes `coneQuad H g` over the cone](goal). -/
def IsConeArgmin (H : Matrix ι ι ℝ) (A B : Set ι) (g h : ι → ℝ) : Prop :=
  h ∈ signCone A B ∧ ∀ k ∈ signCone A B, coneQuad H g h ≤ coneQuad H g k

variable {H : Matrix ι ι ℝ} {A B : Set ι} {g h k : ι → ℝ}

omit [Fintype ι] in
theorem isClosed_signCone : IsClosed (signCone A B) := by
  simp only [signCone, Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (by fun_prop) (by fun_prop)).inter
    (isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop))

omit [Fintype ι] in
theorem zero_mem_signCone : (0 : ι → ℝ) ∈ signCone A B := ⟨fun _ _ => rfl, fun _ _ => le_rfl⟩

omit [Fintype ι] in
theorem smul_mem_signCone (hh : h ∈ signCone A B) {s : ℝ} (hs : 0 ≤ s) : s • h ∈ signCone A B :=
  ⟨fun i hi => by simp [hh.1 i hi], fun i hi => mul_nonpos_of_nonneg_of_nonpos hs (hh.2 i hi)⟩

theorem dotProduct_mulVec_symm (hH : H.PosDef) (y z : ι → ℝ) : y ⬝ᵥ H *ᵥ z = z ⬝ᵥ H *ᵥ y := by
  have hs : Hᵀ = H := (conjTranspose_eq_transpose_of_trivial H).symm.trans hH.1
  rw [dotProduct_mulVec, ← mulVec_transpose, hs, dotProduct_comm]

theorem quad_pos (hH : H.PosDef) {z : ι → ℝ} (hz : z ≠ 0) : 0 < z ⬝ᵥ H *ᵥ z := by
  simpa using hH.dotProduct_mulVec_pos hz

theorem quad_nonneg (hH : H.PosDef) (z : ι → ℝ) : 0 ≤ z ⬝ᵥ H *ᵥ z := by
  by_cases hz : z = 0
  · simp [hz]
  · exact (quad_pos hH hz).le

/-- [The expansion of the objective around a point](goal), for a positive definite `H`. -/
theorem coneQuad_sub (hH : H.PosDef) (g h k : ι → ℝ) :
    coneQuad H g k - coneQuad H g h =
      (g + H *ᵥ h) ⬝ᵥ (k - h) + 2⁻¹ * ((k - h) ⬝ᵥ H *ᵥ (k - h)) := by
  have h1 := dotProduct_mulVec_symm hH h k
  have h2 : (H *ᵥ h) ⬝ᵥ k = k ⬝ᵥ H *ᵥ h := dotProduct_comm _ _
  have h3 : (H *ᵥ h) ⬝ᵥ h = h ⬝ᵥ H *ᵥ h := dotProduct_comm _ _
  simp only [coneQuad, mulVec_sub, dotProduct_sub, sub_dotProduct, add_dotProduct]
  linarith

/-- [The objective is, up to a constant, half the squared distance to `-H⁻¹ g` in the norm of
`H`](goal). -/
theorem coneQuad_eq_norm [DecidableEq ι] (hH : H.PosDef) (g h : ι → ℝ) :
    coneQuad H g h = 2⁻¹ * ((h + H⁻¹ *ᵥ g) ⬝ᵥ H *ᵥ (h + H⁻¹ *ᵥ g)) -
      2⁻¹ * (g ⬝ᵥ H⁻¹ *ᵥ g) := by
  have h1 : H *ᵥ H⁻¹ *ᵥ g = g := by
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hH.isUnit), one_mulVec]
  have h2 := dotProduct_mulVec_symm hH (H⁻¹ *ᵥ g) h
  have h3 : h ⬝ᵥ g = g ⬝ᵥ h := dotProduct_comm _ _
  have h4 : (H⁻¹ *ᵥ g) ⬝ᵥ g = g ⬝ᵥ H⁻¹ *ᵥ g := dotProduct_comm _ _
  rw [coneQuad, mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, h1, h2, h1, h3, h4]
  ring

/-- **Optimality conditions.** For a [positive definite `H`](hyp:hH), [`h` solves the program iff it
is feasible and the gradient `g + H h` vanishes off `A ∪ B`, is nonpositive on `B`, and vanishes
where `h` is negative on `B`](goal). -/
theorem isConeArgmin_iff (hH : H.PosDef) :
    IsConeArgmin H A B g h ↔ h ∈ signCone A B ∧ (∀ i ∉ A, i ∉ B → (g + H *ᵥ h) i = 0) ∧
      ∀ i ∉ A, i ∈ B → (g + H *ᵥ h) i ≤ 0 ∧ (h i < 0 → (g + H *ᵥ h) i = 0) := by
  classical
  constructor
  · rintro ⟨hh, hmin⟩
    -- a feasible direction has a nonnegative slope
    have key : ∀ d : ι → ℝ, (∃ r > 0, ∀ s : ℝ, 0 < s → s ≤ r → h + s • d ∈ signCone A B) →
        0 ≤ (g + H *ᵥ h) ⬝ᵥ d := by
      rintro d ⟨r, hr, hd⟩
      by_contra hneg
      rw [not_le] at hneg
      set a := (g + H *ᵥ h) ⬝ᵥ d
      set q := d ⬝ᵥ H *ᵥ d
      have hq : 0 ≤ q := quad_nonneg hH d
      set s := min r (-a / (q + 1)) with hs
      have hs0 : 0 < s := lt_min hr (div_pos (neg_pos.mpr hneg) (by positivity))
      have h1 := hmin _ (hd s hs0 (min_le_left _ _))
      have h2 := coneQuad_sub hH g h (h + s • d)
      rw [add_sub_cancel_left, dotProduct_smul, mulVec_smul, dotProduct_smul, smul_dotProduct] at h2
      simp only [smul_eq_mul] at h2
      have h3 : s * (q + 1) ≤ -a := by
        rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
      have h4 : 0 ≤ s * a + 2⁻¹ * (s * (s * q)) := by
        change _ = s * a + 2⁻¹ * (s * (s * q)) at h2
        linarith
      nlinarith [mul_pos hs0 hs0, mul_nonneg hs0.le hq]
    have hsingle : ∀ i (c : ℝ), (g + H *ᵥ h) ⬝ᵥ (Pi.single i c) = (g + H *ᵥ h) i * c :=
      fun i c => dotProduct_single _ _ _
    have hdir : ∀ i ∉ A, ∀ c : ℝ, (∃ r > 0, ∀ s : ℝ, 0 < s → s ≤ r → i ∈ B → h i + s * c ≤ 0) →
        0 ≤ (g + H *ᵥ h) i * c := by
      rintro i hi c ⟨r, hr, hc⟩
      rw [← hsingle]
      refine key _ ⟨r, hr, fun s hs0 hs => ⟨fun k hk => ?_, fun k hk => ?_⟩⟩
      · have : k ≠ i := fun h => hi (h ▸ hk)
        simp [this, hh.1 k hk]
      · by_cases hki : k = i
        · subst hki
          simpa using hc s hs0 hs hk
        · simpa [hki] using hh.2 k hk
    refine ⟨hh, fun i hA hB => ?_, fun i hA hB => ⟨?_, fun hneg => ?_⟩⟩
    · have h1 := hdir i hA 1 ⟨1, one_pos, fun _ _ _ h => absurd h hB⟩
      have h2 := hdir i hA (-1) ⟨1, one_pos, fun _ _ _ h => absurd h hB⟩
      linarith
    · have h2 := hdir i hA (-1) ⟨1, one_pos, fun s hs _ _ => by linarith [hh.2 i hB]⟩
      linarith
    · have h1 := hdir i hA 1 ⟨-h i, by linarith, fun s _ hs _ => by linarith⟩
      have h2 := hdir i hA (-1) ⟨1, one_pos, fun s hs _ _ => by linarith⟩
      linarith
  · rintro ⟨hh, h1, h2⟩
    refine ⟨hh, fun k hk => ?_⟩
    have h3 := coneQuad_sub hH g h k
    have h4 : 0 ≤ (g + H *ᵥ h) ⬝ᵥ (k - h) := by
      refine Finset.sum_nonneg fun i _ => ?_
      rw [Pi.sub_apply]
      by_cases hA : i ∈ A
      · rw [hk.1 i hA, hh.1 i hA, sub_zero, mul_zero]
      by_cases hB : i ∈ B
      · obtain ⟨h5, h6⟩ := h2 i hA hB
        rcases (hh.2 i hB).lt_or_eq with h7 | h7
        · rw [h6 h7, zero_mul]
        · rw [h7, sub_zero]
          exact mul_nonneg_of_nonpos_of_nonpos h5 (hk.2 i hB)
      · rw [h1 i hA hB, zero_mul]
    linarith [quad_nonneg hH (k - h)]

/-- **Strong convexity at the solution.** [The objective exceeds its minimum by at least half the
squared `H`-distance to the solution](goal). -/
theorem IsConeArgmin.le_sub (hH : H.PosDef) (hh : IsConeArgmin H A B g h) (hk : k ∈ signCone A B) :
    2⁻¹ * ((k - h) ⬝ᵥ H *ᵥ (k - h)) ≤ coneQuad H g k - coneQuad H g h := by
  by_contra hlt
  rw [not_le, coneQuad_sub hH] at hlt
  set a := (g + H *ᵥ h) ⬝ᵥ (k - h) with ha
  set q := (k - h) ⬝ᵥ H *ᵥ (k - h) with hq
  have ha0 : a < 0 := by linarith
  have hq0 : 0 ≤ q := quad_nonneg hH _
  set s := min 1 (-a / (q + 1)) with hs
  have hs0 : 0 < s := lt_min one_pos (div_pos (neg_pos.mpr ha0) (by positivity))
  have hs1 : s ≤ 1 := min_le_left _ _
  have hmem : h + s • (k - h) ∈ signCone A B := by
    constructor
    · intro i hi; simp [hh.1.1 i hi, hk.1 i hi]
    · intro i hi
      have h1 := hh.1.2 i hi
      have h2 := hk.2 i hi
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      nlinarith
  have h1 := hh.2 _ hmem
  have h2 := coneQuad_sub hH g h (h + s • (k - h))
  rw [add_sub_cancel_left, dotProduct_smul, mulVec_smul, dotProduct_smul, smul_dotProduct] at h2
  simp only [smul_eq_mul, ← ha, ← hq] at h2
  have h3 : s * (q + 1) ≤ -a := by
    rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
  nlinarith [mul_pos hs0 hs0, mul_nonneg hs0.le hq0]

/-- **Uniqueness.** [The program has at most one solution](goal). -/
theorem IsConeArgmin.unique (hH : H.PosDef) (hh : IsConeArgmin H A B g h)
    (hk : IsConeArgmin H A B g k) : h = k := by
  by_contra hne
  have h1 := hh.le_sub hH hk.1
  have h2 := hk.2 h hh.1
  have h3 := quad_pos hH (sub_ne_zero.mpr (Ne.symm hne))
  linarith

/-- [A positive definite form is bounded below by a multiple of the squared norm](goal). -/
theorem exists_mul_norm_sq_le (hH : H.PosDef) :
    ∃ c > 0, ∀ z : ι → ℝ, c * ‖z‖ ^ 2 ≤ z ⬝ᵥ H *ᵥ z := by
  have hcont : Continuous fun z : ι → ℝ => z ⬝ᵥ H *ᵥ z :=
    Continuous.dotProduct continuous_id (Continuous.matrix_mulVec continuous_const continuous_id)
  by_cases hne : (Metric.sphere (0 : ι → ℝ) 1).Nonempty
  · obtain ⟨z₀, hz₀, hmin⟩ := (isCompact_sphere (0 : ι → ℝ) 1).exists_isMinOn hne
      hcont.continuousOn
    have hz₀' : z₀ ≠ 0 := fun h => by simp [h] at hz₀
    refine ⟨z₀ ⬝ᵥ H *ᵥ z₀, quad_pos hH hz₀', fun z => ?_⟩
    by_cases hz : z = 0
    · simp [hz]
    have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have h1 : ‖z‖⁻¹ • z ∈ Metric.sphere (0 : ι → ℝ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    have h2 : z₀ ⬝ᵥ H *ᵥ z₀ ≤ (‖z‖⁻¹ • z) ⬝ᵥ H *ᵥ (‖z‖⁻¹ • z) := hmin h1
    rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      ← sq, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)] at h2
    exact h2
  · refine ⟨1, one_pos, fun z => ?_⟩
    have hz : z = 0 := by
      by_contra hz
      have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
      exact hne ⟨‖z‖⁻¹ • z, by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']⟩
    simp [hz]

theorem abs_dotProduct_le (y z : ι → ℝ) : |y ⬝ᵥ z| ≤ Fintype.card ι * (‖y‖ * ‖z‖) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |y i * z i| ≤ ∑ _i : ι, ‖y‖ * ‖z‖ := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]
        exact mul_le_mul (norm_le_pi_norm y i) (norm_le_pi_norm z i) (abs_nonneg _) (norm_nonneg _)
    _ = _ := by simp

theorem continuous_coneQuad : Continuous (coneQuad H g) := by
  unfold coneQuad
  exact (Continuous.dotProduct continuous_const continuous_id).add (continuous_const.mul
    (Continuous.dotProduct continuous_id (Continuous.matrix_mulVec continuous_const continuous_id)))

/-- **Existence.** For a [positive definite `H`](hyp:hH), [the program has a solution](goal). -/
theorem exists_isConeArgmin (hH : H.PosDef) (A B : Set ι) (g : ι → ℝ) :
    ∃ h, IsConeArgmin H A B g h := by
  obtain ⟨c, hc, hcurv⟩ := exists_mul_norm_sq_le hH
  set N : ℝ := Fintype.card ι * ‖g‖ with hN
  have hN0 : 0 ≤ N := by positivity
  set R := 2 * N / c with hR
  have hR0 : 0 ≤ R := by positivity
  have hbig : ∀ k : ι → ℝ, R < ‖k‖ → 0 ≤ coneQuad H g k := fun k hk => by
    have h1 := (abs_le.mp (abs_dotProduct_le g k)).1
    have h2 := hcurv k
    have h3 : 2 * N ≤ c * ‖k‖ := by
      rw [hR, div_lt_iff₀ hc] at hk; linarith
    rw [coneQuad]
    nlinarith [norm_nonneg k]
  have hK : IsCompact (signCone A B ∩ Metric.closedBall 0 R) :=
    (isCompact_closedBall 0 R).inter_left isClosed_signCone
  obtain ⟨h, hh, hmin⟩ := hK.exists_isMinOn
    ⟨0, zero_mem_signCone, Metric.mem_closedBall_self hR0⟩ continuous_coneQuad.continuousOn
  refine ⟨h, hh.1, fun k hk => ?_⟩
  by_cases hkR : ‖k‖ ≤ R
  · exact hmin ⟨hk, by simpa using hkR⟩
  · refine le_trans ?_ (hbig k (not_le.mp hkR))
    have := hmin (⟨zero_mem_signCone, Metric.mem_closedBall_self hR0⟩ :
      (0 : ι → ℝ) ∈ signCone A B ∩ Metric.closedBall 0 R)
    simpa [coneQuad] using this

open Classical in
/-- [The solution of the program](goal). -/
noncomputable def coneArgmin (H : Matrix ι ι ℝ) (A B : Set ι) (g : ι → ℝ) : ι → ℝ :=
  Classical.epsilon (IsConeArgmin H A B g)

/-- [`coneArgmin` solves the program](goal) when [`H` is positive definite](hyp:hH). -/
theorem isConeArgmin_coneArgmin (hH : H.PosDef) (A B : Set ι) (g : ι → ℝ) :
    IsConeArgmin H A B g (coneArgmin H A B g) :=
  Classical.epsilon_spec (exists_isConeArgmin hH A B g)

theorem IsConeArgmin.eq_coneArgmin (hH : H.PosDef) (hh : IsConeArgmin H A B g h) :
    h = coneArgmin H A B g :=
  hh.unique hH (isConeArgmin_coneArgmin hH A B g)

/-- [The solution is positively homogeneous of degree one in `g`](goal). -/
theorem coneArgmin_smul (hH : H.PosDef) {s : ℝ} (hs : 0 < s) (g : ι → ℝ) :
    coneArgmin H A B (s • g) = s • coneArgmin H A B g := by
  have h1 := isConeArgmin_coneArgmin hH A B g
  refine (IsConeArgmin.eq_coneArgmin hH ⟨smul_mem_signCone h1.1 hs.le, fun k hk => ?_⟩).symm
  have h2 := h1.2 (s⁻¹ • k) (smul_mem_signCone hk (inv_nonneg.mpr hs.le))
  have h3 : ∀ x : ι → ℝ, coneQuad H (s • g) (s • x) = s ^ 2 * coneQuad H g x := fun x => by
    simp only [coneQuad, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
  have h4 : k = s • s⁻¹ • k := by rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  rw [h4, h3, h3]
  exact mul_le_mul_of_nonneg_left h2 (sq_nonneg s)

/-- [The solution is Lipschitz in `g`](goal). -/
theorem exists_norm_coneArgmin_sub_le (hH : H.PosDef) (A B : Set ι) :
    ∃ C, 0 ≤ C ∧ ∀ g g' : ι → ℝ,
      ‖coneArgmin H A B g - coneArgmin H A B g'‖ ≤ C * ‖g - g'‖ := by
  obtain ⟨c, hc, hcurv⟩ := exists_mul_norm_sq_le hH
  refine ⟨Fintype.card ι / c, by positivity, fun g g' => ?_⟩
  have h1 := isConeArgmin_coneArgmin hH A B g
  have h2 := isConeArgmin_coneArgmin hH A B g'
  set x := coneArgmin H A B g
  set y := coneArgmin H A B g'
  have h3 := h1.le_sub hH h2.1
  have h4 := h2.le_sub hH h1.1
  have h5 : (y - x) ⬝ᵥ H *ᵥ (y - x) = (x - y) ⬝ᵥ H *ᵥ (x - y) := by
    rw [← neg_sub x y, mulVec_neg, neg_dotProduct_neg]
  have h6 : coneQuad H g y - coneQuad H g x + (coneQuad H g' x - coneQuad H g' y) =
      -((g - g') ⬝ᵥ (x - y)) := by
    simp only [coneQuad, sub_dotProduct, dotProduct_sub]; ring
  have h7 := (abs_le.mp (abs_dotProduct_le (g - g') (x - y))).1
  have h8 := hcurv (x - y)
  rw [h5] at h3
  have h9 : c * ‖x - y‖ ^ 2 ≤ Fintype.card ι * (‖g - g'‖ * ‖x - y‖) := by linarith
  rcases (norm_nonneg (x - y)).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    refine le_of_mul_le_mul_right ?_ h0
    linarith

/-- [The solution is continuous in `g`](goal). -/
theorem continuous_coneArgmin (hH : H.PosDef) (A B : Set ι) :
    Continuous (coneArgmin H A B) := by
  obtain ⟨C, hC, h⟩ := exists_norm_coneArgmin_sub_le hH A B
  refine (LipschitzWith.of_dist_le_mul (K := ⟨C, hC⟩) fun g g' => ?_).continuous
  rw [dist_eq_norm, dist_eq_norm]
  exact h g g'

/-! ### Faces -/

variable [DecidableEq ι]

/-- [The solution with `h i = 0` on `S` and no sign constraint](goal), which is linear in `g`:
`-(P H P)⁺ g` with `P` the projection off `S`. -/
noncomputable def faceArgmin (H : Matrix ι ι ℝ) (S : Set ι) (g : ι → ℝ) : ι → ℝ :=
  -(projInv Sᶜ H *ᵥ g)

/-- [The solution on a face vanishes on `S`, and its gradient vanishes off `S`](goal). -/
theorem faceArgmin_spec (hH : H.PosDef) (S : Set ι) (g : ι → ℝ) :
    (∀ i ∈ S, faceArgmin H S g i = 0) ∧ ∀ i ∉ S, (g + H *ᵥ faceArgmin H S g) i = 0 := by
  classical
  obtain ⟨h1, -, h3, -⟩ := projInv_mul (isUnit_projected (J := Sᶜ) fun z hz _ => quad_pos hH hz)
  have h4 : coordProj Sᶜ *ᵥ projInv Sᶜ H *ᵥ g = projInv Sᶜ H *ᵥ g := by rw [mulVec_mulVec, h1]
  constructor
  · intro i hi
    have := congrFun h4 i
    rw [coordProj_mulVec, ite_eq_right (fun h : i ∈ Sᶜ => h hi)] at this
    rw [faceArgmin, Pi.neg_apply, ← this, neg_zero]
  · intro i hi
    have h5 : coordProj Sᶜ *ᵥ H *ᵥ projInv Sᶜ H *ᵥ g = coordProj Sᶜ *ᵥ g := by
      rw [← h4]
      simp only [mulVec_mulVec, ← Matrix.mul_assoc]
      rw [h3]
    have := congrFun h5 i
    rw [coordProj_mulVec, coordProj_mulVec, ite_eq_left (show i ∈ Sᶜ from hi),
      ite_eq_left (show i ∈ Sᶜ from hi)] at this
    rw [faceArgmin, mulVec_neg, Pi.add_apply, Pi.neg_apply, this, add_neg_cancel]

/-- [`faceArgmin` solves the program with `B = ∅`](goal). -/
theorem isConeArgmin_faceArgmin (hH : H.PosDef) (S : Set ι) (g : ι → ℝ) :
    IsConeArgmin H S ∅ g (faceArgmin H S g) := by
  obtain ⟨h1, h2⟩ := faceArgmin_spec hH S g
  exact (isConeArgmin_iff hH).mpr ⟨⟨h1, fun _ h => absurd h (Set.notMem_empty _)⟩,
    fun i hi _ => h2 i hi, fun _ _ h => absurd h (Set.notMem_empty _)⟩

/-- **The linear case.** [Without weakly active constraints the solution is `-(P H P)⁺ g`](goal),
where `P` projects onto the coordinates off `A`. -/
theorem coneArgmin_empty_right (hH : H.PosDef) (A : Set ι) (g : ι → ℝ) :
    coneArgmin H A ∅ g = -(moorePenrose (coordProj Aᶜ * H * coordProj Aᶜ) *ᵥ g) := by
  rw [moorePenrose_coordProj (isUnit_projected (J := Aᶜ) fun z hz _ => quad_pos hH hz)]
  exact ((isConeArgmin_faceArgmin hH A g).eq_coneArgmin hH).symm

/-- [A point that vanishes on `S` and whose gradient vanishes off `S` is the solution on that
face](goal). -/
theorem eq_faceArgmin (hH : H.PosDef) {S : Set ι} (h1 : ∀ i ∈ S, h i = 0)
    (h2 : ∀ i ∉ S, (g + H *ᵥ h) i = 0) : h = faceArgmin H S g :=
  IsConeArgmin.unique hH ((isConeArgmin_iff hH).mpr ⟨⟨h1, fun _ h => absurd h (Set.notMem_empty _)⟩,
    fun i hi _ => h2 i hi, fun _ _ h => absurd h (Set.notMem_empty _)⟩)
    (isConeArgmin_faceArgmin hH S g)

/-- [The solution over the cone solves the program on some face `A ∪ J` with `J ⊆ B`](goal): the
face of its active constraints. -/
theorem exists_coneArgmin_eq_faceArgmin (hH : H.PosDef) (A B : Set ι) (g : ι → ℝ) :
    ∃ J ⊆ B, coneArgmin H A B g = faceArgmin H (A ∪ J) g := by
  obtain ⟨h1, h2, h3⟩ := (isConeArgmin_iff hH).mp (isConeArgmin_coneArgmin hH A B g)
  refine ⟨{i ∈ B | coneArgmin H A B g i = 0}, fun i hi => hi.1, eq_faceArgmin hH ?_ ?_⟩
  · rintro i (hi | hi)
    · exact h1.1 i hi
    · exact hi.2
  · intro i hi
    rw [Set.mem_union, not_or] at hi
    by_cases hB : i ∈ B
    · refine (h3 i hi.1 hB).2 (lt_of_le_of_ne (h1.2 i hB) fun h0 => hi.2 ⟨hB, h0⟩)
    · exact h2 i hi.1 hB

/-- **The solution is the best feasible face solution.** Let [`J ⊆ B`](hyp:hJ), let [the solution on
the face `A ∪ J` be feasible](hyp:hf), and let [no feasible face solution have a smaller
objective](hyp:hbest). Then [it solves the program over the cone](goal). -/
theorem faceArgmin_eq_coneArgmin (hH : H.PosDef) {J : Set ι}
    (hf : faceArgmin H (A ∪ J) g ∈ signCone A B)
    (hbest : ∀ K ⊆ B, faceArgmin H (A ∪ K) g ∈ signCone A B →
      coneQuad H g (faceArgmin H (A ∪ J) g) ≤ coneQuad H g (faceArgmin H (A ∪ K) g)) :
    faceArgmin H (A ∪ J) g = coneArgmin H A B g := by
  obtain ⟨K, hK, he⟩ := exists_coneArgmin_eq_faceArgmin hH A B g
  have h1 := isConeArgmin_coneArgmin hH A B g
  refine IsConeArgmin.eq_coneArgmin hH ⟨hf, fun k hk => (hbest K hK (he ▸ h1.1)).trans ?_⟩
  rw [← he]
  exact h1.2 k hk

end ExperimentLib.Optimization
