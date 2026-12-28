module

public import ExperimentLib.Optimization.ConeQuadratic

/-!
# Stability of quadratic programs over a sign cone

A near-minimizer over a set that is close to a sign cone on a large ball, of an objective that is
uniformly close to a positive definite quadratic there, is close to the minimizer of the quadratic
over the cone. The bounds are uniform over bounded linear terms, so the lemma applies to random
programs on events of large probability. It replaces epi-convergence in the asymptotics of
constrained estimators.

## Main definitions

* `IsNearCone C A B R δ`: `C` is within `δ` of `signCone A B` on the ball of radius `R`.

## Main results

* `exists_norm_sub_coneArgmin_le`: stability for bounded near-minimizers of a general objective.
* `exists_norm_sub_coneArgmin_le_of_quad`: stability in all data of a quadratic program.
* `isNearCone_box`: a box whose relevant bounds are nearly zero, or far away, is close to a cone.
-/

@[expose] public section

open Matrix Metric Set

namespace ExperimentLib.Optimization

variable {ι : Type*} [Fintype ι]

/-- [On the ball of radius `R`, the points of `C` violate the constraints of the cone by at most
`δ`, and every point of the cone is within `δ` of a point of `C`](goal). -/
def IsNearCone (C : Set (ι → ℝ)) (A B : Set ι) (R δ : ℝ) : Prop :=
  (∀ k ∈ C, ‖k‖ ≤ R → (∀ i ∈ A, |k i| ≤ δ) ∧ ∀ i ∈ B, k i ≤ δ) ∧
    ∀ k ∈ signCone A B, ‖k‖ ≤ R → ∃ k' ∈ C, ‖k' - k‖ ≤ δ

variable {H : Matrix ι ι ℝ} {A B : Set ι}

theorem IsNearCone.mono {C : Set (ι → ℝ)} {R R' δ δ' : ℝ} (h : IsNearCone C A B R δ) (hR : R' ≤ R)
    (hδ : δ ≤ δ') : IsNearCone C A B R' δ' :=
  ⟨fun k hk hkR => ⟨fun i hi => ((h.1 k hk (hkR.trans hR)).1 i hi).trans hδ,
      fun i hi => ((h.1 k hk (hkR.trans hR)).2 i hi).trans hδ⟩,
    fun k hk hkR => (h.2 k hk (hkR.trans hR)).imp fun _ h1 => ⟨h1.1, h1.2.trans hδ⟩⟩

/-- [A point that nearly satisfies the constraints is close to the cone](goal). -/
theorem exists_mem_signCone_near {h : ι → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (hA : ∀ i ∈ A, |h i| ≤ δ)
    (hB : ∀ i ∈ B, h i ≤ δ) : ∃ p ∈ signCone A B, ‖p - h‖ ≤ δ := by
  classical
  refine ⟨fun i => if i ∈ A then 0 else if i ∈ B then min (h i) 0 else h i,
    ⟨fun i hi => by simp [hi], fun i hi => ?_⟩, (pi_norm_le_iff_of_nonneg hδ).mpr fun i => ?_⟩
  · by_cases hi' : i ∈ A <;> simp [hi, hi']
  · rw [Pi.sub_apply, Real.norm_eq_abs]
    by_cases hi : i ∈ A
    · simpa [hi] using hA i hi
    · by_cases hi' : i ∈ B
      · have := hB i hi'
        simp only [hi, hi', ite_true, ite_false]
        rcases le_total (h i) 0 with h0 | h0
        · rw [min_eq_left h0, sub_self, abs_zero]; exact hδ
        · rw [min_eq_right h0, zero_sub, abs_neg, abs_of_nonneg h0]; exact this
      · simpa [hi, hi'] using hδ

theorem continuous_coneQuad_prod :
    Continuous fun p : (ι → ℝ) × (ι → ℝ) => coneQuad H p.1 p.2 := by
  unfold coneQuad
  exact (Continuous.dotProduct continuous_fst continuous_snd).add (continuous_const.mul
    (Continuous.dotProduct continuous_snd (Continuous.matrix_mulVec continuous_const
      continuous_snd)))

/-- **Stability.** For a [positive definite `H`](hyp:hH) and bounds `M` and `ε`, there are a radius
`R` and a tolerance `δ` such that the following holds for all `‖g‖ ≤ M`. If `C` is within `δ` of the
cone on the ball of radius `R`, the objective `Z` is within `δ` of `g · k + (1/2) k · H k` on that
part of `C`, and `h ∈ C` with `‖h‖ ≤ M` minimizes `Z` over that part up to `δ`, then [`h` is within
`ε` of the minimizer of the quadratic over the cone](goal). -/
theorem exists_norm_sub_coneArgmin_le (hH : H.PosDef) (A B : Set ι) (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ R, M ≤ R ∧ ∀ (g h : ι → ℝ) (C : Set (ι → ℝ)) (Z : (ι → ℝ) → ℝ), ‖g‖ ≤ M → ‖h‖ ≤ M →
      IsNearCone C A B R δ → (∀ k ∈ C, ‖k‖ ≤ R → |Z k - coneQuad H g k| ≤ δ) → h ∈ C →
      (∀ k ∈ C, ‖k‖ ≤ R → Z h ≤ Z k + δ) → ‖h - coneArgmin H A B g‖ ≤ ε := by
  obtain ⟨c, hc, hcurv⟩ := exists_mul_norm_sq_le hH
  -- the solutions are bounded
  obtain ⟨R₁, hR₁⟩ := ((isCompact_closedBall (0 : ι → ℝ) M).image
    (continuous_coneArgmin hH A B)).isBounded.exists_norm_le
  set R := max R₁ M + 1 with hR
  have h1 : R₁ + 1 ≤ R := by rw [hR]; gcongr; exact le_max_left _ _
  have h2 : M + 1 ≤ R := by rw [hR]; gcongr; exact le_max_right _ _
  set η := c * (ε / 2) ^ 2 / 10 with hη
  have hη0 : 0 < η := by positivity
  -- the quadratic is uniformly continuous on bounded sets
  have huc := ((isCompact_closedBall (0 : ι → ℝ) M).prod
    (isCompact_closedBall (0 : ι → ℝ) R)).uniformContinuousOn_of_continuous
      (continuous_coneQuad_prod (H := H)).continuousOn
  obtain ⟨δ₁, hδ₁, h3⟩ := Metric.uniformContinuousOn_iff_le.mp huc η hη0
  refine ⟨min (min δ₁ η) (min 1 (ε / 2)), by positivity, R, by linarith, ?_⟩
  set δ := min (min δ₁ η) (min 1 (ε / 2)) with hδ
  have hδ0 : 0 < δ := by positivity
  have d1 : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have d2 : δ ≤ η := (min_le_left _ _).trans (min_le_right _ _)
  have d3 : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have d4 : δ ≤ ε / 2 := (min_le_right _ _).trans (min_le_right _ _)
  intro g h C Z hg hh hC hZ hhC hmin
  have hq : ∀ x y : ι → ℝ, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖x - y‖ ≤ δ →
      |coneQuad H g x - coneQuad H g y| ≤ η := fun x y hx hy hxy => by
    have := h3 (g, x) ⟨mem_closedBall_zero_iff.mpr hg, mem_closedBall_zero_iff.mpr hx⟩ (g, y)
      ⟨mem_closedBall_zero_iff.mpr hg, mem_closedBall_zero_iff.mpr hy⟩ (by
        rw [Prod.dist_eq, dist_self, dist_eq_norm]
        exact max_le hδ₁.le (hxy.trans d1))
    rwa [Real.dist_eq] at this
  set z := coneArgmin H A B g with hz
  have hz1 : IsConeArgmin H A B g z := isConeArgmin_coneArgmin hH A B g
  have hzR : ‖z‖ ≤ R₁ := hR₁ _ ⟨g, mem_closedBall_zero_iff.mpr hg, rfl⟩
  obtain ⟨p, hp, hph⟩ := exists_mem_signCone_near hδ0.le (hC.1 h hhC (by linarith)).1
    (hC.1 h hhC (by linarith)).2
  obtain ⟨k, hk, hkz⟩ := hC.2 z hz1.1 (by linarith)
  have hpR : ‖p‖ ≤ R := by linarith [norm_le_norm_add_norm_sub' p h]
  have hkR : ‖k‖ ≤ R := by linarith [norm_le_norm_add_norm_sub' k z]
  have e1 := abs_le.mp (hq p h hpR (by linarith) hph)
  have e2 := abs_le.mp (hq k z hkR (by linarith) hkz)
  have e3 := abs_le.mp (hZ h hhC (by linarith))
  have e4 := abs_le.mp (hZ k hk hkR)
  have e5 := hmin k hk hkR
  have e6 := hz1.le_sub hH hp
  have e7 := hcurv (p - z)
  have e8 : c * ‖p - z‖ ^ 2 ≤ c * (ε / 2) ^ 2 := by
    have : c * (ε / 2) ^ 2 = 10 * η := by rw [hη]; ring
    rw [this]
    linarith [e1.2, e2.2, e3.1, e4.2]
  have e9 : ‖p - z‖ ≤ ε / 2 :=
    le_of_sq_le_sq (le_of_mul_le_mul_left e8 hc) (by positivity)
  calc ‖h - z‖ ≤ ‖h - p‖ + ‖p - z‖ := norm_sub_le_norm_sub_add_norm_sub h p z
    _ ≤ ε := by rw [norm_sub_rev h p]; linarith

/-- [The change of the objective when the matrix changes](goal). -/
theorem abs_coneQuad_sub_le {H' : Matrix ι ι ℝ} {δ : ℝ} (hH' : ∀ i k, |H' i k - H i k| ≤ δ)
    (g h : ι → ℝ) :
    |coneQuad H' g h - coneQuad H g h| ≤ (Fintype.card ι : ℝ) ^ 2 * δ * ‖h‖ ^ 2 := by
  have e : coneQuad H' g h - coneQuad H g h =
      2⁻¹ * ∑ i, ∑ k, h i * ((H' i k - H i k) * h k) := by
    simp only [coneQuad, dotProduct, mulVec, Finset.mul_sum, sub_mul, mul_sub,
      Finset.sum_sub_distrib]
    ring
  have h1 : |∑ i, ∑ k, h i * ((H' i k - H i k) * h k)| ≤ ∑ _i : ι, ∑ _k : ι, δ * ‖h‖ ^ 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_))
    rw [abs_mul, abs_mul]
    have a1 := norm_le_pi_norm h i
    have a2 := norm_le_pi_norm h k
    rw [Real.norm_eq_abs] at a1 a2
    have a3 : 0 ≤ δ := (abs_nonneg _).trans (hH' i k)
    calc _ ≤ ‖h‖ * (δ * ‖h‖) := by gcongr; exact hH' i k
      _ = _ := by ring
  have h2 : ∑ _i : ι, ∑ _k : ι, δ * ‖h‖ ^ 2 = (Fintype.card ι : ℝ) ^ 2 * δ * ‖h‖ ^ 2 := by
    simp [pow_two, mul_assoc]
  rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
  rw [h2] at h1
  linarith [abs_nonneg (∑ i, ∑ k, h i * ((H' i k - H i k) * h k))]

/-- **Coercivity.** For matrices near a [positive definite `H`](hyp:hH) and bounded linear terms,
[points with a bounded objective are bounded](goal). -/
theorem exists_norm_le_of_coneQuad_le (hH : H.PosDef) (M : ℝ) :
    ∃ δ > 0, ∃ R, ∀ (H' : Matrix ι ι ℝ) (g h : ι → ℝ), (∀ i k, |H' i k - H i k| ≤ δ) → ‖g‖ ≤ M →
      coneQuad H' g h ≤ M → ‖h‖ ≤ R := by
  obtain ⟨c, hc, hcurv⟩ := exists_mul_norm_sq_le hH
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  refine ⟨c / (4 * (n ^ 2 + 1)), by positivity, 1 + 4 * (n * |M| + |M|) / c,
    fun H' g h hH' hg hle => ?_⟩
  by_contra hcon
  rw [not_le] at hcon
  have hR : 0 ≤ 4 * (n * |M| + |M|) / c := by positivity
  have h1 := (abs_le.mp (abs_coneQuad_sub_le hH' g h)).1
  have h2 := (abs_le.mp (abs_dotProduct_le g h)).1
  have h3 := hcurv h
  have h4 : n ^ 2 * (c / (4 * (n ^ 2 + 1))) * ‖h‖ ^ 2 ≤ c / 4 * ‖h‖ ^ 2 := by
    gcongr
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h5 : n * (‖g‖ * ‖h‖) ≤ n * |M| * ‖h‖ := by
    rw [mul_assoc]; gcongr; exact hg.trans (le_abs_self M)
  have h6 : c / 4 * ‖h‖ ^ 2 ≤ n * |M| * ‖h‖ + |M| := by
    have : coneQuad H g h = g ⬝ᵥ h + 2⁻¹ * (h ⬝ᵥ H *ᵥ h) := rfl
    linarith [le_abs_self M]
  have h7 : 1 ≤ ‖h‖ := by linarith
  have h8 : c / 4 * ‖h‖ ≤ n * |M| + |M| := by
    have h9 : |M| ≤ |M| * ‖h‖ := le_mul_of_one_le_right (abs_nonneg _) h7
    have h10 : c / 4 * ‖h‖ * ‖h‖ ≤ (n * |M| + |M|) * ‖h‖ := by nlinarith
    exact le_of_mul_le_mul_right h10 (by linarith)
  have h9 : 4 * (n * |M| + |M|) / c < ‖h‖ := by linarith
  rw [div_lt_iff₀ hc] at h9
  linarith

/-- **Stability of quadratic programs.** For a [positive definite `H`](hyp:hH) and bounds `M` and
`ε`, there are a radius `R` and a tolerance `δ` such that the following holds for all `‖g‖ ≤ M`. If
the entries of `H'` are within `δ` of those of `H`, the constraint set `C` is within `δ` of the cone
on the ball of radius `R`, and `h` minimizes `g · k + (1/2) k · H' k` over `C` up to `δ`, then [`h`
is within `ε` of the minimizer for `H` over the cone](goal). Neither convexity of `C` nor symmetry
of `H'` is needed. -/
theorem exists_norm_sub_coneArgmin_le_of_quad (hH : H.PosDef) (A B : Set ι) (M : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ∃ R, ∀ (H' : Matrix ι ι ℝ) (g h : ι → ℝ) (C : Set (ι → ℝ)),
      (∀ i k, |H' i k - H i k| ≤ δ) → ‖g‖ ≤ M → IsNearCone C A B R δ → h ∈ C →
      (∀ k ∈ C, coneQuad H' g h ≤ coneQuad H' g k + δ) → ‖h - coneArgmin H A B g‖ ≤ ε := by
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  -- the objective at a point near zero is bounded
  obtain ⟨Q, hQ⟩ := ((isCompact_closedBall (0 : ι → ℝ) M).prod
    (isCompact_closedBall (0 : ι → ℝ) 1)).exists_bound_of_continuousOn
      (continuous_coneQuad_prod (H := H)).continuousOn
  set M₁ := max M (Q + n ^ 2 + 1) with hM₁
  obtain ⟨δ₁, hδ₁, R₁, h1⟩ := exists_norm_le_of_coneQuad_le hH M₁
  set M₂ := max M R₁ with hM₂
  obtain ⟨δ₂, hδ₂, R, hR, h2⟩ := exists_norm_sub_coneArgmin_le hH A B M₂ hε
  set K := n ^ 2 * R ^ 2 + 1 with hK
  have hK0 : 0 < K := by positivity
  set δ := min (min δ₁ (δ₂ / K)) (min δ₂ 1) with hδ
  have hδ0 : 0 < δ := by positivity
  have d1 : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have d2 : δ ≤ δ₂ / K := (min_le_left _ _).trans (min_le_right _ _)
  have d3 : δ ≤ δ₂ := (min_le_right _ _).trans (min_le_left _ _)
  have d4 : δ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ, hδ0, max R 0, fun H' g h C hH' hg hC hh hmin => ?_⟩
  obtain ⟨k, hk, hk0⟩ := hC.2 0 zero_mem_signCone (by simp)
  rw [sub_zero] at hk0
  have hk1 : ‖k‖ ≤ 1 := hk0.trans d4
  have e1 := hQ (g, k) ⟨mem_closedBall_zero_iff.mpr hg, mem_closedBall_zero_iff.mpr hk1⟩
  rw [Real.norm_eq_abs] at e1
  have e2 := (abs_le.mp (abs_coneQuad_sub_le hH' g k)).2
  have e3 : n ^ 2 * δ * ‖k‖ ^ 2 ≤ n ^ 2 := by
    have : δ * ‖k‖ ^ 2 ≤ 1 := by
      nlinarith [norm_nonneg k, mul_le_mul hk1 hk1 (norm_nonneg k) zero_le_one]
    nlinarith [sq_nonneg n]
  have e4 := hmin k hk
  have hhR : ‖h‖ ≤ R₁ := h1 H' g h (fun i j => (hH' i j).trans d1) (hg.trans (le_max_left _ _))
    (le_trans (by linarith [(abs_le.mp e1).2]) (le_max_right _ _))
  refine h2 g h C (coneQuad H' g) (hg.trans (le_max_left _ _)) (hhR.trans (le_max_right _ _))
    (hC.mono (le_max_left _ _) d3) (fun k _ hkR => ?_) hh fun k hk _ => (hmin k hk).trans
      (by linarith)
  refine (abs_coneQuad_sub_le hH' g k).trans ?_
  have hR2 : ‖k‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg k) hkR 2
  calc n ^ 2 * δ * ‖k‖ ^ 2 ≤ n ^ 2 * (δ₂ / K) * R ^ 2 := by gcongr
    _ = δ₂ * (n ^ 2 * R ^ 2 / K) := by ring
    _ ≤ δ₂ * 1 := by
        gcongr
        rw [div_le_one hK0]; linarith
    _ = δ₂ := mul_one _

/-- **Boxes.** Let [the bounds of the coordinates in `A` be within `δ` of zero](hyp:hA), [the upper
bounds of those in `B` be within `δ` of zero and their lower bounds below `-R`](hyp:hB), and [the
other bounds lie beyond `-R` and `R`](hyp:hO). Then [the box is within `δ` of the cone on the ball
of radius `R`](goal). -/
theorem isNearCone_box {lo up : ι → ℝ} {R δ : ℝ} (hδ : 0 ≤ δ) (hle : ∀ i, lo i ≤ up i)
    (hA : ∀ i ∈ A, -δ ≤ lo i ∧ up i ≤ δ) (hB : ∀ i ∈ B, lo i ≤ -R ∧ |up i| ≤ δ)
    (hO : ∀ i ∉ A, i ∉ B → lo i ≤ -R ∧ R ≤ up i) :
    IsNearCone {k | ∀ i, lo i ≤ k i ∧ k i ≤ up i} A B R δ := by
  refine ⟨fun k hk _ => ⟨fun i hi => abs_le.mpr ⟨(hA i hi).1.trans (hk i).1,
    (hk i).2.trans (hA i hi).2⟩, fun i hi => (hk i).2.trans ((le_abs_self _).trans (hB i hi).2)⟩,
    fun k hk hkR => ⟨fun i => max (lo i) (min (k i) (up i)), fun i => ⟨le_max_left _ _,
      max_le (hle i) (min_le_right _ _)⟩, (pi_norm_le_iff_of_nonneg hδ).mpr fun i => ?_⟩⟩
  have h1 := abs_le.mp ((norm_le_pi_norm k i).trans hkR)
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  by_cases hiA : i ∈ A
  · have h2 := hA i hiA
    have h3 := hle i
    rw [hk.1 i hiA, sub_zero]
    exact ⟨h2.1.trans (le_max_left _ _), max_le (h3.trans h2.2) ((min_le_right _ _).trans h2.2)⟩
  · by_cases hiB : i ∈ B
    · have h2 := hB i hiB
      have h3 := abs_le.mp h2.2
      have h4 := hk.2 i hiB
      rw [max_eq_right (le_min (h2.1.trans h1.1) (hle i))]
      rcases le_total (k i) (up i) with h5 | h5
      · rw [min_eq_left h5]; constructor <;> linarith
      · rw [min_eq_right h5]; constructor <;> linarith
    · have h2 := hO i hiA hiB
      rw [min_eq_left (h1.2.trans h2.2), max_eq_right (h2.1.trans h1.1), sub_self]
      exact ⟨by linarith, hδ⟩

end ExperimentLib.Optimization
