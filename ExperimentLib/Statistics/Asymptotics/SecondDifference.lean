module

public import ExperimentLib.Statistics.Asymptotics.NumericalHessian
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.Taylor

/-!
# The bias of a second difference

The second difference with step `e` of a function that is four times continuously differentiable at
`y` differs from the second derivative by `O(e²)`. For a function that is three times continuously
differentiable, the second difference is Lipschitz in the point at which it is taken, uniformly in
the step.

## Main results

* `exists_abs_secondDifference_sub_le`: the bias.
* `abs_secondDifference_le_of_hessian`: the second difference is at most the largest Hessian.
* `exists_abs_secondDifference_sub_secondDifference_le`: the Lipschitz bound.

## References

* [liao2024bootstrapping] Liao and Kroer, "Bootstrapping Fisher Market Equilibrium and First-Price
  Pacing Equilibrium" (arXiv:2402.02303), Theorem 9.
-/

open Finset Filter Topology

@[expose] public section

namespace ExperimentLib.Statistics.Asymptotics

section Line

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The second derivative along a line. -/
theorem iteratedDeriv_two_line {f : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y) (d : E) :
    iteratedDeriv 2 (fun s : ℝ => f (y + s • d)) 0 = fderiv ℝ (fderiv ℝ f) y d d := by
  have hl : ∀ s : ℝ, HasDerivAt (fun s : ℝ => y + s • d) d s := fun s => by
    simpa using ((hasDerivAt_id s).smul_const d).const_add y
  have hc : Tendsto (fun s : ℝ => y + s • d) (𝓝 0) (𝓝 y) := by
    have := (hl 0).continuousAt.tendsto
    simpa using this
  have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun s : ℝ => f (y + s • d))
      (fderiv ℝ f (y + s • d) d) s := by
    have := hc.eventually (hf.eventually (by simp))
    filter_upwards [this] with s hs
    exact (hs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s (hl s)
  have h2 : HasDerivAt (fun s : ℝ => fderiv ℝ f (y + s • d) d) (fderiv ℝ (fderiv ℝ f) y d d) 0 := by
    have k : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) y) (y + (0 : ℝ) • d) := by
      rw [zero_smul, add_zero]
      exact ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
    have k2 := k.comp_hasDerivAt (0 : ℝ) (hl 0)
    exact k2.clm_apply (hasDerivAt_const (0 : ℝ) d) |>.congr_deriv (by simp)
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have h3 : deriv (fun s : ℝ => f (y + s • d)) =ᶠ[𝓝 0] fun s => fderiv ℝ f (y + s • d) d :=
    h1.mono fun s hs => hs.deriv
  rw [h3.deriv_eq]
  exact h2.deriv

/-- [The symmetric second difference along a line](goal) of [a function that is four times
continuously differentiable at `y`](hyp:hf) is the second derivative up to `O(s⁴)`. -/
theorem exists_abs_symmetric_sub_le {f : E → ℝ} {y : E} (hf : ContDiffAt ℝ 4 f y) (d : E) :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ ∀ s ∈ Set.Icc 0 r,
      |f (y + s • d) + f (y - s • d) - 2 * f y - s ^ 2 * fderiv ℝ (fderiv ℝ f) y d d| ≤
        C * s ^ 4 := by
  let g : ℝ → ℝ := fun s => f (y + s • d)
  have hg : ContDiffAt ℝ 4 g 0 := by
    have h0 : ContDiffAt ℝ 4 f (y + (0 : ℝ) • d) := by simpa using hf
    exact h0.comp (0 : ℝ) (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))
  have hg' : ContDiffAt ℝ 4 (fun s => g (-s)) 0 := by
    have h0 : ContDiffAt ℝ 4 g (-(0 : ℝ)) := by simpa using hg
    exact h0.comp (0 : ℝ) contDiffAt_id.neg
  obtain ⟨r, hr, h1⟩ := Metric.eventually_nhds_iff.mp
    ((hg.eventually (by simp)).and (hg'.eventually (by simp)))
  have hmem : ∀ s ∈ Set.Icc (0 : ℝ) (r / 2), dist s 0 < r := fun s hs => by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]; linarith [hs.2]
  have hr2 : 0 < r / 2 := by positivity
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (r / 2) := ⟨le_rfl, hr2.le⟩
  have hu : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) (r / 2)) := uniqueDiffOn_Icc hr2
  obtain ⟨C₁, hC₁⟩ := exists_taylor_mean_remainder_bound (n := 3)
    (a := 0) (b := r / 2) (f := g) fun s hs =>
      ((h1 (hmem s hs)).1.of_le (by norm_num)).contDiffWithinAt
  obtain ⟨C₂, hC₂⟩ := exists_taylor_mean_remainder_bound (n := 3)
    (a := 0) (b := r / 2) (f := fun s => g (-s)) fun s hs =>
      ((h1 (hmem s hs)).2.of_le (by norm_num)).contDiffWithinAt
  have e1 : ∀ n ≤ 3, iteratedDerivWithin n g (Set.Icc 0 (r / 2)) 0 = iteratedDeriv n g 0 :=
    fun n hn => iteratedDerivWithin_eq_iteratedDeriv hu
      (hg.of_le (by exact_mod_cast hn.trans (by norm_num))) h0
  have e2 : ∀ n ≤ 3, iteratedDerivWithin n (fun s => g (-s)) (Set.Icc 0 (r / 2)) 0 =
      (-1) ^ n * iteratedDeriv n g 0 := fun n hn => by
    rw [iteratedDerivWithin_eq_iteratedDeriv hu
      (hg'.of_le (by exact_mod_cast hn.trans (by norm_num))) h0, iteratedDeriv_comp_neg]
    simp
  refine ⟨|C₁| + |C₂|, r / 2, by positivity, hr2, fun s hs => ?_⟩
  have k1 := hC₁ s hs
  have k2 := hC₂ s hs
  simp only [taylorWithinEval_succ, taylor_within_zero_eval, e1 _ (by norm_num : 1 ≤ 3),
    e1 _ (by norm_num : 2 ≤ 3), e1 _ (le_refl 3), e2 _ (by norm_num : 1 ≤ 3),
    e2 _ (by norm_num : 2 ≤ 3), e2 _ (le_refl 3), Real.norm_eq_abs, sub_zero, zero_add, smul_eq_mul,
    Nat.reduceAdd] at k1 k2
  have e3 : iteratedDeriv 2 g 0 = fderiv ℝ (fderiv ℝ f) y d d :=
    iteratedDeriv_two_line (hf.of_le (by norm_num)) d
  have hs4 : 0 ≤ s ^ 4 := by positivity
  have k1' := k1.trans (mul_le_mul_of_nonneg_right (le_abs_self C₁) hs4)
  have k2' := k2.trans (mul_le_mul_of_nonneg_right (le_abs_self C₂) hs4)
  have g1 : g s = f (y + s • d) := rfl
  have g2 : g (-s) = f (y - s • d) := by simp [g, sub_eq_add_neg]
  have g3 : g 0 = f y := by simp [g]
  rw [← g1, ← g2, ← g3, ← e3]
  rw [neg_zero] at k2'
  refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans ((add_le_add k1' k2').trans_eq
    (add_mul _ _ _).symm))
  congr 1
  norm_num [Nat.factorial]
  ring

end Line

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The bias of the second difference.** If [`f` is four times continuously differentiable at
`y`](hyp:hf), [its second difference at `y` with a small step `e` is within `C e²` of the second
derivative](goal). -/
theorem exists_abs_secondDifference_sub_le {f : (ι → ℝ) → ℝ} {y : ι → ℝ}
    (hf : ContDiffAt ℝ 4 f y) (i k : ι) :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ ∀ e, 0 < e → e ≤ r → |secondDifference f y e i k -
      fderiv ℝ (fderiv ℝ f) y (Pi.single i 1) (Pi.single k 1)| ≤ C * e ^ 2 := by
  obtain ⟨C₁, r₁, hC₁, hr₁, h1⟩ := exists_abs_symmetric_sub_le hf (Pi.single i 1 + Pi.single k 1)
  obtain ⟨C₂, r₂, hC₂, hr₂, h2⟩ := exists_abs_symmetric_sub_le hf (Pi.single i 1 - Pi.single k 1)
  have hsymm : ∀ a b, fderiv ℝ (fderiv ℝ f) y a b = fderiv ℝ (fderiv ℝ f) y b a :=
    hf.isSymmSndFDerivAt (by simp; norm_num)
  refine ⟨(C₁ + C₂) / 4, min r₁ r₂, by positivity, lt_min hr₁ hr₂, fun e he her => ?_⟩
  have k1 := h1 e ⟨he.le, her.trans (min_le_left _ _)⟩
  have k2 := h2 e ⟨he.le, her.trans (min_le_right _ _)⟩
  set Q := fderiv ℝ (fderiv ℝ f) y
  have hQ : Q (Pi.single i 1 + Pi.single k 1) (Pi.single i 1 + Pi.single k 1) -
      Q (Pi.single i 1 - Pi.single k 1) (Pi.single i 1 - Pi.single k 1) =
        4 * Q (Pi.single i 1) (Pi.single k 1) := by
    simp only [map_add, map_sub, _root_.add_apply, _root_.sub_apply,
      hsymm (Pi.single k 1) (Pi.single i 1)]
    ring
  have a1 : y + e • (Pi.single i 1 + Pi.single k 1) =
      y + e • Pi.single i 1 + e • Pi.single k (1 : ℝ) := by rw [smul_add]; abel
  have a2 : y - e • (Pi.single i 1 + Pi.single k 1) =
      y - e • Pi.single i 1 - e • Pi.single k (1 : ℝ) := by rw [smul_add]; abel
  have a3 : y + e • (Pi.single i 1 - Pi.single k 1) =
      y + e • Pi.single i 1 - e • Pi.single k (1 : ℝ) := by rw [smul_sub]; abel
  have a4 : y - e • (Pi.single i 1 - Pi.single k 1) =
      y - e • Pi.single i 1 + e • Pi.single k (1 : ℝ) := by rw [smul_sub]; abel
  rw [a1, a2] at k1
  rw [a3, a4] at k2
  have he2 : 0 < 4 * e ^ 2 := by positivity
  have e1 : secondDifference f y e i k - Q (Pi.single i 1) (Pi.single k 1) =
      ((f (y + e • Pi.single i 1 + e • Pi.single k 1) +
          f (y - e • Pi.single i 1 - e • Pi.single k 1) - 2 * f y -
          e ^ 2 * Q (Pi.single i 1 + Pi.single k 1) (Pi.single i 1 + Pi.single k 1)) -
        (f (y + e • Pi.single i 1 - e • Pi.single k 1) +
          f (y - e • Pi.single i 1 + e • Pi.single k 1) - 2 * f y -
          e ^ 2 * Q (Pi.single i 1 - Pi.single k 1) (Pi.single i 1 - Pi.single k 1))) /
        (4 * e ^ 2) := by
    rw [secondDifference, eq_div_iff he2.ne', sub_mul, div_mul_cancel₀ _ he2.ne']
    linear_combination e ^ 2 * hQ
  rw [e1, abs_div, abs_of_pos he2, div_le_iff₀ he2]
  refine (abs_sub _ _).trans ((add_le_add k1 k2).trans_eq ?_)
  ring

/-- If [`f` is twice differentiable on a ball around `y`](hyp:hf,hf2), with [Hessian at most
`K`](hyp:hK), then [its second differences with steps at most half the radius are at most
`K`](goal). -/
theorem abs_secondDifference_le_of_hessian {f : (ι → ℝ) → ℝ} {y : ι → ℝ} {r K e : ℝ}
    (hf : ∀ z ∈ Metric.closedBall y r, DifferentiableAt ℝ f z)
    (hf2 : ∀ z ∈ Metric.closedBall y r, DifferentiableAt ℝ (fderiv ℝ f) z)
    (hK : ∀ z ∈ Metric.closedBall y r, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ K) (he : 0 < e)
    (her : 2 * e ≤ r) (i k : ι) : |secondDifference f y e i k| ≤ K := by
  set a : ι → ℝ := e • Pi.single i 1 with ha
  set c : ι → ℝ := e • Pi.single k 1 with hcdef
  have hn : ∀ j : ι, ‖e • (Pi.single j 1 : ι → ℝ)‖ = e := fun j => by
    rw [norm_smul, Pi.norm_single, norm_one, mul_one, Real.norm_of_nonneg he.le]
  have hr0 : 0 ≤ r := by linarith
  have hK0 : 0 ≤ K := (norm_nonneg (fderiv ℝ (fderiv ℝ f) y)).trans
    (hK y (Metric.mem_closedBall_self hr0))
  have hball : ∀ z ∈ Metric.closedBall y e, ∀ d : ι → ℝ, ‖d‖ = e →
      z + d ∈ Metric.closedBall y r := fun z hz d hd => by
    rw [mem_closedBall_iff_norm] at hz ⊢
    calc ‖z + d - y‖ = ‖(z - y) + d‖ := by congr 1; abel
      _ ≤ e + e := (norm_add_le _ _).trans (add_le_add hz hd.le)
      _ ≤ r := by linarith
  let p : (ι → ℝ) → ℝ := fun z => f (z + c) - f (z + -c)
  have hp : ∀ z ∈ Metric.closedBall y e, HasFDerivWithinAt p
      (fderiv ℝ f (z + c) - fderiv ℝ f (z + -c)) (Metric.closedBall y e) z := fun z hz => by
    have h1 := (hasFDerivAt_comp_add_right c).mpr (hf _ (hball z hz c (hn k))).hasFDerivAt
    have h2 := (hasFDerivAt_comp_add_right (-c)).mpr
      (hf _ (hball z hz (-c) (by rw [norm_neg]; exact hn k))).hasFDerivAt
    exact (h1.sub h2).hasFDerivWithinAt
  have hp2 : ∀ z ∈ Metric.closedBall y e, ‖fderiv ℝ f (z + c) - fderiv ℝ f (z + -c)‖ ≤
      K * (2 * e) := fun z hz => by
    have := (convex_closedBall y r).norm_image_sub_le_of_norm_fderiv_le hf2 hK
      (hball z hz (-c) (by rw [norm_neg]; exact hn k)) (hball z hz c (hn k))
    refine this.trans (mul_le_mul_of_nonneg_left ?_ hK0)
    calc ‖z + c - (z + -c)‖ = ‖c + c‖ := by congr 1; abel
      _ ≤ 2 * e := (norm_add_le _ _).trans (by rw [hn k]; linarith)
  have hm1 : y + a ∈ Metric.closedBall y e := by
    rw [mem_closedBall_iff_norm, add_sub_cancel_left]; exact (hn i).le
  have hm2 : y - a ∈ Metric.closedBall y e := by
    rw [mem_closedBall_iff_norm, sub_sub_cancel_left, norm_neg]; exact (hn i).le
  have h3 := (convex_closedBall y e).norm_image_sub_le_of_norm_hasFDerivWithin_le hp hp2 hm2 hm1
  have h4 : ‖y + a - (y - a)‖ ≤ 2 * e := by
    calc ‖y + a - (y - a)‖ = ‖a + a‖ := by congr 1; abel
      _ ≤ 2 * e := (norm_add_le _ _).trans (by rw [hn i]; linarith)
  have h5 := h3.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
  have he2 : 0 < 4 * e ^ 2 := by positivity
  rw [secondDifference, abs_div, abs_of_pos he2, div_le_iff₀ he2]
  rw [Real.norm_eq_abs] at h5
  refine le_trans (le_of_eq ?_) (h5.trans_eq (by ring))
  congr 1
  simp only [p, ← sub_eq_add_neg]
  ring

/-- **Second differences are Lipschitz in the base point.** If [`f` is three times continuously
differentiable at `y₀`](hyp:hf), then [near `y₀`, and for small steps `e`, the second differences
of `f` at `y` and at `y'` are within `C ‖y - y'‖`, with `C` not depending on `e`](goal). -/
theorem exists_abs_secondDifference_sub_secondDifference_le {f : (ι → ℝ) → ℝ} {y₀ : ι → ℝ}
    (hf : ContDiffAt ℝ 3 f y₀) (i k : ι) :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ ∀ e, 0 < e → e ≤ r → ∀ y ∈ Metric.closedBall y₀ r,
      ∀ y' ∈ Metric.closedBall y₀ r,
        |secondDifference f y e i k - secondDifference f y' e i k| ≤ C * ‖y - y'‖ := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ f)) y₀ :=
    (hf.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)
  obtain ⟨K, u, hu, hK⟩ := h1.exists_lipschitzOnWith
  have h2 : ∀ᶠ z in 𝓝 y₀, ContDiffAt ℝ 3 f z := hf.eventually (by simp)
  obtain ⟨ρ, hρ, h3⟩ := Metric.eventually_nhds_iff.mp (h2.and (eventually_mem_set.mpr hu))
  refine ⟨K, ρ / 6, K.2, by positivity, fun e he her y hy y' hy' => ?_⟩
  set d := y - y' with hd
  have hball : ∀ z ∈ Metric.closedBall y' (2 * e), dist z y₀ < ρ ∧ dist (z + d) y₀ < ρ :=
    fun z hz => by
      rw [mem_closedBall_iff_norm] at hz hy hy'
      rw [dist_eq_norm, dist_eq_norm]
      constructor
      · calc ‖z - y₀‖ = ‖(z - y') + (y' - y₀)‖ := by congr 1; abel
          _ ≤ 2 * e + ρ / 6 := (norm_add_le _ _).trans (add_le_add hz hy')
          _ < ρ := by linarith
      · calc ‖z + d - y₀‖ = ‖(z - y') + (y - y₀)‖ := by congr 1; rw [hd]; abel
          _ ≤ 2 * e + ρ / 6 := (norm_add_le _ _).trans (add_le_add hz hy)
          _ < ρ := by linarith
  let q : (ι → ℝ) → ℝ := fun z => f (z + d) - f z
  have hc : ∀ z ∈ Metric.closedBall y' (2 * e), ContDiffAt ℝ 3 f (z + d) ∧ ContDiffAt ℝ 3 f z :=
    fun z hz => ⟨(h3 (hball z hz).2).1, (h3 (hball z hz).1).1⟩
  have hq : ∀ z, ContDiffAt ℝ 3 f (z + d) ∧ ContDiffAt ℝ 3 f z →
      HasFDerivAt q (fderiv ℝ f (z + d) - fderiv ℝ f z) z := fun z hz =>
    ((hasFDerivAt_comp_add_right d).mpr (hz.1.differentiableAt (by simp)).hasFDerivAt).sub
      (hz.2.differentiableAt (by simp)).hasFDerivAt
  have hq2 : ∀ z ∈ Metric.closedBall y' (2 * e), HasFDerivAt (fderiv ℝ q)
      (fderiv ℝ (fderiv ℝ f) (z + d) - fderiv ℝ (fderiv ℝ f) z) z := fun z hz => by
    have k1 : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ 3 f (w + d) ∧ ContDiffAt ℝ 3 f w := by
      refine Eventually.and ?_ ((hc z hz).2.eventually (by simp))
      exact ((continuous_add_const d).tendsto z).eventually ((hc z hz).1.eventually (by simp))
    have k2 : fderiv ℝ q =ᶠ[𝓝 z] fun w => fderiv ℝ f (w + d) - fderiv ℝ f w :=
      k1.mono fun w hw => (hq w hw).fderiv
    refine HasFDerivAt.congr_of_eventuallyEq ?_ k2
    have k3 : ∀ w, ContDiffAt ℝ 3 f w → HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) w) w :=
      fun w hw => ((hw.fderiv_right (m := 2) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
    exact ((hasFDerivAt_comp_add_right d).mpr (k3 _ (hc z hz).1)).sub (k3 _ (hc z hz).2)
  have h4 := abs_secondDifference_le_of_hessian (f := q) (y := y') (r := 2 * e) (K := K * ‖d‖)
    (fun z hz => (hq z (hc z hz)).differentiableAt) (fun z hz => (hq2 z hz).differentiableAt)
    (fun z hz => by
      rw [(hq2 z hz).fderiv]
      have := hK.norm_sub_le (h3 (hball z hz).2).2 (h3 (hball z hz).1).2
      rwa [add_sub_cancel_left] at this) he le_rfl i k
  refine le_trans (le_of_eq ?_) h4
  congr 1
  have hy : y = y' + d := by rw [hd]; abel
  simp only [secondDifference, q]
  rw [hy, ← sub_div]
  congr 1
  rw [show y' + d + e • Pi.single i 1 + e • Pi.single k (1 : ℝ) =
      y' + e • Pi.single i 1 + e • Pi.single k 1 + d by abel,
    show y' + d + e • Pi.single i 1 - e • Pi.single k (1 : ℝ) =
      y' + e • Pi.single i 1 - e • Pi.single k 1 + d by abel,
    show y' + d - e • Pi.single i 1 + e • Pi.single k (1 : ℝ) =
      y' - e • Pi.single i 1 + e • Pi.single k 1 + d by abel,
    show y' + d - e • Pi.single i 1 - e • Pi.single k (1 : ℝ) =
      y' - e • Pi.single i 1 - e • Pi.single k 1 + d by abel]
  ring

end ExperimentLib.Statistics.Asymptotics
