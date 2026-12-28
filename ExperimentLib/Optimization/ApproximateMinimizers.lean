module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Algebra.Module.Basic

/-!
# Approximate minimizers of two nearby functions

Deterministic steps of the sample average approximation argument. `approxMin f S δ` is the set of
points of `S` whose value is within `δ` of the smallest value on `S`. When approximate minimizers
of `g` on a finite net are approximate minimizers of `f`, the same holds off the net at the price of
a Lipschitz constant times the mesh. When both functions are convex, it is enough to look at a
sublevel set of `f`.

## Main definitions

* `approxMin`: the `δ`-approximate minimizers on a set.

## Main results

* `approxMin_subset_of_net`: from a net to the whole set.
* `approxMin_subset_of_sublevel`: from a sublevel set to the whole set, by convexity.

## References

* [liao2024statistical] Liao and Kroer, "Statistical Inference and A/B Testing in Fisher Markets
  and Paced Auctions" (arXiv:2406.15522), Claims EC.1 and EC.2, after Shapiro, Dentcheva, and
  Ruszczyński, *Lectures on Stochastic Programming*, Section 5.3.
-/

open Set

@[expose] public section

namespace ExperimentLib.Optimization

variable {E : Type*} {f g : E → ℝ} {S C X : Set E} {δ ε ν L a : ℝ}

/-- [The points of `S`](goal) at which [`f`](hyp:f) is within [`δ`](hyp:δ) of its smallest value on
[`S`](hyp:S). -/
def approxMin (f : E → ℝ) (S : Set E) (δ : ℝ) : Set E := {x ∈ S | ∀ y ∈ S, f x ≤ f y + δ}

/-- When `f` is bounded below on a nonempty `S`, [`approxMin f S δ` is the set where `f` is at most
its infimum over `S` plus `δ`](goal). -/
theorem mem_approxMin_iff_le_sInf (hS : S.Nonempty) (hf : BddBelow (f '' S)) {x : E} :
    x ∈ approxMin f S δ ↔ x ∈ S ∧ f x ≤ sInf (f '' S) + δ := by
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h y hy => ?_⟩
  · rw [← sub_le_iff_le_add]
    refine le_csInf (hS.image f) ?_
    rintro _ ⟨y, hy, rfl⟩
    linarith [h y hy]
  · linarith [csInf_le hf (mem_image_of_mem f hy)]

theorem approxMin_mono (h : δ ≤ ε) : approxMin f S δ ⊆ approxMin f S ε :=
  fun _ hx => ⟨hx.1, fun y hy => (hx.2 y hy).trans (by linarith)⟩

/-- **From a net to the whole set (Claim EC.1).** Let [`f` and `g` be `L`-Lipschitz on
`C`](hyp:hf,hg), [`X ⊆ S ⊆ C`](hyp:hXS,hSC), [`X` within `ν` of every point of `S`](hyp:hnet), and
[a minimizer of `f` over `C` in `X`](hyp:hz,hmin). If [on `X` the `(δ + L ν)`-approximate minimizers
of `g` are `(ε - L ν)`-approximate minimizers of `f`](hyp:h), then [every `δ`-approximate minimizer
of `g` on `S` is an `ε`-approximate minimizer of `f` on `C`](goal). -/
theorem approxMin_subset_of_net [PseudoMetricSpace E] {z : E} (hL : 0 ≤ L)
    (hf : ∀ x ∈ C, ∀ y ∈ C, |f x - f y| ≤ L * dist x y)
    (hg : ∀ x ∈ C, ∀ y ∈ C, |g x - g y| ≤ L * dist x y)
    (hXS : X ⊆ S) (hSC : S ⊆ C) (hnet : ∀ x ∈ S, ∃ y ∈ X, dist x y ≤ ν)
    (hz : z ∈ X) (hmin : ∀ y ∈ C, f z ≤ f y)
    (h : approxMin g X (δ + L * ν) ⊆ approxMin f X (ε - L * ν)) :
    approxMin g S δ ⊆ approxMin f C ε := by
  rintro x ⟨hxS, hx⟩
  obtain ⟨y, hyX, hxy⟩ := hnet x hxS
  have hLν := mul_le_mul_of_nonneg_left hxy hL
  have h1 := abs_le.mp (hg x (hSC hxS) y (hSC (hXS hyX)))
  have h2 := abs_le.mp (hf x (hSC hxS) y (hSC (hXS hyX)))
  have hy : y ∈ approxMin g X (δ + L * ν) :=
    ⟨hyX, fun w hw => by linarith [hx w (hXS hw)]⟩
  have h3 := (h hy).2 z hz
  exact ⟨hSC hxS, fun w hw => by linarith [hmin w hw]⟩

/-- **From a sublevel set to the whole set (Claim EC.2).** Let [`g` be convex and `f` continuous on
the convex set `C`](hyp:hg,hfc), let [`S` be the part of `C` where `f` is at most
`m + a`](hyp:hS), and let [`ε < a`](hyp:hε). If [`g` has a `δ`-approximate minimizer on
`S`](hyp:hne) and [those points satisfy `f ≤ m + ε`](hyp:h), then [every `δ`-approximate minimizer
of `g` on `C` is one on `S`](goal). -/
theorem approxMin_subset_of_sublevel [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] {m : ℝ} (hg : ConvexOn ℝ C g) (hfc : ContinuousOn f C)
    (hS : S = {x ∈ C | f x ≤ m + a}) (hε : ε < a) (hne : (approxMin g S δ).Nonempty)
    (h : ∀ x ∈ approxMin g S δ, f x ≤ m + ε) : approxMin g C δ ⊆ approxMin g S δ := by
  rintro x ⟨hxC, hx⟩
  have hSC : S ⊆ C := hS ▸ fun _ h => h.1
  by_cases hxS : x ∈ S
  · exact ⟨hxS, fun y hy => hx y (hSC hy)⟩
  exfalso
  have hxa : m + a < f x := by
    by_contra hcon
    exact hxS (hS ▸ ⟨hxC, not_lt.mp hcon⟩)
  obtain ⟨z, hz⟩ := hne
  have hzC := hSC hz.1
  -- walk from `z` to `x` until `f` lies strictly between the two levels
  let γ : ℝ → E := fun s => (1 - s) • z + s • x
  have hγC : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ C := fun s hs =>
    hg.1 hzC hxC (by linarith [hs.2]) hs.1 (by ring)
  have hγ : ContinuousOn (fun s => f (γ s)) (Icc 0 1) :=
    hfc.comp (by fun_prop : Continuous γ).continuousOn hγC
  have hmem : m + (ε + a) / 2 ∈ Icc (f (γ 0)) (f (γ 1)) := by
    simp only [γ, sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add]
    exact ⟨by linarith [h z hz], by linarith⟩
  obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc zero_le_one hγ hmem
  have hsS : γ s ∈ S := hS ▸ ⟨hγC s hs, by simp only at hfs; linarith⟩
  have hsm : γ s ∈ approxMin g S δ := ⟨hsS, fun y hy => by
    have h1 := hg.2 hzC hxC (by linarith [hs.2] : 0 ≤ 1 - s) hs.1 (by ring)
    have h2 := mul_le_mul_of_nonneg_left (hz.2 y hy) (by linarith [hs.2] : 0 ≤ 1 - s)
    have h3 := mul_le_mul_of_nonneg_left (hx y (hSC hy)) hs.1
    simp only [smul_eq_mul] at h1
    change g ((1 - s) • z + s • x) ≤ _
    linarith⟩
  have := h _ hsm
  simp only at hfs
  linarith

end ExperimentLib.Optimization
