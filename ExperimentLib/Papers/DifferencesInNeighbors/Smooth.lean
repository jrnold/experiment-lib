module

public import ExperimentLib.Papers.DifferencesInNeighbors.DifferencesInNeighbors
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Bias bounds under the smoothness assumption

Peng, Ye & Zheng (arXiv:2503.02271): Assumption 2 (smooth interference) and what follows from it.
See `docs/notes/differences-in-neighbors-proof-check.md`.

* `MixedPartialLe g δ L j k`: the mixed second partial of `g` in coordinates `j, k` exists on the
  box `[0, δ]^V` (one-sided at the faces) and is at most `L` in absolute value.
* `SmoothInterference G y δ L`: Assumption 2 with the parameterization of §2.2,
  `fᵢᵇ(z) = gᵢᵇ(δ z)`.
* `SmoothInterference.sdiff_le`: the step of the paper's proof of Corollary 1,
  `|Δⱼₖ fᵢᵇ| ≤ L δ²`. The paper integrates the mixed partial twice; here the mean value inequality
  is applied twice, so the partials need not be integrable.
* Corollary 1 (`dn_bias_le_smooth`), Lemma 1 (`abs_blockDiff_condOut_le`) and Theorem 3
  (`dnCluster_bias_le_smooth`) under Assumption 2.
* `dn_bias_tight_smooth`: on every graph some outcome satisfying Assumptions 1 and 2 has bias
  exactly `((1 − p)² + p²) avg C(dᵢ, 2) L δ²`.
* The multiplicative model in the `g(x)` parameterization: `L ≤ |c₀| (c/d)² e^{δc}`
  (`multG_mixedPartialLe`), and no bound `L = O(δ²)` holds (`multG_counterexample`).
-/

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib
namespace DiffNbrs

section Mixed

variable {V : Type*} [DecidableEq V]

/-- [The mixed second partial of `g` in coordinates `j` and `k` is bounded](goal): on the box
`[0, δ]^V`, `g` has a partial `gk` in [coordinate `k`](hyp:k), `gk` has a partial `gjk` in
[coordinate `j`](hyp:j), and `|gjk| ≤ L`, for [a function](hyp:g), [a side length](hyp:δ) and [a
bound](hyp:L). The derivatives are taken within `[0, δ]`, so they are one-sided at the faces. -/
def MixedPartialLe (g : (V → ℝ) → ℝ) (δ L : ℝ) (j k : V) : Prop :=
  ∃ gk gjk : (V → ℝ) → ℝ, ∀ x : V → ℝ, (∀ u, x u ∈ Set.Icc 0 δ) →
    HasDerivWithinAt (fun t => g (Function.update x k t)) (gk x) (Set.Icc 0 δ) (x k) ∧
    HasDerivWithinAt (fun t => gk (Function.update x j t)) (gjk x) (Set.Icc 0 δ) (x j) ∧
    |gjk x| ≤ L

/-- **The step from Assumption 2 to `ε = L δ²`.** If the mixed partial of `g` in `j ≠ k` is at
most `L` on `[0, δ]^V`, then the second difference of `g` between the levels `0` and `δ` of
coordinates `j` and `k` is at most `L δ²`. -/
theorem abs_mixed_diff_le {g : (V → ℝ) → ℝ} {δ L : ℝ} {j k : V} (hδ : 0 ≤ δ) (hjk : j ≠ k)
    (h : MixedPartialLe g δ L j k) (x : V → ℝ) (hx : ∀ u, x u ∈ Set.Icc 0 δ) :
    |g (Function.update (Function.update x k δ) j δ)
        - g (Function.update (Function.update x k δ) j 0)
        - g (Function.update (Function.update x k 0) j δ)
        + g (Function.update (Function.update x k 0) j 0)| ≤ L * δ ^ 2 := by
  obtain ⟨gk, gjk, hg⟩ := h
  have h0 : (0 : ℝ) ∈ Set.Icc 0 δ := ⟨le_rfl, hδ⟩
  have h1 : δ ∈ Set.Icc 0 δ := ⟨hδ, le_rfl⟩
  set X : ℝ → ℝ → V → ℝ := fun a s => Function.update (Function.update x k s) j a with hX
  have hbox : ∀ a ∈ Set.Icc 0 δ, ∀ s ∈ Set.Icc 0 δ, ∀ u, X a s u ∈ Set.Icc 0 δ := by
    intro a ha s hs u
    by_cases huj : u = j
    · subst huj; simpa [X] using ha
    · by_cases huk : u = k
      · subst huk; simpa [X, huj] using hs
      · simpa [X, huj, huk] using hx u
  have hXk : ∀ a s, X a s k = s := fun a s => by simp [X, hjk.symm]
  have hXj : ∀ a s, X a s j = a := fun a s => by simp [X]
  have hUk : ∀ a s t, Function.update (X a s) k t = X a t := by
    intro a s t
    simp only [X]
    rw [Function.update_comm hjk, Function.update_idem]
  have hUj : ∀ a s t, Function.update (X a s) j t = X t s := by
    intro a s t; simp only [X, Function.update_idem]
  -- the partial in `k` moves by at most `L δ` along coordinate `j`
  have hstep : ∀ s ∈ Set.Icc 0 δ, |gk (X δ s) - gk (X 0 s)| ≤ L * δ := by
    intro s hs
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
      (f := fun a => gk (X a s)) (f' := fun a => gjk (X a s)) (s := Set.Icc 0 δ) (C := L)
      (fun a ha => by
        have := (hg (X a s) (hbox a ha s hs)).2.1
        simpa only [hUj, hXj] using this)
      (fun a ha => (hg (X a s) (hbox a ha s hs)).2.2) (convex_Icc 0 δ) h0 h1
    simpa [Real.norm_eq_abs, abs_of_nonneg hδ] using this
  have hmain := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
    (f := fun s => g (X δ s) - g (X 0 s)) (f' := fun s => gk (X δ s) - gk (X 0 s))
    (s := Set.Icc 0 δ) (C := L * δ)
    (fun s hs => by
      have e1 := (hg (X δ s) (hbox δ h1 s hs)).1
      have e0 := (hg (X 0 s) (hbox 0 h0 s hs)).1
      simp only [hUk, hXk] at e1 e0
      exact e1.sub e0)
    (fun s hs => hstep s hs) (convex_Icc 0 δ) h0 h1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg hδ] at hmain
  calc _ = |g (X δ δ) - g (X 0 δ) - (g (X δ 0) - g (X 0 0))| := by
        congr 1; simp only [X]; ring
    _ ≤ L * δ * δ := hmain
    _ = L * δ ^ 2 := by ring

/-- A function that is affine in one variable has the slope as its derivative. -/
lemma hasDerivWithinAt_affine {f : ℝ → ℝ} {a b : ℝ} (h : ∀ t, f t = a + b * t) (s : Set ℝ)
    (t : ℝ) : HasDerivWithinAt f b s t := by
  have h1 : HasDerivAt (fun t : ℝ => a + b * t) b t := by
    simpa using ((hasDerivAt_id t).const_mul b).const_add a
  rw [show f = fun t => a + b * t from funext h]
  exact h1.hasDerivWithinAt

end Mixed

/-! ### Assumption 2 and Corollary 1 -/

section Smooth

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- [Smooth interference](goal) (Assumption 2 with the parameterization of §2.2) for [a
graph](hyp:G), [potential outcomes](hyp:y), [an interference strength](hyp:δ) and [a bound](hyp:L):
there are functions `gᵢᵇ` with `fᵢᵇ(z) = gᵢᵇ(δ z)` whose mixed second partials in distinct
neighbors `j, k` of `i` are at most `L` on `[0, δ]^N`. -/
def SmoothInterference (G : Graph U) (y : U → (U → Bool) → ℝ) (δ L : ℝ) : Prop :=
  ∃ g : U → Bool → (U → ℝ) → ℝ,
    (∀ i b z, condOut y i b z = g i b (fun u => if z u then δ else 0)) ∧
    ∀ i b, ∀ j ∈ G.N i, ∀ k ∈ G.N i, j ≠ k → MixedPartialLe (g i b) δ L j k

omit [Fintype U] in
/-- **Assumption 2 gives `ε = L δ²`** (the display in the proof of Corollary 1): second
differences of the conditional outcomes on distinct neighbor pairs are at most `L δ²`. -/
theorem SmoothInterference.sdiff_le {G : Graph U} {y : U → (U → Bool) → ℝ} {δ L : ℝ}
    (hδ : 0 ≤ δ) (h : SmoothInterference G y δ L) (i : U) (b : Bool) :
    ∀ j ∈ G.N i, ∀ k ∈ G.N i, j ≠ k → ∀ z, |sdiff (condOut y i b) j k z| ≤ L * δ ^ 2 := by
  obtain ⟨g, hrep, hmix⟩ := h
  intro j hj k hk hjk z
  have hup : ∀ s t : Bool,
      (fun u => if Function.update (Function.update z k s) j t u then δ else 0)
        = Function.update (Function.update (fun u => if z u then δ else 0) k
            (if s then δ else 0)) j (if t then δ else 0) := by
    intro s t; funext u
    by_cases huj : u = j
    · subst huj; simp
    · by_cases huk : u = k
      · subst huk; simp [huj]
      · simp [huj, huk]
  rw [sdiff_eq]
  simp only [hrep, hup]
  exact abs_mixed_diff_le hδ hjk (hmix i b j hj k hk hjk) _ fun u => by
    split_ifs <;> simp [hδ]

variable {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp0' : 0 < p) (hp1' : p < 1)
include hp0' hp1'

/-- **Corollary 1** (`dn-bias`). Under neighborhood interference and Assumption 2, with degrees
at most `d`, `|ATE − E[DN]| ≤ d² δ² L`. -/
theorem dn_bias_le_smooth (G : Graph U) (y : U → (U → Bool) → ℝ) (hy : NbrInterference G y)
    (d : ℕ) (hd : ∀ i, (G.N i).card ≤ d) (δ L : ℝ) (hδ : 0 ≤ δ) (hL : 0 ≤ L)
    (h : SmoothInterference G y δ L) :
    |gate y - (bern U p hp0 hp1).E (dn G p y)| ≤ (d : ℝ) ^ 2 * δ ^ 2 * L := by
  have := dn_bias_le_d_sq hp0 hp1 hp0' hp1' G y hy d hd (L * δ ^ 2) (by positivity)
    (fun i b => h.sdiff_le hδ i b)
  linarith

/-- **Theorem 3** (`thm:dn-cluster-bias`) under Assumption 2, with the appendix's cluster
neighbors: `|ATE − E[DN-Cluster]| ≤ (1/N) ∑ᵢ (dᵢ − dᵢᶜ)² · L δ²`. -/
theorem dnCluster_bias_le_smooth {C : Type*} [Fintype C] [DecidableEq C] (G : Graph U)
    (clus : U → C) (y : U → (U → Bool) → ℝ) (hy : NbrInterference G y) (δ L : ℝ) (hδ : 0 ≤ δ)
    (hL : 0 ≤ L) (h : SmoothInterference G y δ L) :
    |gate y - (bern C p hp0 hp1).E (dnCluster clus p y (nbrClusters G clus))|
      ≤ (∑ i, (G.cut clus i : ℝ) ^ 2) / (Fintype.card U : ℝ) * (L * δ ^ 2) := by
  refine (dnCluster_bias_le_cut_sq hp0 hp1 hp0' hp1' G clus y hy (fun _ => L * δ ^ 2)
    (fun _ => by positivity) (fun i b => h.sdiff_le hδ i b)).trans (le_of_eq ?_)
  rw [← Finset.sum_mul]; ring

/-- **The appendix's `N_i^C` repairs the estimator.** With the own cluster excluded, on every
graph and clustering, DN-Cluster is unbiased for the ATE whenever the conditional outcomes have no
second differences on neighbor pairs: outcomes without interference, and linear outcomes. -/
theorem dnCluster_unbiased_of_sdiff_eq_zero {C : Type*} [Fintype C] [DecidableEq C] (G : Graph U)
    (clus : U → C) (y : U → (U → Bool) → ℝ) (hy : NbrInterference G y)
    (h : ∀ i b, ∀ j ∈ G.N i, ∀ k ∈ G.N i, j ≠ k → ∀ z, sdiff (condOut y i b) j k z = 0) :
    (bern C p hp0 hp1).E (dnCluster clus p y (nbrClusters G clus)) = gate y := by
  have := dnCluster_bias_le_cut_sq hp0 hp1 hp0' hp1' G clus y hy (fun _ => 0) (fun _ => le_rfl)
    (fun i b j hj k hk hjk z => by rw [h i b j hj k hk hjk z, abs_zero])
  simp only [mul_zero, Finset.sum_const_zero] at this
  linarith [abs_nonpos_iff.mp this]

/-- **A unit with one neighboring cluster has no bias.** If every unit has at most one cluster
neighbor, DN-Cluster is unbiased for every outcome with neighborhood interference, however large
the cut degrees `dᵢ − dᵢᶜ`. So the bias is not `Θ((1/N) ∑ᵢ (dᵢ − dᵢᶜ)² δ²)` on every clustered
graph, even for the worst outcome. -/
theorem dnCluster_unbiased_of_card_le_one {C : Type*} [Fintype C] [DecidableEq C] (G : Graph U)
    (clus : U → C) (y : U → (U → Bool) → ℝ) (hy : NbrInterference G y)
    (h : ∀ i, (nbrClusters G clus i).card ≤ 1) :
    (bern C p hp0 hp1).E (dnCluster clus p y (nbrClusters G clus)) = gate y := by
  have hb := dnCluster_bias_eq hp0 hp1 hp0' hp1' G clus y hy
  have hz : ∀ i b, taylorRem p hp0 hp1 b (nbrClusters G clus i) (clusOut clus y i b) = 0 := by
    intro i b
    have := abs_taylorRem_le hp0 hp1 b (fun _ _ => 0) (fun _ _ => rfl) (nbrClusters G clus i)
      (clusOut clus y i b) fun c hc e he hce =>
        absurd (Finset.card_le_one.mp (h i) c hc e he) hce
    simpa [pairBound] using this
  simp only [hz, sub_self, Finset.sum_const_zero, mul_zero] at hb
  linarith

omit [Fintype U] hp0' hp1' in
/-- **Lemma 1** under Assumption 2, in absolute value. For distinct clusters `c, d` holding
`m = |C_c ∩ Nᵢ|` and `n = |C_d ∩ Nᵢ|` neighbors of `i`, the second difference of `fᵢᵇ` between
the two blocks of neighbors is at most `mn · L δ²` at every assignment. -/
theorem abs_blockDiff_condOut_le {C : Type*} [DecidableEq C] (G : Graph U) (clus : U → C)
    (y : U → (U → Bool) → ℝ) (δ L : ℝ) (hδ : 0 ≤ δ) (h : SmoothInterference G y δ L) (i : U)
    (b : Bool) {c d : C} (hcd : c ≠ d) (z : U → Bool) :
    |blockDiff (condOut y i b) ((G.N i).filter fun j => clus j = c)
        ((G.N i).filter fun j => clus j = d) z|
      ≤ nbrMass G clus i c * nbrMass G clus i d * (L * δ ^ 2) := by
  have hne : ∀ j ∈ (G.N i).filter (fun j => clus j = c),
      ∀ k ∈ (G.N i).filter (fun j => clus j = d), j ≠ k := by
    intro j hj k hk e
    exact hcd ((Finset.mem_filter.mp hj).2.symm.trans (e ▸ (Finset.mem_filter.mp hk).2))
  refine abs_blockDiff_le_const _ _ _ ?_ _ (fun j hj k hk z => ?_) z
  · exact Finset.disjoint_left.mpr fun u hu hu' => hne u hu u hu' rfl
  · exact h.sdiff_le hδ i b j (Finset.mem_filter.mp hj).1 k (Finset.mem_filter.mp hk).1
      (hne j hj k hk) z

/-! ### The bias bound is attained under Assumption 2 -/

omit [Fintype U] hp0' hp1' in
lemma sum_update_eq (S : Finset U) {k : U} (hk : k ∈ S) (x : U → ℝ) (t : ℝ) (f : ℝ → ℝ) :
    ∑ l ∈ S, f (Function.update x k t l) = f t + ∑ l ∈ S.erase k, f (x l) := by
  rw [← Finset.add_sum_erase S _ hk, Function.update_self]
  congr 1
  exact Finset.sum_congr rfl fun l hl => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]

omit [Fintype U] hp0' hp1' in
/-- The extremal outcome at level `ε = L δ²` satisfies Assumption 2 with the bound `L`, on every
graph: `gᵢᵇ(x) = ±L ∑_{j < k ∈ Nᵢ} xⱼ xₖ`. -/
theorem tightOutcome_smooth (G : Graph U) (δ L : ℝ) (hL : 0 ≤ L) :
    SmoothInterference G (tightOutcome G (L * δ ^ 2)) δ L := by
  refine ⟨fun i b x => (if b then L else -L)
    * ((∑ l ∈ G.N i, x l) ^ 2 - ∑ l ∈ G.N i, x l ^ 2) / 2, fun i b z => ?_, ?_⟩
  · have hc : cnt (G.N i) (Function.update z i b) = cnt (G.N i) z :=
      Finset.sum_congr rfl fun l hl => by
        rw [Function.update_of_ne (show l ≠ i from fun e => G.irrefl i (e ▸ hl))]
    have h1 : ∑ l ∈ G.N i, (if z l then δ else 0) = δ * cnt (G.N i) z := by
      rw [cnt, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by split_ifs <;> simp
    have h2 : ∑ l ∈ G.N i, (if z l then δ else 0) ^ 2 = δ ^ 2 * cnt (G.N i) z := by
      rw [cnt, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by split_ifs <;> simp
    simp only [condOut, tightOutcome, pairCount, Function.update_self, hc, h1, h2]
    cases b <;> simp <;> ring
  · intro i b j hj k hk hjk
    set s : ℝ := if b then L else -L with hs
    have hjk' : j ∈ (G.N i).erase k := Finset.mem_erase.mpr ⟨hjk, hj⟩
    refine ⟨fun x => s * ∑ l ∈ (G.N i).erase k, x l, fun _ => s, fun x _ => ⟨?_, ?_, ?_⟩⟩
    · refine hasDerivWithinAt_affine (a := s * ((∑ l ∈ (G.N i).erase k, x l) ^ 2
        - ∑ l ∈ (G.N i).erase k, x l ^ 2) / 2) (fun t => ?_) _ _
      have e1 := sum_update_eq (G.N i) hk x t (fun r => r)
      have e2 := sum_update_eq (G.N i) hk x t (fun r => r ^ 2)
      show s * ((∑ l ∈ G.N i, Function.update x k t l) ^ 2
        - ∑ l ∈ G.N i, Function.update x k t l ^ 2) / 2 = _
      rw [e1, e2]; ring
    · refine hasDerivWithinAt_affine (a := s * ∑ l ∈ ((G.N i).erase k).erase j, x l)
        (fun t => ?_) _ _
      have e1 := sum_update_eq ((G.N i).erase k) hjk' x t (fun r => r)
      show s * ∑ l ∈ (G.N i).erase k, Function.update x j t l = _
      rw [e1]; ring
    · rw [hs]; split_ifs <;> simp [abs_of_nonneg hL]

/-- **The bias bound is attained under Assumption 2.** On every graph, for every `δ` and every
`L ≥ 0`, some outcome satisfies neighborhood interference and Assumption 2 with bound `L`, and has
`ATE − E[DN] = (1/N) ∑ᵢ ((1 − p)² + p²) C(dᵢ, 2) · L δ²`. For a `d`-regular graph with `d ≥ 2`
this is of order `d² δ² L`. -/
theorem dn_bias_tight_smooth (G : Graph U) (δ L : ℝ) (hL : 0 ≤ L) :
    ∃ y : U → (U → Bool) → ℝ, NbrInterference G y ∧ SmoothInterference G y δ L ∧
      gate y - (bern U p hp0 hp1).E (dn G p y)
        = (1 / (Fintype.card U : ℝ)) * ∑ i, ((1 - p) ^ 2 + p ^ 2)
            * (((G.N i).card : ℝ) * (((G.N i).card : ℝ) - 1) / 2 * (L * δ ^ 2)) :=
  ⟨tightOutcome G (L * δ ^ 2), tightOutcome_nbr G _, tightOutcome_smooth G δ L hL,
    dn_bias_tight hp0 hp1 hp0' hp1' G _⟩

end Smooth

/-! ### The multiplicative model in the `g(x)` parameterization -/

section Mult

variable {V : Type*} [DecidableEq V]

/-- [The multiplicative model as a function of `x = δ z`](goal): `g(x) = c₀ ∏_{l ∈ S} (1 + bₗ xₗ)`
with [a base level](hyp:c0), [coefficients](hyp:b) and [a neighbor set](hyp:S). The paper's model
is `bₗ = cₗ/|Nᵢ|`. -/
noncomputable def multG (c0 : ℝ) (b : V → ℝ) (S : Finset V) (x : V → ℝ) : ℝ :=
  c0 * ∏ l ∈ S, (1 + b l * x l)

/-- `multModel` with `aₗ = δ bₗ` is `multG` at `x = δ z`. -/
lemma multModel_eq_multG (c0 δ : ℝ) (b : V → ℝ) (S : Finset V) (z : V → Bool) :
    multModel c0 (fun l => δ * b l) S z = multG c0 b S (fun u => if z u then δ else 0) := by
  unfold multModel multG
  congr 1
  refine Finset.prod_congr rfl fun l _ => ?_
  by_cases h : z l = true
  · simp only [if_pos h]; ring
  · simp only [if_neg h]; ring

lemma prod_update_eq (b : V → ℝ) (S : Finset V) {k : V} (hk : k ∈ S) (x : V → ℝ) (t : ℝ) :
    ∏ l ∈ S, (1 + b l * Function.update x k t l)
      = (1 + b k * t) * ∏ l ∈ S.erase k, (1 + b l * x l) := by
  rw [← Finset.mul_prod_erase S _ hk, Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun l hl => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]

/-- **The smoothness bound of the multiplicative model.** With `|S| ≤ d`, `d ≥ 1` and
`|bₗ| ≤ c/d`, the mixed partials of `g` on `[0, δ]^V` are at most `|c₀| (c/d)² e^{δc}`: `L` is of
order `1/d²` and does not shrink with `δ`. -/
theorem multG_mixedPartialLe (c0 : ℝ) (b : V → ℝ) (S : Finset V) (d : ℕ) (hd : 1 ≤ d)
    (hS : S.card ≤ d) (δ c : ℝ) (hδ : 0 ≤ δ) (hc : 0 ≤ c) (hb : ∀ l ∈ S, |b l| ≤ c / d)
    {j k : V} (hj : j ∈ S) (hk : k ∈ S) (hjk : j ≠ k) :
    MixedPartialLe (multG c0 b S) δ (|c0| * (c / d) ^ 2 * Real.exp (δ * c)) j k := by
  have hjk' : j ∈ S.erase k := Finset.mem_erase.mpr ⟨hjk, hj⟩
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  set A := c / d with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨fun x => c0 * b k * ∏ l ∈ S.erase k, (1 + b l * x l),
    fun x => c0 * b k * b j * ∏ l ∈ (S.erase k).erase j, (1 + b l * x l), fun x hx => ⟨?_, ?_, ?_⟩⟩
  · refine hasDerivWithinAt_affine (a := c0 * ∏ l ∈ S.erase k, (1 + b l * x l)) (fun t => ?_) _ _
    rw [multG, prod_update_eq b S hk]; ring
  · refine hasDerivWithinAt_affine
      (a := c0 * b k * ∏ l ∈ (S.erase k).erase j, (1 + b l * x l)) (fun t => ?_) _ _
    show c0 * b k * ∏ l ∈ S.erase k, (1 + b l * Function.update x j t l) = _
    rw [prod_update_eq b _ hjk']; ring
  · have hrest : |∏ l ∈ (S.erase k).erase j, (1 + b l * x l)| ≤ Real.exp (δ * c) := by
      rw [Finset.abs_prod]
      have hle : ∏ l ∈ (S.erase k).erase j, |1 + b l * x l|
          ≤ ∏ _l ∈ (S.erase k).erase j, (1 + A * δ) := by
        refine Finset.prod_le_prod₀ (fun l _ => abs_nonneg _) fun l hl => ?_
        have hlS : l ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hl)
        refine (abs_add_le _ _).trans ?_
        rw [abs_one, abs_mul, abs_of_nonneg (hx l).1]
        have := mul_le_mul (hb l hlS) (hx l).2 (hx l).1 hA0
        linarith
      have hcard : ((S.erase k).erase j).card ≤ d :=
        (Finset.card_le_card ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))).trans hS
      have hAδ : 0 ≤ A * δ := by positivity
      calc _ ≤ _ := hle
        _ = (1 + A * δ) ^ ((S.erase k).erase j).card := Finset.prod_const _
        _ ≤ (1 + A * δ) ^ d := pow_le_pow_right₀ (by linarith) hcard
        _ ≤ Real.exp (A * δ) ^ d :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (A * δ)]) d
        _ = Real.exp (d * (A * δ)) := (Real.exp_natCast_mul d _).symm
        _ = Real.exp (δ * c) := by rw [hA]; field_simp
    rw [abs_mul, abs_mul, abs_mul]
    have hj' := hb j hj
    have hk' := hb k hk
    calc |c0| * |b k| * |b j| * |∏ l ∈ (S.erase k).erase j, (1 + b l * x l)|
        ≤ |c0| * A * A * Real.exp (δ * c) := by gcongr
      _ = |c0| * A ^ 2 * Real.exp (δ * c) := by ring

/-- **`L = O(δ²)` fails for the multiplicative model.** Take two neighbors, `c₀ = 1` and
`cᵢⱼ = 1`, so `g(x) = (1 + x₀/2)(1 + x₁/2)`. Every `L` that satisfies Assumption 2 is at least
`1/4`, for every `δ > 0`, so no constant `K` makes `L = K δ²` valid for all `δ ∈ (0, 1]`. -/
theorem multG_counterexample :
    (∀ δ L : ℝ, 0 < δ →
      MixedPartialLe (multG 1 (fun _ : Fin 2 => 1 / 2) univ) δ L 0 1 → 1 / 4 ≤ L) ∧
    ¬ ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      MixedPartialLe (multG 1 (fun _ : Fin 2 => 1 / 2) univ) δ (K * δ ^ 2) 0 1 := by
  have h1 : ∀ δ L : ℝ, 0 < δ →
      MixedPartialLe (multG 1 (fun _ : Fin 2 => 1 / 2) univ) δ L 0 1 → 1 / 4 ≤ L := by
    intro δ L hδ h
    have := abs_mixed_diff_le hδ.le (by decide : (0 : Fin 2) ≠ 1) h (fun _ => 0)
      (fun _ => ⟨le_rfl, hδ.le⟩)
    have h01 : (1 : Fin 2) ≠ 0 := by decide
    simp only [multG, Fin.prod_univ_two, Function.update_self, Function.update_of_ne h01,
      one_mul] at this
    have h2 := (le_abs_self _).trans this
    have hsq : 0 < δ ^ 2 := by positivity
    have h3 : 1 / 4 * δ ^ 2 ≤ L * δ ^ 2 := by nlinarith
    exact le_of_mul_le_mul_right h3 hsq
  refine ⟨h1, ?_⟩
  rintro ⟨K, hK⟩
  set M := |K| + 1 with hM
  have hM1 : 1 ≤ M := by have := abs_nonneg K; linarith
  have hδ : 0 < 1 / (2 * M) := by positivity
  have hδ1 : 1 / (2 * M) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have h := h1 _ _ hδ (hK _ hδ hδ1)
  have hKM : K < M := by have := le_abs_self K; linarith
  have hlt : K * (1 / (2 * M)) ^ 2 < 1 / 4 := by
    have e : K * (1 / (2 * M)) ^ 2 = K / M ^ 2 * (1 / 4) := by field_simp; ring
    have : K / M ^ 2 < 1 := by rw [div_lt_one (by positivity)]; nlinarith
    rw [e]; linarith
  linarith

end Mult

end DiffNbrs
end ExperimentLib
