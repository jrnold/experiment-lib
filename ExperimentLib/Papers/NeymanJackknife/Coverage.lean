/-
Park & Wager (arXiv:2604.24017v2), Proposition 14 (coverage): in the setting of Corollary 13 with
`Var τ̂ ≥ c/n` and `K → ∞`, the interval `τ̂ ± z_{1−α/2} √V̂` has asymptotic coverage at least
`1 − α`. `W` has independent entries in arbitrary measurable spaces, and every experiment in the
sequence has its own index sets and spaces.

The proof is the paper's. `V̂/Var τ̂ → 1` is neither used nor true in general (`H_P` can be of
larger order than `Var τ̂`); what is used is `V̂/E V̂ → 1` in probability and `E V̂ ≥ Var τ̂`.

* `liminf_coverage`: `(τ̂ − τ)/√Var τ̂ → N(0, 1)`, `E V̂ ≥ Var τ̂` and
  `Pr(V̂ < (1 − δ) E V̂) → 0` for every `δ` give coverage (the paper's Slutsky step).
* `isDependencyGraph_shareGraph`: units with disjoint exposure sets have independent `ψᵢ`.
* `w1_tauHat_le`: the dependency-graph normal approximation of `τ̂`, at rate `n^{−1/2}`.
* `measureReal_vHat_lt_le`: `Pr(V̂ < (1 − δ) E V̂) ≤ c'/(δ² K)`.
* `wald_coverage` (Proposition 14) and `IPWM.wald_coverage` (for the IPW estimator, `τ` the GATE).
-/
module

public import ExperimentLib.Papers.NeymanJackknife.IPWGeneral
public import ExperimentLib.Probability.CentralLimitTheorem.DependencyGraph
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Quantile
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Probability.Independence.Basic

@[expose] public section

open scoped BigOperators ENNReal Topology
open Finset MeasureTheory ProbabilityTheory Filter
open ExperimentLib.Probability

namespace ExperimentLib
namespace NeymanJackknife

/-! ### Coverage from a normal limit and a conservative, concentrated variance estimator -/

lemma continuous_cdf_stdNormal : Continuous (cdf (gaussianReal 0 1)) :=
  Differentiable.continuous fun x =>
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).differentiableAt

/-- [`Φ(y) − Φ(−y) = 2Φ(y) − 1` is the mass of `(−y, y)`](goal) for [`y > 0`](hyp:hy). -/
lemma stdNormal_real_Ioo {y : ℝ} (hy : 0 < y) :
    (gaussianReal 0 1).real (Set.Ioo (-y) y) = 2 * cdf (gaussianReal 0 1) y - 1 := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have h1 : (gaussianReal 0 1).real (Set.Ioo (-y) y) = (gaussianReal 0 1).real (Set.Ioc (-y) y) :=
    measureReal_congr Ioo_ae_eq_Ioc
  have h2 : Set.Ioc (-y) y = Set.Iic y \ Set.Iic (-y) := by ext x; simp [and_comm]
  rw [h1, h2, measureReal_sdiff (Set.Iic_subset_Iic.mpr (by linarith)) measurableSet_Iic,
    ← cdf_eq_real, ← cdf_eq_real, TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
  ring

/-- [The normal quantile `z_{1−α/2}`](goal) for [a level `α`](hyp:α). -/
noncomputable def zCrit (α : ℝ) : ℝ := (gaussianReal 0 1).quantile (1 - α / 2)

lemma cdf_zCrit {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    cdf (gaussianReal 0 1) (zCrit α) = 1 - α / 2 :=
  Measure.cdf_quantile (gaussianReal 0 1) continuous_cdf_stdNormal (by linarith) (by linarith)

lemma zCrit_pos {α : ℝ} (h0 : 0 < α) (h1 : α < 1) : 0 < zCrit α := by
  by_contra h
  have h2 := monotone_cdf (gaussianReal 0 1) (not_lt.mp h)
  have h3 := TauCeti.Probability.cdf_gaussianReal_zero_one_neg 0
  rw [cdf_zCrit h0 h1] at h2
  rw [neg_zero] at h3
  linarith

/-- **Coverage of a conservative Wald interval.** Take a sequence of probability spaces with
[measurable estimators `T`](hyp:hT) of [targets `τ`](hyp:τ) and [variance estimators
`Vh`](hyp:Vh). If [`Vr > 0`](hyp:hV), [`(T − τ)/√Vr` has the limit law `N(0, 1)`](hyp:hclt),
[`Vr ≤ E`](hyp:hE) and [`Pr(Vh < (1 − δ) E) → 0` for every `δ ∈ (0, 1)`](hyp:hconc), then [`lim
inf Pr(|T − τ| ≤ z_{1−α/2} √Vh) ≥ 1 − α`](goal). -/
theorem liminf_coverage {Ω : ℕ → Type*} [∀ r, MeasurableSpace (Ω r)] (P : ∀ r, Measure (Ω r))
    [∀ r, IsProbabilityMeasure (P r)] {T Vh : ∀ r, Ω r → ℝ} (hT : ∀ r, Measurable (T r))
    {τ Vr E : ℕ → ℝ} (hV : ∀ r, 0 < Vr r)
    (hclt : Tendsto (β := ProbabilityMeasure ℝ) (fun r =>
      (⟨(P r).map fun w => (T r w - τ r) / √(Vr r), inferInstance⟩ : ProbabilityMeasure ℝ)) atTop
      (𝓝 (⟨gaussianReal 0 1, inferInstance⟩ : ProbabilityMeasure ℝ)))
    (hE : ∀ r, Vr r ≤ E r)
    (hconc : ∀ δ, 0 < δ → δ < 1 →
      Tendsto (fun r => (P r).real {w | Vh r w < (1 - δ) * E r}) atTop (𝓝 0))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    1 - α ≤ liminf (fun r => (P r).real {w | |T r w - τ r| ≤ zCrit α * √(Vh r w)}) atTop := by
  set z := zCrit α
  have hz : 0 < z := zCrit_pos hα0 hα1
  refine le_of_forall_sub_le fun ε hε => ?_
  refine le_liminf_of_le
    (isCoboundedUnder_ge_of_le atTop (x := 1) fun r => measureReal_le_one) ?_
  -- choose `δ` with `Pr(|Z| < √(1 − δ) z) > 1 − α − ε/2`
  have hcont : Tendsto (fun δ : ℝ => 2 * cdf (gaussianReal 0 1) (√(1 - δ) * z) - 1) (𝓝[>] 0)
      (𝓝 (1 - α)) := by
    have hc : Continuous fun δ : ℝ => 2 * cdf (gaussianReal 0 1) (√(1 - δ) * z) - 1 := by
      have := continuous_cdf_stdNormal
      fun_prop
    have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have e : 2 * cdf (gaussianReal 0 1) (√(1 - 0) * z) - 1 = 1 - α := by
      rw [sub_zero, Real.sqrt_one, one_mul, cdf_zCrit hα0 hα1]; ring
    rwa [e] at h
  obtain ⟨δ, hδ, hδ0, hδ1⟩ : ∃ δ : ℝ,
      1 - α - ε / 2 < 2 * cdf (gaussianReal 0 1) (√(1 - δ) * z) - 1 ∧ 0 < δ ∧ δ < 1 := by
    have h1 := hcont.eventually (lt_mem_nhds (show 1 - α - ε / 2 < 1 - α by linarith))
    have h2 : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
    obtain ⟨δ, h, h'⟩ := (h1.and h2).exists
    exact ⟨δ, h, h'.1, h'.2⟩
  set y := √(1 - δ) * z
  have hy : 0 < y := mul_pos (Real.sqrt_pos.mpr (by linarith)) hz
  -- the portmanteau theorem on the open interval `(−y, y)`
  have hport : ∀ᶠ r in atTop, 1 - α - ε / 2
      < (P r).real {w | |(T r w - τ r) / √(Vr r)| < y} := by
    have h1 := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hclt
      (isOpen_Ioo (a := -y) (b := y))
    have h2 : ENNReal.ofReal (1 - α - ε / 2) < (gaussianReal 0 1) (Set.Ioo (-y) y) := by
      rw [← ofReal_measureReal, stdNormal_real_Ioo hy]
      refine (ENNReal.ofReal_lt_ofReal_iff ?_).mpr hδ
      have h3 := TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero hy
      have h4 := TauCeti.Probability.cdf_gaussianReal_zero_one_neg 0
      rw [neg_zero] at h4
      linarith
    filter_upwards [eventually_lt_of_lt_liminf (h2.trans_le h1)] with r hr
    have hm : Measurable fun w => (T r w - τ r) / √(Vr r) := ((hT r).sub_const _).div_const _
    change ENNReal.ofReal (1 - α - ε / 2) < ((P r).map _) (Set.Ioo (-y) y) at hr
    rw [Measure.map_apply hm measurableSet_Ioo] at hr
    have h3 := ENNReal.toReal_strict_mono (measure_ne_top _ _) hr
    rw [ENNReal.toReal_ofReal'] at h3
    have h4 : {w | |(T r w - τ r) / √(Vr r)| < y}
        = (fun w => (T r w - τ r) / √(Vr r)) ⁻¹' Set.Ioo (-y) y := by
      ext w; simp [abs_lt]
    rw [h4, measureReal_def]
    exact (le_max_left _ _).trans_lt h3
  filter_upwards [hport, (hconc δ hδ0 hδ1).eventually (gt_mem_nhds (show 0 < ε / 2 by linarith))]
    with r h1 h2
  have hsub : {w | |(T r w - τ r) / √(Vr r)| < y}
      ⊆ {w | |T r w - τ r| ≤ z * √(Vh r w)} ∪ {w | Vh r w < (1 - δ) * E r} := by
    intro w hw
    by_cases hb : Vh r w < (1 - δ) * E r
    · exact Or.inr hb
    · left
      have hs : 0 < √(Vr r) := Real.sqrt_pos.mpr (hV r)
      simp only [Set.mem_ofPred_eq, abs_div, abs_of_pos hs] at hw ⊢
      rw [div_lt_iff₀ hs] at hw
      calc |T r w - τ r| ≤ y * √(Vr r) := hw.le
        _ = z * √((1 - δ) * Vr r) := by
            rw [Real.sqrt_mul (by linarith)]; ring
        _ ≤ z * √(Vh r w) := by
            refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hz.le
            exact (mul_le_mul_of_nonneg_left (hE r) (by linarith)).trans (not_lt.mp hb)
  have h3 : (P r).real {w | |(T r w - τ r) / √(Vr r)| < y}
      ≤ (P r).real {w | |T r w - τ r| ≤ z * √(Vh r w)}
        + (P r).real {w | Vh r w < (1 - δ) * E r} :=
    (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  linarith

/-! ### The dependency graph of the unit statistics -/

section OneExperiment

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
  (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
  {U : Type*} [Fintype U] [DecidableEq U] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- [The graph joining units whose exposure sets meet](goal). -/
def shareGraph (N : U → Finset ι) : SimpleGraph U where
  Adj i j := i ≠ j ∧ ¬ Disjoint (N i) (N j)
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun hd => h.2 hd.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

noncomputable instance (N : U → Finset ι) : DecidableRel (shareGraph N).Adj :=
  Classical.decRel _

omit [Fintype U] [DecidableEq U] in
/-- [Units with disjoint exposure sets have independent statistics](goal): `shareGraph N` is a
dependency graph for the [measurable](hyp:hm) [local](hyp:hψ) `ψᵢ`, centered by [any
constants](hyp:c), under independent entries. PaperLib's block-factor lemma supplies the
independence of blocks. -/
theorem isDependencyGraph_shareGraph (N : U → Finset ι) (ψ : U → (∀ i, X i) → ℝ)
    (hm : ∀ i, Measurable (ψ i)) (hψ : ∀ i, DependsOn (N i) (ψ i)) (c : U → ℝ) :
    DependencyGraph.IsDependencyGraph (shareGraph N) (Measure.pi μ) fun i w => ψ i w - c i := by
  obtain ⟨w0⟩ : Nonempty (∀ i, X i) := (Measure.pi μ).nonempty_of_neZero
  -- `ψᵢ` factors through the coordinates in `Nᵢ`
  set ext : ∀ a : U, (∀ i : N a, X i) → ∀ i, X i :=
    fun a z i => if h : i ∈ N a then z ⟨i, h⟩ else w0 i with hext_def
  have hext : ∀ a, Measurable (ext a) := fun a => measurable_pi_iff.mpr fun i => by
    by_cases h : i ∈ N a
    · simpa [ext, h] using measurable_pi_apply (⟨i, h⟩ : N a)
    · simp [ext, h]
  refine isStrongDependencyGraph_blockFactor (Y := fun i (w : ∀ i, X i) => w i)
    (fun i => measurable_pi_apply i)
    (iIndepFun_pi (μ := μ) (X := fun i (x : X i) => x) fun i => aemeasurable_id) N
    (fun a z => ψ a (ext a z) - c a) (fun a => ((hm a).comp (hext a)).sub_const _)
    (fun a w => ?_) (shareGraph N) fun u v huv hnd => ⟨huv, hnd⟩
  rw [(dependsOn_iff _ _).mp (hψ a) w (ext a fun i => w i) fun i hi => by simp [ext, hi]]

/-- [Each unit shares coordinates with at most `N_⋆ h_⋆` units](goal). -/
lemma card_neighborhood_le (N : U → Finset ι) (i : U) :
    (DependencyGraph.dependencyNeighborhood (shareGraph N) i).card ≤ NStar N * hStar N + 1 := by
  have hsub : DependencyGraph.dependencyNeighborhood (shareGraph N) i
      ⊆ insert i ((N i).biUnion fun j => halo N {j}) := by
    intro l hl
    rw [DependencyGraph.dependencyNeighborhood_mem_iff] at hl
    rcases hl with rfl | ⟨_, h⟩
    · exact Finset.mem_insert_self _ _
    · obtain ⟨j, hj, hj'⟩ := Finset.not_disjoint_iff.mp h
      refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨j, hj, ?_⟩)
      rw [mem_halo_iff]
      exact Finset.not_disjoint_iff.mpr ⟨j, hj', Finset.mem_singleton_self j⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans ?_)
  refine Nat.add_le_add_right (Finset.card_biUnion_le.trans ?_) 1
  calc ∑ j ∈ N i, (halo N {j}).card ≤ ∑ _j ∈ N i, hStar N := Finset.sum_le_sum fun j _ =>
        Finset.le_sup (f := fun j : ι => (halo N {j}).card) (Finset.mem_univ j)
    _ = (N i).card * hStar N := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ NStar N * hStar N := Nat.mul_le_mul_right _
        (Finset.le_sup (f := fun i : U => (N i).card) (Finset.mem_univ i))

/-- The constant of `w1_tauHat_le`. -/
noncomputable def w1Const (C b c : ℝ) : ℝ :=
  2 * √(2 / Real.pi) * (b * b + 1) ^ ((3 : ℝ) / 2) * (2 * C) ^ 2 / c
    + (b * b + 1) ^ 2 * (2 * C) ^ 3 / (c * √c)

/-- **Normal approximation of `τ̂`.** Under [independent entries](hyp:μ), if [`ψᵢ` is
measurable](hyp:hm), [reads `W_{Nᵢ}`](hyp:hψ), [`|ψᵢ| ≤ C`](hyp:hC), [`N_⋆ ≤ b`](hyp:hN), [`h_⋆ ≤
b`](hyp:hh) and [`Var τ̂ ≥ c/n`](hyp:hV) with [`c > 0`](hyp:hc), then [the 1-Wasserstein distance
of `(τ̂ − E τ̂)/√Var τ̂` to `N(0, 1)` is at most a constant times `n^{−1/2}`](goal). -/
theorem w1_tauHat_le [Nonempty U] (N : U → Finset ι) (ψ : U → (∀ i, X i) → ℝ)
    (hm : ∀ i, Measurable (ψ i)) (hψ : ∀ i, DependsOn (N i) (ψ i)) (C : ℝ)
    (hC : ∀ i w, |ψ i w| ≤ C) {b c : ℝ} (hc : 0 < c) (hN : (NStar N : ℝ) ≤ b)
    (hh : (hStar N : ℝ) ≤ b) (hV : c / Fintype.card U ≤ Var[tauHat ψ; Measure.pi μ]) :
    TauCeti.wassersteinEDist 1 ((Measure.pi μ).map fun w =>
        (tauHat ψ w - ∫ w, tauHat ψ w ∂Measure.pi μ) / √(Var[tauHat ψ; Measure.pi μ]))
        (gaussianReal 0 1)
      ≤ ENNReal.ofReal (w1Const C b c * (1 / √(Fintype.card U : ℝ))) := by
  set P := Measure.pi μ
  set n : ℝ := (Fintype.card U : ℝ) with hn_def
  set V := Var[tauHat ψ; P]
  have hn : 0 < n := by simp only [n]; exact_mod_cast Fintype.card_pos
  have hVpos : 0 < V := (div_pos hc hn).trans_le hV
  have hC0 : 0 ≤ C := by
    obtain ⟨w0⟩ : Nonempty (∀ i, X i) := P.nonempty_of_neZero
    exact (abs_nonneg _).trans (hC (Classical.arbitrary U) w0)
  have hb0 : 0 ≤ b := (Nat.cast_nonneg _).trans hN
  have hb : ∀ i, Bd (ψ i) := fun i => ⟨hm i, C, hC i⟩
  set m : U → ℝ := fun i => ∫ w, ψ i w ∂P
  have hmC : ∀ i, |m i| ≤ C := fun i => by
    have := norm_integral_le_of_norm_le_const (μ := P) (f := ψ i) (C := C) (ae_of_all _ (hC i))
    simpa [m] using this
  set Y : U → (∀ i, X i) → ℝ := fun i w => ψ i w - m i
  have hYb : ∀ i, Bd (Y i) := fun i => (hb i).sub (Bd.const _)
  have hYC : ∀ i w, |Y i w| ≤ 2 * C := fun i w =>
    (abs_sub _ _).trans (by linarith [hC i w, hmC i])
  have hsum : ∀ w, ∑ i, Y i w = n * (tauHat ψ w - ∫ w, tauHat ψ w ∂P) := fun w => by
    have h1 : ∫ w, tauHat ψ w ∂P = (1 / n) * ∑ i, m i := by
      unfold tauHat
      rw [integral_const_mul, integral_finsetSum _ fun i _ => (hb i).integrable _]
    rw [h1]
    simp only [Y, Finset.sum_sub_distrib, tauHat]
    rw [← hn_def]
    field_simp
  have hs : 0 < n * √V := mul_pos hn (Real.sqrt_pos.mpr hVpos)
  have hvar : ∫ w, (∑ i, Y i w) ^ 2 ∂P = (n * √V) ^ 2 := by
    simp only [hsum, mul_pow]
    rw [integral_const_mul, Real.sq_sqrt hVpos.le,
      ← variance_eq_integral (bd_tauHat ψ hm C hC).1.aemeasurable]
  have hD : ∀ i, ((DependencyGraph.dependencyNeighborhood (shareGraph N) i).card : ℝ)
      ≤ b * b + 1 := fun i => by
    have h1 : ((DependencyGraph.dependencyNeighborhood (shareGraph N) i).card : ℝ)
        ≤ NStar N * hStar N + 1 := by exact_mod_cast card_neighborhood_le N i
    exact h1.trans (by gcongr)
  have hmain := wassersteinEDist_one_div_le (isDependencyGraph_shareGraph μ N ψ hm hψ m) hD
    (fun i => (hYb i).memLp P 4) (fun i => by
      rw [integral_sub ((hb i).integrable _) (integrable_const _)]; simp [m, P]) hs hvar
  have hfun : (fun w => (∑ i, (ψ i w - m i)) / (n * √V))
      = fun w => (tauHat ψ w - ∫ w, tauHat ψ w ∂P) / √V := by
    funext w
    have := hsum w
    simp only [Y] at this
    rw [this]
    field_simp
  rw [hfun] at hmain
  refine hmain.trans (ENNReal.ofReal_le_ofReal ?_)
  -- the moments
  have hS4 : ∑ i, ∫ w, Y i w ^ 4 ∂P ≤ n * (2 * C) ^ 4 := by
    calc _ ≤ ∑ _i : U, (2 * C) ^ 4 := Finset.sum_le_sum fun i _ => by
          have h : ∫ w, Y i w ^ 4 ∂P ≤ ∫ _w, (2 * C) ^ 4 ∂P := by
            refine integral_mono ?_ (integrable_const _) fun w => ?_
            · have : Bd fun w => Y i w ^ 4 := by
                have := (hYb i).sq.sq
                simpa only [← pow_mul] using this
              exact this.integrable _
            · have := pow_le_pow_left₀ (abs_nonneg _) (hYC i w) 4
              rwa [Even.pow_abs ⟨2, rfl⟩] at this
          simpa using h
      _ = n * (2 * C) ^ 4 := by simp [n]
  have hS3 : ∑ i, ∫ w, |Y i w| ^ 3 ∂P ≤ n * (2 * C) ^ 3 := by
    calc _ ≤ ∑ _i : U, (2 * C) ^ 3 := Finset.sum_le_sum fun i _ => by
          have h : ∫ w, |Y i w| ^ 3 ∂P ≤ ∫ _w, (2 * C) ^ 3 ∂P := by
            refine integral_mono ?_ (integrable_const _) fun w =>
              pow_le_pow_left₀ (abs_nonneg _) (hYC i w) 3
            have : Bd fun w => |Y i w| ^ 3 := ⟨(measurable_norm.comp (hYb i).1).pow_const 3,
              (2 * C) ^ 3, fun w => by
              rw [abs_of_nonneg (by positivity)]
              exact pow_le_pow_left₀ (abs_nonneg _) (hYC i w) 3⟩
            exact this.integrable _
          simpa using h
      _ = n * (2 * C) ^ 3 := by simp [n]
  -- the rate
  have hsn : 0 < √n := Real.sqrt_pos.mpr hn
  have hsc : 0 < √c := Real.sqrt_pos.mpr hc
  have hs2 : n * c ≤ (n * √V) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hVpos.le]
    rw [div_le_iff₀ hn] at hV
    nlinarith
  have hs1 : √n * √c ≤ n * √V := by
    rw [← Real.sqrt_mul hn.le]
    calc √(n * c) ≤ √((n * √V) ^ 2) := Real.sqrt_le_sqrt hs2
      _ = n * √V := Real.sqrt_sq hs.le
  have hs3 : n * c * (√n * √c) ≤ (n * √V) ^ 3 := by
    rw [pow_succ]
    exact mul_le_mul hs2 hs1 (by positivity) (by positivity)
  have hr4 : √(∑ i, ∫ w, Y i w ^ 4 ∂P) ≤ √n * (2 * C) ^ 2 := by
    calc _ ≤ √(n * (2 * C) ^ 4) := Real.sqrt_le_sqrt hS4
      _ = √n * (2 * C) ^ 2 := by
        rw [Real.sqrt_mul hn.le, show (2 * C) ^ 4 = ((2 * C) ^ 2) ^ 2 by ring,
          Real.sqrt_sq (sq_nonneg _)]
  have hD32 : (0 : ℝ) ≤ (b * b + 1) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
  have hT1 : 2 * √(2 / Real.pi) * (b * b + 1) ^ ((3 : ℝ) / 2) * √(∑ i, ∫ w, Y i w ^ 4 ∂P)
        / (n * √V) ^ 2
      ≤ 2 * √(2 / Real.pi) * (b * b + 1) ^ ((3 : ℝ) / 2) * (2 * C) ^ 2 / c * (1 / √n) := by
    calc _ ≤ 2 * √(2 / Real.pi) * (b * b + 1) ^ ((3 : ℝ) / 2) * (√n * (2 * C) ^ 2) / (n * c) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hr4 (by positivity))
            (by positivity) hs2
      _ = _ := by
          have : n = √n * √n := (Real.mul_self_sqrt hn.le).symm
          field_simp
          rw [Real.sq_sqrt hn.le]
          ring
  have hT2 : (b * b + 1) ^ 2 * (∑ i, ∫ w, |Y i w| ^ 3 ∂P) / (n * √V) ^ 3
      ≤ (b * b + 1) ^ 2 * (2 * C) ^ 3 / (c * √c) * (1 / √n) := by
    calc _ ≤ (b * b + 1) ^ 2 * (n * (2 * C) ^ 3) / (n * c * (√n * √c)) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hS3 (by positivity))
            (by positivity) hs3
      _ = _ := by field_simp
  rw [w1Const, add_mul]
  exact add_le_add hT1 hT2

/-- **`V̂` concentrates below at its mean.** In the setting of Corollary 13 with [`Var τ̂ ≥
c/n`](hyp:hV), [`c > 0`](hyp:hc), for [`δ > 0`](hyp:hδ): [`Pr(V̂ < (1 − δ) E V̂) ≤ (8 C² b³
c₁/c₂²)/(δ² c K)`](goal). -/
theorem measureReal_vHat_lt_le [Nonempty U] [Nonempty κ] (N : U → Finset ι) (pt : ι → κ)
    (ψ : U → (∀ i, X i) → ℝ)
    (hm : ∀ i, Measurable (ψ i)) (hψ : ∀ i, DependsOn (N i) (ψ i)) (C : ℝ)
    (hC : ∀ i w, |ψ i w| ≤ C) {b c₁ c₂ c : ℝ} (hc₂ : 0 < c₂) (hc : 0 < c)
    (hN : (NStar N : ℝ) ≤ b) (hh : (hStar N : ℝ) ≤ b)
    (hd : (dStar N pt : ℝ) ≤ c₁ * Fintype.card U / Fintype.card κ)
    (hnd : c₂ * Fintype.card U ≤ (Fintype.card U : ℝ) - dStar N pt)
    (hV : c / Fintype.card U ≤ Var[tauHat ψ; Measure.pi μ]) {δ : ℝ} (hδ : 0 < δ) :
    Var[tauHat ψ; Measure.pi μ] ≤ ∫ w, vHatParts N pt ψ w ∂Measure.pi μ
    ∧ (Measure.pi μ).real {w | vHatParts N pt ψ w
        < (1 - δ) * ∫ w, vHatParts N pt ψ w ∂Measure.pi μ}
      ≤ 8 * C ^ 2 * b ^ 3 * c₁ / c₂ ^ 2 / (δ ^ 2 * c) * (1 / Fintype.card κ) := by
  obtain ⟨h1, -, h3⟩ := bounded_deg_bv_meas μ N pt ψ hm hψ C hC b c₁ c₂ hc₂ hN hh hd hnd
  set P := Measure.pi μ
  set n : ℝ := (Fintype.card U : ℝ)
  set K : ℝ := (Fintype.card κ : ℝ)
  set EV := ∫ w, vHatParts N pt ψ w ∂P
  set A := 8 * C ^ 2 * b ^ 3 * c₁ / c₂ ^ 2
  have hn : 0 < n := by simp only [n]; exact_mod_cast Fintype.card_pos
  have hK : 0 < K := by simp only [K]; exact_mod_cast Fintype.card_pos
  have hH : 0 ≤ heteroM μ N pt ψ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hle : Var[tauHat ψ; P] ≤ EV := by linarith
  refine ⟨hle, ?_⟩
  have hcn : 0 < c / n := div_pos hc hn
  have hEV : c / n ≤ EV := hV.trans hle
  have hEV0 : 0 < EV := hcn.trans_le hEV
  have hbd := bd_vHatParts N pt ψ hm C hC
  have hch := meas_ge_le_variance_div_sq (hbd.memLp P 2) (mul_pos hδ hEV0)
  have hsub : {w | vHatParts N pt ψ w < (1 - δ) * EV}
      ⊆ {w | δ * EV ≤ |vHatParts N pt ψ w - EV|} := fun w hw => by
    simp only [Set.mem_ofPred_eq] at hw ⊢
    rw [abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self _)
  have hA : 0 ≤ A * EV / (n * K) := (variance_nonneg _ _).trans h3
  have hreal : P.real {w | vHatParts N pt ψ w < (1 - δ) * EV}
      ≤ Var[vHatParts N pt ψ; P] / (δ * EV) ^ 2 := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))
      ((measure_mono hsub).trans hch)
  refine hreal.trans ?_
  have hA0 : 0 ≤ A := by
    by_contra hneg
    have : A * EV / (n * K) < 0 := div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (not_le.mp hneg) hEV0) (mul_pos hn hK)
    linarith
  calc Var[vHatParts N pt ψ; P] / (δ * EV) ^ 2 ≤ A * EV / (n * K) / (δ * EV) ^ 2 :=
        div_le_div_of_nonneg_right h3 (sq_nonneg _)
    _ = A / (n * K * δ ^ 2) * (1 / EV) := by field_simp
    _ ≤ A / (n * K * δ ^ 2) * (1 / (c / n)) :=
        mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hcn hEV) (by positivity)
    _ = A / (δ ^ 2 * c) * (1 / K) := by field_simp

end OneExperiment

/-! ### Proposition 14 -/

section Sequence

variable {ι U κ : ℕ → Type*} [∀ r, Fintype (ι r)] [∀ r, DecidableEq (ι r)]
  [∀ r, Fintype (U r)] [∀ r, DecidableEq (U r)] [∀ r, Nonempty (U r)]
  [∀ r, Fintype (κ r)] [∀ r, DecidableEq (κ r)] [∀ r, Nonempty (κ r)]
  {X : ∀ r, ι r → Type*} [∀ r i, MeasurableSpace (X r i)]
  (μ : ∀ r i, Measure (X r i)) [∀ r i, IsProbabilityMeasure (μ r i)]

/-- **Proposition 14 (coverage).** Take a sequence of experiments, the `r`-th with [independent
entries in arbitrary measurable spaces](hyp:μ), `n_r` units with [exposure sets `N`](hyp:N) and [a
partition into `K_r` parts](hyp:pt), in the setting of Corollary 13 with constants free of `r`:
[`ψᵢ` is measurable](hyp:hm), [reads `W_{Nᵢ}`](hyp:hψ), [`|ψᵢ| ≤ C`](hyp:hC), [`N_⋆ ≤
b`](hyp:hN), [`h_⋆ ≤ b`](hyp:hh), [`d_⋆ ≤ c₁ n/K`](hyp:hd) and [`n − d_⋆ ≥ c₂ n`](hyp:hnd). If
[`Var τ̂ ≥ c/n`](hyp:hV) with [`c > 0`](hyp:hc), [`n → ∞`](hyp:hn) and [`K → ∞`](hyp:hK), then for
[`α ∈ (0, 1)`](hyp:hα0,hα1) [`lim inf Pr(|τ̂ − E τ̂| ≤ z_{1−α/2} √V̂) ≥ 1 − α`](goal). -/
theorem wald_coverage (N : ∀ r, U r → Finset (ι r)) (pt : ∀ r, ι r → κ r)
    (ψ : ∀ r, U r → (∀ i, X r i) → ℝ) (hm : ∀ r i, Measurable (ψ r i))
    (hψ : ∀ r i, DependsOn (N r i) (ψ r i)) {C b c₁ c₂ c : ℝ} (hC : ∀ r i w, |ψ r i w| ≤ C)
    (hc₂ : 0 < c₂) (hc : 0 < c) (hN : ∀ r, (NStar (N r) : ℝ) ≤ b)
    (hh : ∀ r, (hStar (N r) : ℝ) ≤ b)
    (hd : ∀ r, (dStar (N r) (pt r) : ℝ) ≤ c₁ * Fintype.card (U r) / Fintype.card (κ r))
    (hnd : ∀ r, c₂ * Fintype.card (U r) ≤ (Fintype.card (U r) : ℝ) - dStar (N r) (pt r))
    (hV : ∀ r, c / Fintype.card (U r) ≤ Var[tauHat (ψ r); Measure.pi (μ r)])
    (hn : Tendsto (fun r => (Fintype.card (U r) : ℝ)) atTop atTop)
    (hK : Tendsto (fun r => (Fintype.card (κ r) : ℝ)) atTop atTop)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    1 - α ≤ liminf (fun r => (Measure.pi (μ r)).real
      {w | |tauHat (ψ r) w - ∫ w, tauHat (ψ r) w ∂Measure.pi (μ r)|
        ≤ zCrit α * √(vHatParts (N r) (pt r) (ψ r) w)}) atTop := by
  have hUpos : ∀ r, (0 : ℝ) < Fintype.card (U r) := fun r => by exact_mod_cast Fintype.card_pos
  refine liminf_coverage (fun r => Measure.pi (μ r))
    (fun r => (bd_tauHat (ψ r) (hm r) C (hC r)).1)
    (Vr := fun r => Var[tauHat (ψ r); Measure.pi (μ r)])
    (E := fun r => ∫ w, vHatParts (N r) (pt r) (ψ r) w ∂Measure.pi (μ r))
    (fun r => (div_pos hc (hUpos r)).trans_le (hV r)) ?_
    (fun r => (measureReal_vHat_lt_le (μ r) (N r) (pt r) (ψ r) (hm r) (hψ r) C (hC r) hc₂ hc
      (hN r) (hh r) (hd r) (hnd r) (hV r) one_pos).1) ?_ hα0 hα1
  · -- the CLT
    refine tendsto_of_tendsto_wassersteinEDist_one ?_
    have hup : Tendsto (fun r => ENNReal.ofReal
        (w1Const C b c * (1 / √(Fintype.card (U r) : ℝ)))) atTop (𝓝 0) := by
      have h := ((tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hn)).const_mul
        (w1Const C b c))
      simpa [Function.comp_def, one_div] using ENNReal.tendsto_ofReal h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun _ => bot_le)
      fun r => w1_tauHat_le (μ r) (N r) (ψ r) (hm r) (hψ r) C (hC r) hc (hN r) (hh r) (hV r)
  · -- concentration of `V̂`
    intro δ hδ _
    refine squeeze_zero (fun _ => measureReal_nonneg)
      (fun r => (measureReal_vHat_lt_le (μ r) (N r) (pt r) (ψ r) (hm r) (hψ r) C (hC r) hc₂ hc
        (hN r) (hh r) (hd r) (hnd r) (hV r) hδ).2) ?_
    have h := (tendsto_inv_atTop_zero.comp hK).const_mul
      (8 * C ^ 2 * b ^ 3 * c₁ / c₂ ^ 2 / (δ ^ 2 * c))
    simpa [Function.comp_def, one_div] using h

/-- **Proposition 14 (coverage), IPW estimator.** For a sequence of [IPW estimators under
independent entries in arbitrary measurable spaces](hyp:M) in the setting of Corollary 13, with
constants free of `r` ([`|ψᵢ| ≤ C`](hyp:hC), [`N_⋆ ≤ b`](hyp:hN), [`h_⋆ ≤ b`](hyp:hh), [`d_⋆ ≤ c₁
n/K`](hyp:hd), [`n − d_⋆ ≥ c₂ n`](hyp:hnd)), [`Var τ̂ ≥ c/n`](hyp:hV), [`n → ∞`](hyp:hn) and [`K →
∞`](hyp:hK): [`lim inf Pr(τ ∈ [τ̂ ± z_{1−α/2} √V̂]) ≥ 1 − α`](goal) for the GATE `τ = n⁻¹ ∑ᵢ
(Yᵢ(1) − Yᵢ(0))` and [every `α ∈ (0, 1)`](hyp:hα0,hα1). -/
theorem IPWM.wald_coverage (M : ∀ r, IPWM (μ r) (U r)) (pt : ∀ r, ι r → κ r)
    {C b c₁ c₂ c : ℝ} (hC : ∀ r i w, |(M r).psi i w| ≤ C)
    (hc₂ : 0 < c₂) (hc : 0 < c) (hN : ∀ r, (NStar (M r).N : ℝ) ≤ b)
    (hh : ∀ r, (hStar (M r).N : ℝ) ≤ b)
    (hd : ∀ r, (dStar (M r).N (pt r) : ℝ) ≤ c₁ * Fintype.card (U r) / Fintype.card (κ r))
    (hnd : ∀ r, c₂ * Fintype.card (U r) ≤ (Fintype.card (U r) : ℝ) - dStar (M r).N (pt r))
    (hV : ∀ r, c / Fintype.card (U r) ≤ Var[tauHat (M r).psi; Measure.pi (μ r)])
    (hn : Tendsto (fun r => (Fintype.card (U r) : ℝ)) atTop atTop)
    (hK : Tendsto (fun r => (Fintype.card (κ r) : ℝ)) atTop atTop)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    1 - α ≤ liminf (fun r => (Measure.pi (μ r)).real
      {w | (1 / (Fintype.card (U r) : ℝ)) * ∑ i, (M r).tau i ∈
        Set.Icc (tauHat (M r).psi w - zCrit α * √(vHatParts (M r).N (pt r) (M r).psi w))
          (tauHat (M r).psi w + zCrit α * √(vHatParts (M r).N (pt r) (M r).psi w))}) atTop := by
  have h := NeymanJackknife.wald_coverage μ (fun r => (M r).N) pt (fun r => (M r).psi)
    (fun r i => ((M r).bd_psi i).1) (fun r => (M r).dependsOn_psi) hC hc₂ hc hN hh hd hnd hV hn hK
    hα0 hα1
  have hτ : ∀ r, ∫ w, tauHat (M r).psi w ∂Measure.pi (μ r)
      = (1 / (Fintype.card (U r) : ℝ)) * ∑ i, (M r).tau i := fun r => by
    unfold tauHat
    rw [integral_const_mul, integral_finsetSum _ fun i _ => ((M r).bd_psi i).integrable _]
    simp only [IPWM.integral_psi]
  simp only [hτ] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  funext r
  congr 1
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_Icc, abs_le]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

end Sequence

end NeymanJackknife
end ExperimentLib
