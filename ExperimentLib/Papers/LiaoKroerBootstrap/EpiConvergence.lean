module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Epi-convergence and sums

Liao and Kroer state a Slutsky theorem for epi-convergence (Lemma 1): if `Y t` converges to a
deterministic `Y` in probability and `Z t` converges to `Z` in distribution, then `Z t + Y t`
converges to `Z + Y`. This is false, because addition is not continuous for epi-convergence. On the
line take `Z t = Z = 1 - 1{x = 0}` and `Y t x = min 1 (t |x - 1/t|)`: the dips to zero of the two
functions are at `0` and at `1/t`, and the sum never goes below one. The two forms of convergence in
distribution in their Definition 9 are not equivalent either.

## Main definitions

* `epigraph`, `ballGap`, `attouchWets`, `epiDist`: the epigraph and the Attouch-Wets distance.
* `EpiTendstoInProbability` (Definition 8).
* `EpiTendstoInDistribution` (Definition 9, the inequalities) and `RectangleInfTendsto` (Definition
  9, convergence in distribution of the infima over closed rectangles).

## Main results

* `lemma_1_counterexample`, `definition_9_counterexample`.

## References

* [liao2024bootstrapping] Liao and Kroer, "Bootstrapping Fisher Market Equilibrium and First-Price
  Pacing Equilibrium" (arXiv:2402.02303), Appendix A.8.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal Classical

namespace ExperimentLib.LiaoKroerBootstrap

section Definitions

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]

/-- The space `ℝⁿ × ℝ` of [points of an epigraph](goal), with the Euclidean norm. -/
abbrev EpiSpace (ι : Type*) [Fintype ι] : Type _ := WithLp 2 (EuclideanSpace ℝ ι × ℝ)

/-- The [epigraph `{(x, v) : f x ≤ v}`](goal). -/
def epigraph (f : (ι → ℝ) → EReal) : Set (EpiSpace ι) := {p | f p.fst.ofLp ≤ (p.snd : ℝ)}

/-- The [largest difference between the distances to `A` and to `B` over the ball of radius
`ρ`](goal), the paper's `d_ρ`. -/
noncomputable def ballGap (ρ : ℝ) (A B : Set (EpiSpace ι)) : ℝ :=
  sSup ((fun p => |Metric.infDist p A - Metric.infDist p B|) '' Metric.closedBall 0 ρ)

/-- The [Attouch-Wets distance `∫ d_ρ(A, B) e^(-ρ) dρ`](goal). -/
noncomputable def attouchWets (A B : Set (EpiSpace ι)) : ℝ :=
  ∫ ρ in Ioi (0 : ℝ), ballGap ρ A B * Real.exp (-ρ)

/-- The [Attouch-Wets distance between epigraphs](goal), the paper's `d_epi`. -/
noncomputable def epiDist (f g : (ι → ℝ) → EReal) : ℝ := attouchWets (epigraph f) (epigraph g)

/-- **Definition 8.** [`Z t` epi-converges to `Z` in probability](goal): `P(d_epi(Z t, Z) > ε) → 0`
for every `ε > 0`. -/
def EpiTendstoInProbability (P : Measure Ω) (Z' : ℕ → Ω → (ι → ℝ) → EReal)
    (Z : Ω → (ι → ℝ) → EReal) : Prop :=
  ∀ ε > 0, Tendsto (fun t => P {ω | ε < epiDist (Z' t ω) (Z ω)}) atTop (𝓝 0)

/-- **Definition 9, by inequalities.** [`Z t` epi-converges to `Z` in distribution](goal): for all
finite families of rectangles, the infima over the closed rectangles satisfy the lower bound and the
infima over the open ones the upper bound. The middle inequality of the paper's chain is not a
condition. -/
def EpiTendstoInDistribution (P : Measure Ω) (Z' : ℕ → Ω → (ι → ℝ) → EReal)
    (Z : Ω → (ι → ℝ) → EReal) : Prop :=
  ∀ (k : ℕ) (l u : Fin k → ι → ℝ) (a : Fin k → ℝ), (∀ j i, l j i < u j i) →
    P {ω | ∀ j, (a j : EReal) < ⨅ x ∈ Icc (l j) (u j), Z ω x} ≤
        liminf (fun t => P {ω | ∀ j, (a j : EReal) < ⨅ x ∈ Icc (l j) (u j), Z' t ω x}) atTop ∧
      limsup (fun t => P {ω | ∀ j, (a j : EReal) ≤
          ⨅ x ∈ univ.pi fun i => Ioo (l j i) (u j i), Z' t ω x}) atTop ≤
        P {ω | ∀ j, (a j : EReal) ≤ ⨅ x ∈ univ.pi fun i => Ioo (l j i) (u j i), Z ω x}

/-- **Definition 9, by limit laws, for closed rectangles.** [The infima over every finite family of
closed rectangles converge jointly in distribution](goal). -/
def RectangleInfTendsto (P : Measure Ω) [IsProbabilityMeasure P] (Z' : ℕ → Ω → (ι → ℝ) → EReal)
    (Z : Ω → (ι → ℝ) → EReal) : Prop :=
  ∀ (k : ℕ) (l u : Fin k → ι → ℝ), (∀ j i, l j i < u j i) →
    TendstoInDistribution (fun t ω (j : Fin k) => ⨅ x ∈ Icc (l j) (u j), Z' t ω x) atTop
      (fun ω j => ⨅ x ∈ Icc (l j) (u j), Z ω x) (fun _ => P) P

end Definitions

/-! ### Two dips -/

/-- [One, except zero at the origin](goal). -/
noncomputable def dip (x : Fin 1 → ℝ) : EReal := if x 0 = 0 then 0 else 1

/-- The [continuous dip `min 1 (t |x - 1/t|)`](goal), zero at `1/t`. -/
noncomputable def movingDip (t : ℕ) (x : Fin 1 → ℝ) : EReal :=
  ((min 1 (t * |x 0 - (t : ℝ)⁻¹|) : ℝ) : EReal)

theorem dip_of_eq {x : Fin 1 → ℝ} (h : x 0 = 0) : dip x = 0 := ite_eq_left h

theorem dip_of_ne {x : Fin 1 → ℝ} (h : x 0 ≠ 0) : dip x = 1 := ite_eq_right h

/-- [Both functions are lower semicontinuous, with values in `[0, 1]`](goal), so they are proper. -/
theorem dip_proper :
    LowerSemicontinuous dip ∧ (∀ t, LowerSemicontinuous (movingDip t)) ∧
      (∀ x, 0 ≤ dip x ∧ dip x ≤ 1) ∧ ∀ t x, 0 ≤ movingDip t x ∧ movingDip t x ≤ 1 := by
  have h01 : ∀ x, 0 ≤ dip x ∧ dip x ≤ 1 := fun x => by
    by_cases hx : x 0 = 0
    · rw [dip_of_eq hx]; exact ⟨le_rfl, zero_le_one⟩
    · rw [dip_of_ne hx]; exact ⟨zero_le_one, le_rfl⟩
  refine ⟨fun x y hy => ?_, fun t => ?_, h01, fun t x => ?_⟩
  · change y < dip x at hy
    by_cases hx : x 0 = 0
    · rw [dip_of_eq hx] at hy
      exact Eventually.of_forall fun z => hy.trans_le (h01 z).1
    · have h1 : ∀ᶠ z : Fin 1 → ℝ in 𝓝 x, z 0 ≠ 0 :=
        (continuous_apply 0).continuousAt.eventually_ne hx
      filter_upwards [h1] with z hz
      rwa [dip_of_ne hz, ← dip_of_ne hx]
  · exact (continuous_coe_real_ereal.comp (by fun_prop)).lowerSemicontinuous
  · have h1 : (0 : ℝ) ≤ min 1 (t * |x 0 - (t : ℝ)⁻¹|) := le_min zero_le_one (by positivity)
    have h2 : min 1 (t * |x 0 - (t : ℝ)⁻¹|) ≤ (1 : ℝ) := min_le_left _ _
    exact ⟨by rw [movingDip]; exact_mod_cast h1, by rw [movingDip]; exact_mod_cast h2⟩

theorem mem_epigraph_dip {p : EpiSpace (Fin 1)} :
    p ∈ epigraph dip ↔ 0 ≤ p.snd ∧ (p.fst 0 = 0 ∨ 1 ≤ p.snd) := by
  rw [epigraph, mem_ofPred_eq, dip]
  split_ifs with h
  · simp [h]
  · have : (1 : EReal) ≤ (p.snd : ℝ) ↔ 1 ≤ p.snd := by exact_mod_cast Iff.rfl
    rw [this]
    exact ⟨fun h1 => ⟨by linarith, Or.inr h1⟩, fun h1 => h1.2.resolve_left h⟩

theorem mem_epigraph_movingDip {t : ℕ} {p : EpiSpace (Fin 1)} :
    p ∈ epigraph (movingDip t) ↔ min 1 (t * |p.fst 0 - (t : ℝ)⁻¹|) ≤ p.snd := by
  rw [epigraph, mem_ofPred_eq, movingDip]; exact_mod_cast Iff.rfl

/-- [A point moved horizontally](goal). -/
noncomputable def slide (x : ℝ) (p : EpiSpace (Fin 1)) : EpiSpace (Fin 1) :=
  WithLp.toLp 2 (WithLp.toLp 2 fun _ => x, p.snd)

theorem dist_slide (x : ℝ) (p : EpiSpace (Fin 1)) : dist p (slide x p) = |p.fst 0 - x| := by
  rw [WithLp.prod_dist_eq_of_L2]
  simp [slide, EuclideanSpace.dist_eq, Real.dist_eq, Real.sqrt_sq_eq_abs]

/-- [The two epigraphs are within `2/t` of each other](goal). -/
theorem abs_infDist_dip_le {t : ℕ} (ht : t ≠ 0) (p : EpiSpace (Fin 1)) :
    |Metric.infDist p (epigraph (movingDip t)) - Metric.infDist p (epigraph dip)| ≤ 2 / t := by
  have ht0 : (0 : ℝ) < t := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht)
  have key : ∀ A B : Set (EpiSpace (Fin 1)), A.Nonempty →
      (∀ q ∈ A, ∃ q' ∈ B, dist q q' ≤ 2 / t) →
      Metric.infDist p B ≤ Metric.infDist p A + 2 / t := fun A B hA h => by
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨q, hq, h1⟩ := (Metric.infDist_lt_iff hA).mp
      (lt_add_of_pos_right (Metric.infDist p A) hε)
    obtain ⟨q', hq', h2⟩ := h q hq
    linarith [Metric.infDist_le_dist_of_mem hq' (x := p), dist_triangle p q q']
  have n1 : (epigraph dip).Nonempty :=
    ⟨WithLp.toLp 2 (0, 1), mem_epigraph_dip.mpr ⟨zero_le_one, Or.inr le_rfl⟩⟩
  have n2 : (epigraph (movingDip t)).Nonempty :=
    ⟨WithLp.toLp 2 (0, 1), mem_epigraph_movingDip.mpr (min_le_left _ _)⟩
  have h1 := key _ (epigraph dip) n2 fun q hq => by
    rw [mem_epigraph_movingDip] at hq
    by_cases hv : 1 ≤ q.snd
    · exact ⟨q, mem_epigraph_dip.mpr ⟨by linarith, Or.inr hv⟩, by rw [dist_self]; positivity⟩
    · have h2 : t * |q.fst 0 - (t : ℝ)⁻¹| ≤ q.snd := (min_le_iff.mp hq).resolve_left hv
      refine ⟨slide 0 q, mem_epigraph_dip.mpr ⟨le_trans (by positivity) h2, Or.inl rfl⟩, ?_⟩
      rw [dist_slide, sub_zero]
      have h3 : |q.fst 0 - (t : ℝ)⁻¹| ≤ 1 / t := by
        rw [le_div_iff₀ ht0, mul_comm]; linarith
      have h4 := abs_add_le (q.fst 0 - (t : ℝ)⁻¹) (t : ℝ)⁻¹
      rw [sub_add_cancel, abs_of_pos (inv_pos.mpr ht0)] at h4
      calc |q.fst 0| ≤ 1 / t + (t : ℝ)⁻¹ := by linarith
        _ = 2 / t := by ring
  have h2 := key _ (epigraph (movingDip t)) n1 fun q hq => by
    rw [mem_epigraph_dip] at hq
    rcases hq with ⟨h0, h0' | hv⟩
    · refine ⟨slide (t : ℝ)⁻¹ q, mem_epigraph_movingDip.mpr ?_, ?_⟩
      · refine (min_le_right _ _).trans ?_
        change t * |(t : ℝ)⁻¹ - (t : ℝ)⁻¹| ≤ q.snd
        rwa [sub_self, abs_zero, mul_zero]
      · rw [dist_slide, h0', zero_sub, abs_neg, abs_of_pos (inv_pos.mpr ht0), inv_eq_one_div]
        gcongr; norm_num
    · exact ⟨q, mem_epigraph_movingDip.mpr ((min_le_left _ _).trans hv),
        by rw [dist_self]; positivity⟩
  rw [abs_le]; constructor <;> linarith

theorem epiDist_movingDip_le {t : ℕ} (ht : t ≠ 0) : epiDist (movingDip t) dip ≤ 2 / t := by
  have h1 : ∀ ρ : ℝ, 0 ≤ ballGap ρ (epigraph (movingDip t)) (epigraph dip) ∧
      ballGap ρ (epigraph (movingDip t)) (epigraph dip) ≤ 2 / t := fun ρ =>
    ⟨Real.sSup_nonneg (by rintro _ ⟨p, -, rfl⟩; exact abs_nonneg _),
      Real.sSup_le (by rintro _ ⟨p, -, rfl⟩; exact abs_infDist_dip_le ht p) (by positivity)⟩
  have hi : IntegrableOn (fun ρ : ℝ => 2 / (t : ℝ) * Real.exp (-ρ)) (Ioi 0) :=
    (integrableOn_exp_neg_Ioi 0).const_mul _
  refine (integral_mono_of_nonneg (.of_forall fun ρ => mul_nonneg (h1 ρ).1 (Real.exp_pos _).le) hi
    (.of_forall fun ρ => mul_le_mul_of_nonneg_right (h1 ρ).2 (Real.exp_pos _).le)).trans ?_
  rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]

/-! ### The counterexamples -/

variable {Ω : Type*} [MeasurableSpace Ω]

/-- [The moving dip epi-converges to the fixed one](goal), in the metric of Definition 8. -/
theorem epiTendsto_movingDip (P : Measure Ω) :
    EpiTendstoInProbability P (fun t _ => movingDip t) fun _ => dip := fun ε hε => by
  have h1 : Tendsto (fun t : ℕ => 2 / (t : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h1.eventually_lt_const hε, eventually_ne_atTop 0] with t h2 ht
  have h3 : ¬ε < epiDist (movingDip t) dip := not_lt.mpr ((epiDist_movingDip_le ht).trans h2.le)
  simp [h3]

/-- [A constant sequence epi-converges in distribution](goal), whatever the function. -/
theorem epiTendstoInDistribution_const {ι : Type*} [Fintype ι] (P : Measure Ω)
    (Z : Ω → (ι → ℝ) → EReal) : EpiTendstoInDistribution P (fun _ => Z) Z := fun k l u a _ =>
  ⟨by rw [liminf_const], by rw [limsup_const]⟩

/-- [The two dips never meet](goal). -/
theorem one_le_dip_add {t : ℕ} (ht : t ≠ 0) (x : Fin 1 → ℝ) : 1 ≤ dip x + movingDip t x := by
  have ht0 : (0 : ℝ) < t := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht)
  rw [dip]
  split_ifs with h
  · rw [movingDip, h, zero_sub, abs_neg, abs_of_pos (inv_pos.mpr ht0), mul_inv_cancel₀ ht0.ne',
      min_self, zero_add]
    exact le_rfl
  · exact le_add_of_nonneg_right (dip_proper.2.2.2 t x).1

/-- **Lemma 1 of Liao and Kroer is false.** On any probability space take the deterministic
functions `Z t = Z = Y = dip` and `Y t = movingDip t`, all [lower semicontinuous with values in `[0,
1]`, so proper](goal). Then [`Y t` epi-converges to `Y` in probability and `Z t` epi-converges to
`Z` in distribution, but `Z t + Y t` does not epi-converge to `Z + Y` in distribution](goal). -/
theorem lemma_1_counterexample (P : Measure Ω) [IsProbabilityMeasure P] :
    (LowerSemicontinuous dip ∧ (∀ t, LowerSemicontinuous (movingDip t)) ∧
      (∀ x, 0 ≤ dip x ∧ dip x ≤ 1) ∧ ∀ t x, 0 ≤ movingDip t x ∧ movingDip t x ≤ 1) ∧
    EpiTendstoInProbability P (fun t _ => movingDip t) (fun _ => dip) ∧
    EpiTendstoInDistribution P (fun _ _ => dip) (fun _ => dip) ∧
    ¬EpiTendstoInDistribution P (fun t _ x => dip x + movingDip t x)
      (fun _ x => dip x + dip x) := by
  refine ⟨dip_proper, epiTendsto_movingDip P, epiTendstoInDistribution_const P _, fun h => ?_⟩
  have h1 := (h 1 (fun _ _ => -1) (fun _ _ => 1) (fun _ => 1) fun _ _ => by norm_num).2
  have h2 : ∀ᶠ t : ℕ in atTop, P {ω : Ω | ∀ _ : Fin 1, ((1 : ℝ) : EReal) ≤
      ⨅ x ∈ univ.pi fun _ : Fin 1 => Ioo (-1 : ℝ) 1, (dip x + movingDip t x)} = 1 := by
    filter_upwards [eventually_ne_atTop 0] with t ht
    have : ∀ _ : Fin 1, ((1 : ℝ) : EReal) ≤
        ⨅ x ∈ univ.pi fun _ : Fin 1 => Ioo (-1 : ℝ) 1, (dip x + movingDip t x) := fun _ =>
      le_iInf₂ fun x _ => one_le_dip_add ht x
    exact (congrArg P (eq_univ_of_forall fun _ => this)).trans measure_univ
  have h3 : ¬∀ _ : Fin 1, ((1 : ℝ) : EReal) ≤
      ⨅ x ∈ univ.pi fun _ : Fin 1 => Ioo (-1 : ℝ) 1, (dip x + dip x) := fun h4 => by
    have h5 := (h4 0).trans (iInf₂_le (0 : Fin 1 → ℝ) (by simp))
    rw [dip_of_eq (by rfl), add_zero] at h5
    exact absurd h5 (by simp)
  rw [limsup_congr h2, limsup_const] at h1
  have h4 : P {_ω : Ω | ∀ _ : Fin 1, ((1 : ℝ) : EReal) ≤
      ⨅ x ∈ univ.pi fun _ : Fin 1 => Ioo (-1 : ℝ) 1, (dip x + dip x)} = 0 :=
    (congrArg P (eq_empty_of_forall_notMem fun _ => h3)).trans measure_empty
  exact absurd (h1.trans_eq h4) (by simp)

theorem iInf_dip {S : Set (Fin 1 → ℝ)} (hS : S.Nonempty) :
    ⨅ x ∈ S, dip x = if (0 : Fin 1 → ℝ) ∈ S then 0 else 1 := by
  split_ifs with h
  · exact le_antisymm ((iInf₂_le _ h).trans (dip_of_eq rfl).le)
      (le_iInf₂ fun x _ => (dip_proper.2.2.1 x).1)
  · obtain ⟨y, hy⟩ := hS
    refine le_antisymm ((iInf₂_le y hy).trans (dip_proper.2.2.1 y).2) (le_iInf₂ fun x hx => ?_)
    have : x 0 ≠ 0 := fun h0 => h (by
      have e : x = 0 := funext fun i => by rw [Subsingleton.elim i 0]; exact h0
      rwa [← e])
    rw [dip_of_ne this]

/-- **The two conditions of Definition 9 are not equivalent.** On any probability space, [the
deterministic `movingDip t` epi-converges to `dip` in probability and satisfies the inequalities of
Definition 9, but its infimum over `[-1, 0]` is `1` for every `t` and that of `dip` is `0`, so the
infima over closed rectangles do not converge in distribution](goal). -/
theorem definition_9_counterexample (P : Measure Ω) [IsProbabilityMeasure P] :
    EpiTendstoInProbability P (fun t _ => movingDip t) (fun _ => dip) ∧
    EpiTendstoInDistribution P (fun t _ => movingDip t) (fun _ => dip) ∧
    ¬RectangleInfTendsto P (fun t _ => movingDip t) (fun _ => dip) := by
  refine ⟨epiTendsto_movingDip P, fun k l u a hlu => ⟨?_, ?_⟩, fun h => ?_⟩
  · -- closed rectangles
    by_cases h : ∀ j, (a j : EReal) < ⨅ x ∈ Icc (l j) (u j), dip x
    · have h2 : ∀ᶠ t : ℕ in atTop, ∀ j,
          (a j : EReal) < ⨅ x ∈ Icc (l j) (u j), movingDip t x := by
        refine eventually_all.mpr fun j => ?_
        have hj := h j
        rw [iInf_dip ⟨l j, left_mem_Icc.mpr fun i => (hlu j i).le⟩] at hj
        split_ifs at hj with h0
        · exact .of_forall fun t => hj.trans_le (le_iInf₂ fun x _ => (dip_proper.2.2.2 t x).1)
        · -- the rectangle stays away from the origin
          obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isClosed_Icc.isOpen_compl _ h0
          have h1 : Tendsto (fun t : ℕ => 2 / (t : ℝ)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
          filter_upwards [h1.eventually_lt_const hδ, eventually_ne_atTop 0] with t h2 ht
          refine hj.trans_le (le_iInf₂ fun x hx => ?_)
          have ht0 : (0 : ℝ) < t := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht)
          have h3 : δ ≤ |x 0| := by
            by_contra h4
            refine hball (show x ∈ Metric.ball 0 δ from ?_) hx
            rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hδ]
            intro i; rw [Subsingleton.elim i 0]; exact not_le.mp h4
          have h4 := abs_sub_abs_le_abs_sub (x 0) (t : ℝ)⁻¹
          rw [abs_of_pos (inv_pos.mpr ht0)] at h4
          have h5 : 1 / (t : ℝ) ≤ |x 0 - (t : ℝ)⁻¹| := by
            have : 2 / (t : ℝ) = 1 / t + (t : ℝ)⁻¹ := by ring
            linarith
          rw [div_le_iff₀ ht0, mul_comm] at h5
          rw [movingDip, min_eq_left h5]; exact le_rfl
      have h3 : ∀ᶠ t : ℕ in atTop, P {ω : Ω | ∀ j,
          (a j : EReal) < ⨅ x ∈ Icc (l j) (u j), movingDip t x} = 1 := by
        filter_upwards [h2] with t ht
        simp only [ht, implies_true, ofPred_true, measure_univ]
      rw [liminf_congr h3, liminf_const]
      exact prob_le_one
    · simp only [h, ofPred_false, measure_empty, zero_le]
  · -- open rectangles
    by_cases h : ∀ j, (a j : EReal) ≤ ⨅ x ∈ univ.pi fun i => Ioo (l j i) (u j i), dip x
    · simp only [h, implies_true, ofPred_true, measure_univ]
      exact limsup_le_of_le (by isBoundedDefault) (.of_forall fun t => prob_le_one)
    · obtain ⟨j, hj⟩ := not_forall.mp h
      have hne : (univ.pi fun i => Ioo (l j i) (u j i)).Nonempty :=
        univ_pi_nonempty_iff.mpr fun i => nonempty_Ioo.mpr (hlu j i)
      have h2 : ∀ᶠ t : ℕ in atTop,
          ¬(a j : EReal) ≤ ⨅ x ∈ univ.pi fun i => Ioo (l j i) (u j i), movingDip t x := by
        rw [iInf_dip hne] at hj
        split_ifs at hj with h0
        · have hopen : IsOpen (univ.pi fun i => Ioo (l j i) (u j i)) :=
            isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
          have h1 : Tendsto (fun (t : ℕ) (_ : Fin 1) => (t : ℝ)⁻¹) atTop (𝓝 0) :=
            tendsto_pi_nhds.mpr fun _ => tendsto_natCast_atTop_atTop.inv_tendsto_atTop
          filter_upwards [h1.eventually_mem (hopen.mem_nhds h0)] with t ht h4
          refine hj (h4.trans ((iInf₂_le _ ht).trans ?_))
          simp [movingDip]
        · refine .of_forall fun t h4 => ?_
          obtain ⟨y, hy⟩ := hne
          exact hj (h4.trans ((iInf₂_le y hy).trans (dip_proper.2.2.2 t y).2))
      have h3 : ∀ᶠ t : ℕ in atTop, P {ω : Ω | ∀ j, (a j : EReal) ≤
          ⨅ x ∈ univ.pi fun i => Ioo (l j i) (u j i), movingDip t x} = 0 := by
        filter_upwards [h2] with t ht
        have : ¬∀ j, (a j : EReal) ≤
            ⨅ x ∈ univ.pi fun i => Ioo (l j i) (u j i), movingDip t x := fun h5 => ht (h5 j)
        simp only [this, ofPred_false, measure_empty]
      rw [limsup_congr h3, limsup_const]
      exact zero_le
  · -- the infimum over `[-1, 0]`
    have h1 := (h 1 (fun _ _ => -1) (fun _ _ => 0) fun _ _ => by norm_num).tendsto
    have h2 := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h1
      (isClosed_singleton (x := fun _ : Fin 1 => (1 : EReal)))
    have e1 : ∀ᶠ t : ℕ in atTop, (fun _ : Fin 1 =>
        ⨅ x ∈ Icc (fun _ : Fin 1 => (-1 : ℝ)) (fun _ => 0), movingDip t x) = fun _ => 1 := by
      filter_upwards [eventually_ne_atTop 0] with t ht
      have ht0 : (0 : ℝ) < t := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht)
      have h5 : ∀ x ∈ Icc (fun _ : Fin 1 => (-1 : ℝ)) (fun _ => 0), movingDip t x = 1 :=
        fun x hx => by
          have hx0 : x 0 ≤ 0 := hx.2 0
          have h6 : 1 ≤ t * |x 0 - (t : ℝ)⁻¹| := by
            have h7 : (t : ℝ)⁻¹ ≤ |x 0 - (t : ℝ)⁻¹| := by
              rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
            calc (1 : ℝ) = t * (t : ℝ)⁻¹ := (mul_inv_cancel₀ ht0.ne').symm
              _ ≤ _ := by gcongr
          rw [movingDip, min_eq_left h6]; rfl
      funext _
      refine le_antisymm ?_ (le_iInf₂ fun x hx => (h5 x hx).ge)
      exact (iInf₂_le (fun _ => 0) ⟨fun _ => by norm_num, le_rfl⟩).trans
        (dip_proper.2.2.2 t _).2
    have e2 : (fun _ : Fin 1 => ⨅ x ∈ Icc (fun _ : Fin 1 => (-1 : ℝ)) (fun _ => 0), dip x) =
        fun _ => 0 := by
      funext _
      rw [iInf_dip (nonempty_Icc.mpr fun _ => by norm_num)]
      exact ite_eq_left ⟨fun _ => by norm_num, fun _ => le_rfl⟩
    have h3 : ∀ᶠ t : ℕ in atTop, (P.map fun _ : Ω => fun _ : Fin 1 =>
        ⨅ x ∈ Icc (fun _ : Fin 1 => (-1 : ℝ)) (fun _ => 0), movingDip t x)
          {fun _ => (1 : EReal)} = 1 := by
      filter_upwards [e1] with t ht
      rw [ht, Measure.map_const, measure_univ, one_smul]
      simp
    have h4 : (P.map fun _ : Ω => fun _ : Fin 1 =>
        ⨅ x ∈ Icc (fun _ : Fin 1 => (-1 : ℝ)) (fun _ => 0), dip x) {fun _ => (1 : EReal)} = 0 := by
      rw [e2, Measure.map_const, measure_univ, one_smul]
      simp [funext_iff]
    have h5 := (limsup_congr h3).symm.trans_le (h2.trans_eq h4)
    rw [limsup_const] at h5
    simp at h5

end ExperimentLib.LiaoKroerBootstrap
