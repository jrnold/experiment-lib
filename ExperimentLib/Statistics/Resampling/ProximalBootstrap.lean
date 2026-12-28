module

public import ExperimentLib.Optimization.ConeStability
public import ExperimentLib.Statistics.Asymptotics.AsymptoticallyLinear
public import ExperimentLib.Statistics.Resampling.ConditionalSlutsky

/-!
# The proximal bootstrap for constrained estimators

The proximal bootstrap solves a quadratic program whose linear term is a bootstrap gradient, whose
matrix estimates a Hessian, and whose constraint set approximates a cone after scaling. Given the
data, its solution converges in law to the minimizer of the limiting quadratic program.

## Main definitions

* `IsApproxMinOn f C r x`: `x` minimizes `f` over `C` up to `r`.

## Main results

* `tendstoInMeasure_sub_coneArgmin`: the solution is close to that of the limiting program.
* `condLawTendsto_coneArgmin`: the conditional limit of the solution.

## References

* [liao2024bootstrapping] Liao and Kroer, "Bootstrapping Fisher Market Equilibrium and First-Price
  Pacing Equilibrium" (arXiv:2402.02303), proofs of Theorems 3.2, 4, and 8.
-/

@[expose] public section

open ExperimentLib.Optimization ExperimentLib.Statistics.Asymptotics MeasureTheory
  ProbabilityTheory Filter Topology
open scoped ENNReal

namespace ExperimentLib.Statistics.Resampling

/-- [`x` lies in `C` and minimizes `f` over `C` up to `r`](goal). -/
def IsApproxMinOn {X : Type*} (f : X → ℝ) (C : Set X) (r : ℝ) (x : X) : Prop :=
  x ∈ C ∧ ∀ y ∈ C, f x ≤ f y + r

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} {S : ℕ → Type*}
  [∀ t, MeasurableSpace (S t)] {Q : ∀ t, Measure (S t)}

/-- **Quadratic programs with estimated data.** On one probability space let [the linear terms `G`
be bounded in probability](hyp:hG), [the matrices converge in probability](hyp:hM) to [a positive
definite `H`](hyp:hH), and [the constraint sets be close to the cone on every ball, with probability
tending to one](hyp:hC). If [`T` minimizes the program up to an error `r`](hyp:hT) that [tends to
zero in probability](hyp:hr), then [`T` is close to the minimizer of the limiting program with the
same linear term](goal). -/
theorem tendstoInMeasure_sub_coneArgmin {Ω' : Type*} [MeasurableSpace Ω'] {R : Measure Ω'}
    {H : Matrix ι ι ℝ} (hH : H.PosDef) {A B : Set ι} {G : ℕ → Ω' → ι → ℝ}
    (hG : BoundedInProbability R G) {M : ℕ → Ω' → Matrix ι ι ℝ}
    (hM : ∀ i k, TendstoInMeasure R (fun t ω => M t ω i k) atTop fun _ => H i k)
    {C : ℕ → Ω' → Set (ι → ℝ)}
    (hC : ∀ ρ, ∀ δ > 0, Tendsto (fun t => R {ω | ¬ IsNearCone (C t ω) A B ρ δ}) atTop (𝓝 0))
    {r : ℕ → Ω' → ℝ} (hr : TendstoInMeasure R r atTop fun _ => 0) {T : ℕ → Ω' → ι → ℝ}
    (hT : Tendsto (fun t => R {ω | ¬ IsApproxMinOn (coneQuad (M t ω) (G t ω)) (C t ω) (r t ω)
      (T t ω)}) atTop (𝓝 0)) :
    TendstoInMeasure R (fun t ω => T t ω - coneArgmin H A B (G t ω)) atTop fun _ => 0 := by
  have hM' : TendstoInMeasure R (fun t ω i k => M t ω i k) atTop fun _ i k => H i k :=
    tendstoInMeasure_pi_iff.mpr fun i => tendstoInMeasure_pi_iff.mpr fun k => hM i k
  rw [tendstoInMeasure_iff_dist] at hM' hr ⊢
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  obtain ⟨e, -, he0, he⟩ := ENNReal.lt_iff_exists_real_btwn.mp (ENNReal.half_pos hη.ne')
  obtain ⟨K, -, hK⟩ := hG e (ENNReal.ofReal_pos.mp he0)
  obtain ⟨δ, hδ, ρ, h1⟩ := exists_norm_sub_coneArgmin_le_of_quad hH A B K (half_pos hε)
  have h2 := (((hM' δ hδ).add (hr δ hδ)).add (hC ρ δ hδ)).add hT
  simp only [add_zero] at h2
  filter_upwards [hK, ENNReal.tendsto_nhds_zero.mp h2 _ (ENNReal.half_pos hη.ne')] with t h3 h4
  refine (measure_mono (t := {ω | K < ‖G t ω‖} ∪ ((({ω | δ ≤ dist (fun i k => M t ω i k) fun i k =>
    H i k} ∪ {ω | δ ≤ dist (r t ω) 0}) ∪ {ω | ¬ IsNearCone (C t ω) A B ρ δ}) ∪
    {ω | ¬ IsApproxMinOn (coneQuad (M t ω) (G t ω)) (C t ω) (r t ω) (T t ω)})) fun ω hω => ?_).trans
    ((measure_union_le _ _).trans ((add_le_add (h3.trans he.le)
      (((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add
        (measure_union_le _ _) le_rfl)) le_rfl)).trans h4)).trans_eq (ENNReal.add_halves η)))
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_le, not_not] at hcon hω
  obtain ⟨k1, ⟨⟨k2, k3⟩, k4⟩, k5, k6⟩ := hcon
  have k7 := h1 (M t ω) (G t ω) (T t ω) (C t ω) (fun i k => by
    rw [← Real.dist_eq]
    exact ((dist_le_pi_dist (fun k => M t ω i k) (fun k => H i k) k).trans
      (dist_le_pi_dist (fun i k => M t ω i k) (fun i k => H i k) i)).trans k2.le) k1 k4 k5
    fun k hk => (k6 k hk).trans (by
      rw [Real.dist_eq, sub_zero] at k3
      linarith [le_abs_self (r t ω)])
  rw [dist_zero_right] at hω
  linarith

variable [DecidableEq ι] {Γ : Matrix ι ι ℝ}

private theorem condLawTendsto_coneArgmin_aux [IsProbabilityMeasure P]
    [∀ t, IsProbabilityMeasure (Q t)]
    {H : Matrix ι ι ℝ} (hH : H.PosDef) {A B : Set ι} {G : ∀ t, Ω → S t → ι → ℝ}
    (hG : CondLawTendsto P Q (fun t ω W => (WithLp.toLp 2 (G t ω W) : EuclideanSpace ℝ ι))
      (multivariateGaussian 0 Γ))
    (hGm : ∀ t, AEMeasurable (Function.uncurry (G t)) (P.prod (Q t)))
    {M : ℕ → Ω → Matrix ι ι ℝ}
    (hM : ∀ i k, TendstoInMeasure P (fun t ω => M t ω i k) atTop fun _ => H i k)
    {C : ℕ → Ω → Set (ι → ℝ)}
    (hC : ∀ ρ, ∀ δ > 0, Tendsto (fun t => P {ω | ¬ IsNearCone (C t ω) A B ρ δ}) atTop (𝓝 0))
    {r : ∀ t, Ω → S t → ℝ}
    (hr : TendstoInMeasure (jointLaw P Q) (fun t q => r t q.1 (q.2 t)) atTop fun _ => 0)
    {T : ∀ t, Ω → S t → ι → ℝ}
    (hTm : ∀ t, ∀ᵐ ω ∂P, AEMeasurable (T t ω) (Q t))
    (hT : Tendsto (fun t => jointLaw P Q {q | ¬ IsApproxMinOn (coneQuad (M t q.1)
      (G t q.1 (q.2 t))) (C t q.1) (r t q.1 (q.2 t)) (T t q.1 (q.2 t))}) atTop (𝓝 0)) :
    CondLawTendsto P Q T
      ((multivariateGaussian 0 Γ).map fun g => coneArgmin H A B (WithLp.ofLp g)) := by
  have hGm' : ∀ t, AEMeasurable (Function.uncurry fun ω W =>
      (WithLp.toLp 2 (G t ω W) : EuclideanSpace ℝ ι)) (P.prod (Q t)) := fun t =>
    (WithLp.measurable_toLp 2 _).comp_aemeasurable (hGm t)
  have hGs : ∀ t, ∀ᵐ ω ∂P, AEMeasurable (G t ω) (Q t) := fun t => by
    filter_upwards [Measure.ae_ae_of_ae_prod (hGm t).ae_eq_mk] with ω hω
    exact ⟨_, (hGm t).measurable_mk.comp measurable_prodMk_left, hω⟩
  have hcont : Continuous fun g : EuclideanSpace ℝ ι => coneArgmin H A B (WithLp.ofLp g) :=
    (continuous_coneArgmin hH A B).comp (PiLp.continuous_ofLp 2 _)
  have hGb : BoundedInProbability (jointLaw P Q) fun t q => G t q.1 (q.2 t) := by
    intro δ hδ
    obtain ⟨K, hK, h1⟩ := hG.boundedInProbability (.of_forall hGm') δ hδ
    refine ⟨K, hK, h1.mono fun t ht => (measure_mono fun q hq => ?_).trans ht⟩
    rw [Set.mem_ofPred_eq] at hq ⊢
    refine hq.trans_le ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_)
    exact PiLp.norm_apply_le (WithLp.toLp 2 (G t q.1 (q.2 t)) : EuclideanSpace ℝ ι) i
  refine (hG.comp_continuous (fun t => (hGs t).mono fun ω hω =>
    (WithLp.measurable_toLp 2 _).comp_aemeasurable hω) hcont).of_tendstoInMeasure_sub
    (fun t => (hGs t).mono fun ω hω =>
      (continuous_coneArgmin hH A B).measurable.comp_aemeasurable hω) hTm ?_
  refine tendstoInMeasure_sub_coneArgmin hH hGb (M := fun t q => M t q.1) (C := fun t q => C t q.1)
    (fun i k => tendstoInMeasure_jointLaw_fst (hM i k)) (fun ρ δ hδ => ?_) hr hT
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hC ρ δ hδ)
    (fun _ => zero_le) fun t => jointLaw_fst_le {ω | ¬ IsNearCone (C t ω) A B ρ δ}

/-- **The proximal bootstrap.** Let [the bootstrap gradients `G` converge, given the data, to a
centered normal law, in probability](hyp:hG), [the Hessian estimates converge in
probability](hyp:hM) to [a positive definite `H`](hyp:hH), and [the scaled constraint sets be close
to the cone `{h : h i = 0 on A, h i ≤ 0 on B}` on every ball, with probability tending to
one](hyp:hC). If [`T` minimizes `G · h + (1/2) h · M h` over the constraint set up to an error `r`,
with probability tending to one](hyp:hT), and [the error tends to zero in probability](hyp:hr), then
[the conditional laws of `T` converge in probability to the law of the minimizer of the limiting
program over the cone](goal). [Both statistics are measurable in the data and the
weights](hyp:hGm,hTm). -/
theorem condLawTendsto_coneArgmin [IsProbabilityMeasure P] [∀ t, IsProbabilityMeasure (Q t)]
    {H : Matrix ι ι ℝ} (hH : H.PosDef) {A B : Set ι} {G : ∀ t, Ω → S t → ι → ℝ}
    (hG : CondLawTendsto P Q (fun t ω W => (WithLp.toLp 2 (G t ω W) : EuclideanSpace ℝ ι))
      (multivariateGaussian 0 Γ))
    (hGm : ∀ᶠ t in atTop, AEMeasurable (Function.uncurry (G t)) (P.prod (Q t)))
    {M : ℕ → Ω → Matrix ι ι ℝ}
    (hM : ∀ i k, TendstoInMeasure P (fun t ω => M t ω i k) atTop fun _ => H i k)
    {C : ℕ → Ω → Set (ι → ℝ)}
    (hC : ∀ ρ, ∀ δ > 0, Tendsto (fun t => P {ω | ¬ IsNearCone (C t ω) A B ρ δ}) atTop (𝓝 0))
    {r : ∀ t, Ω → S t → ℝ}
    (hr : TendstoInMeasure (jointLaw P Q) (fun t q => r t q.1 (q.2 t)) atTop fun _ => 0)
    {T : ∀ t, Ω → S t → ι → ℝ}
    (hTm : ∀ᶠ t in atTop, ∀ᵐ ω ∂P, AEMeasurable (T t ω) (Q t))
    (hT : Tendsto (fun t => jointLaw P Q {q | ¬ IsApproxMinOn (coneQuad (M t q.1)
      (G t q.1 (q.2 t))) (C t q.1) (r t q.1 (q.2 t)) (T t q.1 (q.2 t))}) atTop (𝓝 0)) :
    CondLawTendsto P Q T
      ((multivariateGaussian 0 Γ).map fun g => coneArgmin H A B (WithLp.ofLp g)) := by
  classical
  obtain ⟨n, hn⟩ := eventually_atTop.mp (hGm.and hTm)
  let G' : ∀ t, Ω → S t → ι → ℝ := fun t => if n ≤ t then G t else 0
  let T' : ∀ t, Ω → S t → ι → ℝ := fun t => if n ≤ t then T t else 0
  have hG' : ∀ t, n ≤ t → G' t = G t := fun t ht => ite_eq_left ht
  have hT' : ∀ t, n ≤ t → T' t = T t := fun t ht => ite_eq_left ht
  have hev := eventually_ge_atTop (α := ℕ) n
  refine CondLawTendsto.congr (T := T') (hev.mono fun t ht => hT' t ht)
    (condLawTendsto_coneArgmin_aux hH (G := G') (hG.congr (hev.mono fun t ht => ?_))
      (fun t => ?_) hM hC hr (fun t => ?_) (hT.congr' (hev.mono fun t ht => ?_)))
  · rw [hG' t ht]
  · by_cases ht : n ≤ t
    · rw [hG' t ht]; exact (hn t ht).1
    · simp only [G', ite_eq_right ht]; exact aemeasurable_const
  · by_cases ht : n ≤ t
    · rw [hT' t ht]; exact (hn t ht).2
    · simp only [T', ite_eq_right ht]; exact .of_forall fun _ => aemeasurable_const
  · beta_reduce; rw [hG' t ht, hT' t ht]

end ExperimentLib.Statistics.Resampling
