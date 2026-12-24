/-
Satisfiability witnesses for Deng, Knoblich & Lu (2018) that apply each theorem to a concrete
model, with every hypothesis discharged.

The probabilistic results use i.i.d. pairs `(Xₖ, Yₖ) = F(ωₖ)` built from i.i.d. coordinates
`ωₖ ∈ Bool × Bool` under the infinite product of `δ_(true, true)`, with
`F(b) = (if b.1 then 2 else 1, if b.2 then 3 else 1)`. The pairs are bounded (so square
integrable), independent, identically distributed, and `X ≥ 1` (so `μx ≠ 0`). The limit laws
are matched by taking `Z = id` on the normal law with the stated variance. The algebraic results
are applied to small explicit inputs.

The quantile results use i.i.d. uniform observations on `[0, 1]` at the median, and eq. (5) uses
independent standard normal cluster means with every observation equal to its cluster mean.
-/
module

public import ExperimentLib.Papers.DengKnoblichLu.Asymptotic
public import ExperimentLib.Papers.DengKnoblichLu.Cluster
public import ExperimentLib.Papers.DengKnoblichLu.Variance
public import ExperimentLib.Papers.DengKnoblichLu.DiffMeans
public import ExperimentLib.Papers.DengKnoblichLu.ClusterModel
public import ExperimentLib.Papers.DengKnoblichLu.QuantileCLT
public import ExperimentLib.Papers.DengKnoblichLu.Delta
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology NNReal

namespace ExperimentLib
namespace DengKnoblichLu
namespace WitnessApplied

/-- The map from a coordinate to a pair. -/
noncomputable def F (b : Bool × Bool) : ℝ × ℝ := (if b.1 then 2 else 1, if b.2 then 3 else 1)

lemma measurable_F : Measurable F := measurable_of_countable F

/-- The i.i.d. coordinates. -/
noncomputable abbrev Pm : Measure (ℕ → Bool × Bool) :=
  Measure.infinitePi fun _ => Measure.dirac (true, true)

/-- The first coordinate of the pair. -/
noncomputable abbrev Xs : ℕ → (ℕ → Bool × Bool) → ℝ := fun k ω => (F (ω k)).1

/-- The second coordinate of the pair. -/
noncomputable abbrev Ys : ℕ → (ℕ → Bool × Bool) → ℝ := fun k ω => (F (ω k)).2

lemma measurable_Xs (k : ℕ) : Measurable (Xs k) :=
  measurable_fst.comp (measurable_F.comp (measurable_pi_apply k))

lemma measurable_Ys (k : ℕ) : Measurable (Ys k) :=
  measurable_snd.comp (measurable_F.comp (measurable_pi_apply k))

lemma memLp_Xs (k : ℕ) : MemLp (Xs k) 2 Pm :=
  MemLp.of_bound (measurable_Xs k).aestronglyMeasurable 2 (ae_of_all _ fun ω => by
    simp only [Xs, F, Real.norm_eq_abs]; split_ifs <;> norm_num)

lemma memLp_Ys (k : ℕ) : MemLp (Ys k) 2 Pm :=
  MemLp.of_bound (measurable_Ys k).aestronglyMeasurable 3 (ae_of_all _ fun ω => by
    simp only [Ys, F, Real.norm_eq_abs]; split_ifs <;> norm_num)

lemma indep_pairs : iIndepFun (fun k ω => (Xs k ω, Ys k ω)) Pm :=
  iIndepFun_infinitePi (P := fun _ : ℕ => Measure.dirac (true, true)) (X := fun _ => F)
    fun _ => measurable_F

lemma ident_pairs (k : ℕ) :
    IdentDistrib (fun ω => (Xs k ω, Ys k ω)) (fun ω => (Xs 0 ω, Ys 0 ω)) Pm Pm := by
  have h : IdentDistrib (fun ω : ℕ → Bool × Bool => ω k) (fun ω => ω 0) Pm Pm :=
    ⟨(measurable_pi_apply k).aemeasurable, (measurable_pi_apply 0).aemeasurable, by
      rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]⟩
  exact h.comp measurable_F

lemma integral_Xs_ne_zero : ∫ ω, Xs 0 ω ∂Pm ≠ 0 := by
  simp [Xs, F]

/-- The Delta-method variance of eq. (4), as an `ℝ≥0`. -/
noncomputable abbrev vr : ℝ≥0 :=
  ((Var[Ys 0; Pm] - 2 * ((∫ ω, Ys 0 ω ∂Pm) / ∫ ω, Xs 0 ω ∂Pm) * cov[Xs 0, Ys 0; Pm]
    + ((∫ ω, Ys 0 ω ∂Pm) / ∫ ω, Xs 0 ω ∂Pm) ^ 2 * Var[Xs 0; Pm]) /
      (∫ ω, Xs 0 ω ∂Pm) ^ 2).toNNReal

/-- §2.1: the covariance of two sample means of i.i.d. pairs. -/
theorem cov_mean_mean_iid_model (n : ℕ) :
    cov[fun ω => (∑ k ∈ range n, Xs k ω) / n, fun ω => (∑ k ∈ range n, Ys k ω) / n; Pm] =
      cov[Xs 0, Ys 0; Pm] / n :=
  cov_mean_mean_iid memLp_Xs memLp_Ys indep_pairs ident_pairs n

/-- Eq. (3): `W` at the sample means of `xₖ = k`, `yₖ = 1` over `{0, 1, 2}`. -/
theorem ratioW_mean_model :
    ratioW 1 2 ((∑ k ∈ range 3, (k : ℝ)) / (range 3).card)
        ((∑ k ∈ range 3, (fun _ : ℕ => (1 : ℝ)) k) / (range 3).card) =
      (∑ k ∈ range 3, ratioW 1 2 (k : ℝ) ((fun _ : ℕ => (1 : ℝ)) k)) / (range 3).card :=
  ratioW_mean 1 2 (range 3) (fun k => (k : ℝ)) fun _ => 1

/-- Eq. (4): the ratio CLT for the i.i.d. pairs. -/
theorem ratio_clt_model :
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt n * (smean Ys n ω / smean Xs n ω -
        (∫ ω, Ys 0 ω ∂Pm) / ∫ ω, Xs 0 ω ∂Pm)) atTop (id : ℝ → ℝ) (fun _ => Pm)
      (gaussianReal 0 vr) :=
  ratio_clt (hXm := measurable_Xs) (hYm := measurable_Ys) (hX0 := memLp_Xs 0)
    (hY0 := memLp_Ys 0) (hindep := indep_pairs) (hident := ident_pairs) integral_Xs_ne_zero
    HasLaw.id

/-- Eq. (6): the cluster CLT, with the i.i.d. pairs as cluster sizes and totals. -/
theorem cluster_clt_model :
    TendstoInDistribution
      (fun (K : ℕ) ω => Real.sqrt K * ((∑ i ∈ range K, Ys i ω) / (∑ i ∈ range K, Xs i ω) -
        (∫ ω, Ys 0 ω ∂Pm) / ∫ ω, Xs 0 ω ∂Pm)) atTop (id : ℝ → ℝ) (fun _ => Pm)
      (gaussianReal 0 vr) :=
  cluster_clt (hXm := measurable_Xs) (hYm := measurable_Ys) (hX0 := memLp_Xs 0)
    (hY0 := memLp_Ys 0) (hindep := indep_pairs) (hident := ident_pairs) integral_Xs_ne_zero
    HasLaw.id

/-- Algorithm 1: the mean of the second-order term for the i.i.d. pairs. -/
theorem E_second_order_term_model (n : ℕ) :
    ∫ ω, -(ratioW (∫ ω, Xs 0 ω ∂Pm) (∫ ω, Ys 0 ω ∂Pm) ((∑ k ∈ range n, Xs k ω) / n)
        ((∑ k ∈ range n, Ys k ω) / n) * ((∑ k ∈ range n, Xs k ω) / n - ∫ ω, Xs 0 ω ∂Pm)
        / ∫ ω, Xs 0 ω ∂Pm) ∂Pm =
      ((∫ ω, Ys 0 ω ∂Pm) / (∫ ω, Xs 0 ω ∂Pm) * Var[Xs 0; Pm] - cov[Xs 0, Ys 0; Pm]) /
        (n * (∫ ω, Xs 0 ω ∂Pm) ^ 2) :=
  E_second_order_term (hX := memLp_Xs) (hY := memLp_Ys) (hindep := indep_pairs)
    (hident := ident_pairs) n integral_Xs_ne_zero

/-- §3.2: two clusters of sizes `1` and `2` with unit outcomes. -/
theorem clusterMean_eq_ratio_model :
    (∑ i ∈ range 2, ∑ j : Fin (i + 1), (fun _ _ => (1 : ℝ)) i j) /
        (∑ i ∈ range 2, ((i + 1 : ℕ) : ℝ)) =
      ((∑ i ∈ range 2, ∑ j : Fin (i + 1), (fun _ _ => (1 : ℝ)) i j) / (2 : ℕ)) /
        ((∑ i ∈ range 2, ((i + 1 : ℕ) : ℝ)) / (2 : ℕ)) :=
  clusterMean_eq_ratio 2 (fun i => i + 1) fun _ _ => 1

/-- §2.1: the CLT for the difference of two sample means of the i.i.d. pairs. -/
theorem diff_means_clt_model :
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt n * ((smean Ys n ω - smean Xs n ω) -
        ((∫ ω, Ys 0 ω ∂Pm) - ∫ ω, Xs 0 ω ∂Pm))) atTop (id : ℝ → ℝ) (fun _ => Pm)
      (gaussianReal 0 (Var[Ys 0; Pm] + Var[Xs 0; Pm] - 2 * cov[Xs 0, Ys 0; Pm]).toNNReal) :=
  diff_means_clt memLp_Xs memLp_Ys indep_pairs ident_pairs HasLaw.id

/-- Eq. (1): the Delta method for `Tₙ = g/√n`, `g ~ N(0, 1)`, and `φ(x) = (x + 1)²` at `0`. -/
theorem delta_univariate_model :
    TendstoInDistribution
      (fun (n : ℕ) (g : ℝ) => Real.sqrt n * ((g / Real.sqrt n + 1) ^ 2 - ((0 : ℝ) + 1) ^ 2)) atTop
        (fun g : ℝ => (2 : ℝ) * id g) (fun _ => gaussianReal 0 1) (gaussianReal 0 1) :=
  (delta_univariate (T := fun (n : ℕ) (g : ℝ) => g / Real.sqrt n) (φ := fun x => (x + 1) ^ 2)
    (θ := 0) (d := 2) (fun n => Measurable.aemeasurable (by fun_prop)) (by fun_prop)
    (by simpa using ((hasDerivAt_id (0 : ℝ)).add_const 1).fun_pow 2) HasLaw.id
    delta_continuous_counterexample.2.1).1

/-! ### Uniform observations -/

/-- The uniform law on `[0, 1]`. -/
noncomputable abbrev unif : Measure ℝ := volume.restrict (Set.Icc 0 1)

instance : IsProbabilityMeasure unif := ⟨by simp [unif]⟩

/-- I.i.d. uniform observations. -/
noncomputable abbrev Pu : Measure (ℕ → ℝ) := Measure.infinitePi fun _ => unif

/-- The `k`th observation. -/
abbrev Us : ℕ → (ℕ → ℝ) → ℝ := fun k ω => ω k

lemma indep_Us : iIndepFun Us Pu :=
  iIndepFun_infinitePi (P := fun _ : ℕ => unif) (X := fun _ => id) fun _ => measurable_id

lemma ident_Us (k : ℕ) : IdentDistrib (Us k) (Us 0) Pu Pu :=
  ⟨(measurable_pi_apply k).aemeasurable, (measurable_pi_apply 0).aemeasurable, by
    rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]⟩

lemma cdf_Us {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : Pu.real {ω | Us 0 ω ≤ s} = s := by
  have hm : Pu {ω | Us 0 ω ≤ s} = unif (Set.Iic s) := by
    rw [← Measure.infinitePi_map_eval (fun _ : ℕ => unif) 0,
      Measure.map_apply (measurable_pi_apply 0) measurableSet_Iic]
    rfl
  have hs : Set.Iic s ∩ Set.Icc 0 1 = Set.Icc 0 s := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    constructor
    · rintro ⟨a, b, _⟩; exact ⟨b, a⟩
    · rintro ⟨a, b⟩; exact ⟨b, a, b.trans h1⟩
  rw [measureReal_def, hm, Measure.restrict_apply measurableSet_Iic, hs, Real.volume_Icc,
    sub_zero, ENNReal.toReal_ofReal h0]

/-- Eq. (7): the CLT for the sample median of uniform observations. -/
theorem quantile_clt_iid_model (t : ℝ) :
    Tendsto (fun n : ℕ => Pu {ω | Real.sqrt n *
      (orderStat (fun i : Fin n => Us i ω) ⌊(n : ℝ) * (1 / 2)⌋₊ - 1 / 2) ≤ t}) atTop
      (𝓝 (gaussianReal 0 (1 / 2 * (1 - 1 / 2) / 1 ^ 2 : ℝ).toNNReal (Set.Iic t))) := by
  refine quantile_clt_iid (fun k => measurable_pi_apply k) indep_Us ident_Us (by norm_num)
    (by norm_num) (cdf_Us (by norm_num) (by norm_num)) ?_ one_pos t
  refine (hasDerivAt_id (1 / 2 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) < 1 by norm_num)] with s hs
  exact cdf_Us hs.1.le hs.2.le

/-- §4.2: coverage of the outer interval for the median of uniform observations. -/
theorem outerCI_coverage_iid_model :
    Tendsto (fun n : ℕ => Pu {ω | Covers (fun i : Fin n => Us i ω) (1 / 2)
      (2 * Real.sqrt (1 / 2 * (1 - 1 / 2)) / Real.sqrt n) (1 / 2)}) atTop
      (𝓝 (gaussianReal 0 1 (Set.Icc (-2) 2))) :=
  outerCI_coverage_iid (fun k => measurable_pi_apply k) indep_Us ident_Us (by norm_num)
    (by norm_num) (by norm_num) (cdf_Us (by norm_num) (by norm_num))

/-- §4.2, pre-adjustment: coverage for clusters of two equal uniform observations. -/
theorem outerCI_coverage_clustered_model :
    Tendsto (fun K : ℕ => Pu {ω | Covers (pooled (fun _ => 2) (fun i _ => Us i ω) K) (1 / 2)
      (2 * (1 / 2) / Real.sqrt K) (1 / 2)}) atTop
      (𝓝 (gaussianReal 0 1 (Set.Icc (-2) 2))) := by
  set S : ℕ → (ℕ → ℝ) → ℕ := fun i ω => if Us i ω ≤ 1 / 2 then 2 else 0 with hS
  have hm : MeasurableSet {ω : ℕ → ℝ | Us 0 ω ≤ 1 / 2} := measurable_pi_apply 0 measurableSet_Iic
  have hSm : ∀ i, Measurable (S i) := fun i =>
    Measurable.ite (measurable_pi_apply i measurableSet_Iic) measurable_const measurable_const
  have hSr : ∀ i ω, (S i ω : ℝ) = if Us i ω ≤ 1 / 2 then 2 else 0 := fun i ω => by
    simp only [hS]; split_ifs <;> simp
  have hg : Measurable fun x : ℝ => ((2 : ℝ), if x ≤ 1 / 2 then (2 : ℝ) else 0) :=
    measurable_const.prodMk (Measurable.ite measurableSet_Iic measurable_const measurable_const)
  have hS2 : MemLp (fun ω => (S 0 ω : ℝ)) 2 Pu :=
    MemLp.of_bound (measurable_from_top.comp (hSm 0)).aestronglyMeasurable 2
      (ae_of_all _ fun ω => by rw [hSr]; split_ifs <;> simp)
  have hES : ∫ ω, (S 0 ω : ℝ) ∂Pu = 1 := by
    have e : (fun ω => (S 0 ω : ℝ)) = fun ω => 2 * {ω | Us 0 ω ≤ 1 / 2}.indicator 1 ω := by
      funext ω; rw [hSr]; simp [Set.indicator_apply]
    rw [e, integral_const_mul, integral_indicator_one hm, cdf_Us (by norm_num) (by norm_num)]
    norm_num
  have hVS : Var[fun ω => (S 0 ω : ℝ); Pu] = 1 := by
    have e : (fun ω => (S 0 ω : ℝ)) ^ 2 = fun ω => 2 * (S 0 ω : ℝ) := by
      funext ω; simp only [Pi.pow_apply, hSr]; split_ifs <;> norm_num
    rw [variance_eq_sub hS2, e, integral_const_mul, hES]
    norm_num
  have hV2 : Var[fun _ : ℕ → ℝ => ((2 : ℕ) : ℝ); Pu] = 0 := by
    rw [← covariance_self aemeasurable_const, covariance_const_left]
  refine outerCI_coverage_clustered (N := fun _ _ => 2) (Y := fun i _ => Us i) (τ := 1 / 2)
    (τhat := fun _ _ => 1 / 2) S ?_ (fun _ => measurable_const) hSm (memLp_const _) hS2 ?_ ?_
    (by simp) (by rw [hES]; simp) (by norm_num) (by norm_num) ?_ (by norm_num) (by norm_num)
    (fun _ => aemeasurable_const)
    (tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (ae_of_all _ fun _ => tendsto_const_nhds))
  · intro i ω
    simp only [hS, clusterCount, countLE, card_filter, sum_const, card_univ, Fintype.card_fin]
    split_ifs <;> simp
  · simpa only [hSr, Nat.cast_ofNat, Function.comp_def] using
      indep_Us.comp (fun _ => _) fun _ => hg
  · intro i
    simpa only [hSr, Nat.cast_ofNat, Function.comp_def] using (ident_Us i).comp hg
  · rw [hVS, hV2, covariance_const_left]
    simp

/-! ### The two-level model -/

/-- Eq. (5) for `K = 3` clusters of `m = 2` units, with independent standard normal cluster means
and no within-cluster variance (the paper's first extreme case). -/
theorem donner_two_level_model :
    Var[fun ω : Fin 3 → ℝ => (∑ i, ∑ _j : Fin 2, ω i) / ((3 : ℕ) * (2 : ℕ));
        Measure.pi fun _ : Fin 3 => gaussianReal 0 1] =
      (0 + 1) / ((3 : ℕ) * (2 : ℕ)) * (1 + ((2 : ℕ) - 1) * (1 / (0 + 1))) := by
  have hmp : ∀ i : Fin 3, MeasurePreserving (Function.eval i)
      (Measure.pi fun _ : Fin 3 => gaussianReal 0 1) (gaussianReal 0 1) :=
    fun i => measurePreserving_eval _ i
  have hL : ∀ i : Fin 3, MemLp (fun ω : Fin 3 → ℝ => ω i) 2
      (Measure.pi fun _ : Fin 3 => gaussianReal 0 1) := fun i =>
    (memLp_id_gaussianReal 2).comp_measurePreserving (hmp i)
  have hs : ∀ i : Fin 3, StronglyMeasurable fun ω : Fin 3 → ℝ => ω i := fun i =>
    (measurable_pi_apply i).stronglyMeasurable
  refine donner_two_level (𝒢 := MeasurableSpace.pi) le_rfl (Y := fun i _ ω => ω i)
    (μc := fun i ω => ω i) (fun i _ => measurable_pi_apply i) (fun i _ => hL i)
    (fun i _ => ?_) (fun i _ => ?_) (fun i _ i' _ _ =>
      condIndepFun_of_measurable_left (measurable_pi_apply i) (measurable_pi_apply i'))
    (fun i i' h => (iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id).indepFun h)
    (fun i => ?_) (by norm_num)
  · rw [condExp_of_stronglyMeasurable le_rfl (hs i) ((hL i).integrable one_le_two)]
  · rw [condVar_of_stronglyMeasurable_eq_zero (hm := le_rfl) (hs i)
      ((hL i).integrable one_le_two)]
    rfl
  · have h := (hmp i).variance_fun_comp (f := id) aemeasurable_id
    simpa using h

end WitnessApplied
end DengKnoblichLu
end ExperimentLib
