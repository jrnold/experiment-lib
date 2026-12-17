/-
Satisfiability witnesses for Deng, Knoblich & Lu (2018) that apply each theorem to a concrete
model, with every hypothesis discharged.

The probabilistic results use i.i.d. pairs `(Xₖ, Yₖ) = F(ωₖ)` built from i.i.d. coordinates
`ωₖ ∈ Bool × Bool` under the infinite product of `δ_(true, true)`, with
`F(b) = (if b.1 then 2 else 1, if b.2 then 3 else 1)`. The pairs are bounded (so square
integrable), independent, identically distributed, and `X ≥ 1` (so `μx ≠ 0`). The limit laws
are matched by taking `Z = id` on the normal law with the stated variance. The algebraic results
are applied to small explicit inputs.
-/
module

public import ExperimentLib.Papers.DengKnoblichLu.Asymptotic
public import ExperimentLib.Papers.DengKnoblichLu.Cluster
public import ExperimentLib.Papers.DengKnoblichLu.Variance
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

end WitnessApplied
end DengKnoblichLu
end ExperimentLib
