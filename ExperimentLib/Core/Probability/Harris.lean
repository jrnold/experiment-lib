/-
Dependency for Leung (2022): the Harris (FKG) inequality for independent, non-uniform coins.

Mathlib only has the uniform (`p = 1/2`, counting-measure) Harris–Kleitman inequality
(`Mathlib/Combinatorics/SetFamily/HarrisKleitman.lean`). Here we prove it for the
cluster-randomization design `clusterDesign p` with an arbitrary per-cluster probability vector
`p : C → [0,1]` (so in particular for `ExperimentLib.design p`, which is
`clusterDesign (fun _ => p)`):

* `harris_design`: two coordinatewise-monotone `f g : (C → Bool) → ℝ` satisfy
  `E[f]·E[g] ≤ E[f·g]`; `cov_nonneg_of_monotone`, `cov_nonneg_of_antitone` are the covariance forms.
* `harris_design_antitone`, `cov_nonpos_of_monotone_antitone`: monotone vs. antitone gives the
  reverse inequality.
* `cov_allTreated_nonneg`, `cov_allControl_nonneg`, `cov_allTreated_allControl_nonpos`: the
  corollary used by Leung for the all-treated / all-control exposure indicators
  `∏_{c∈S} 1(z c)` and `∏_{c∈S} 1(¬ z c)` (definitionally `ExperimentLib.T1 S`,
  `ExperimentLib.T0 S`).

Proof: the design's mass `P(z) = ∏_c p_c^{z_c} (1 − p_c)^{1 − z_c}` satisfies
`P(z) P(z') = P(z ⊓ z') P(z ⊔ z')` (`clusterDesign_p_mul_p`), so Mathlib's FKG inequality
(`fkg`, `Mathlib/Combinatorics/SetFamily/FourFunctions.lean`) applies to the nonnegative monotone
shifts `f − f ⊥` and `g − g ⊥`.
-/
module

public import ExperimentLib.Statistics.DesignBased.Variance
public import Causalean.Experimentation.DesignBased.Designs.ClusterRandomization
import Mathlib.Combinatorics.SetFamily.FourFunctions

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib.Deps

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- The cluster design's probability mass is [log-modular](goal):
`P(z) P(z') = P(z ⊓ z') P(z ⊔ z')`, since in each coordinate
`{z c, z' c} = {z c ⊓ z' c, z c ⊔ z' c}`. -/ lemma clusterDesign_p_mul_p (p : C → ℝ) (hp0 : ∀ c, 0 ≤
p c) (hp1 : ∀ c, p c ≤ 1)
    (z z' : C → Bool) :
    (clusterDesign p hp0 hp1).p z * (clusterDesign p hp0 hp1).p z' =
      (clusterDesign p hp0 hp1).p (z ⊓ z') * (clusterDesign p hp0 hp1).p (z ⊔ z') := by
  simp only [clusterDesign, bernoulliDesign, prodDesign_p, coinDesign, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun c _ => ?_
  simp only [Pi.inf_apply, Pi.sup_apply]
  cases z c <;> cases z' c <;> simp [mul_comm]

/-! ### Harris inequality -/

/-- **Harris (FKG) inequality for independent coins.** Under the cluster-randomization design
with [cluster-specific treatment probabilities in `[0,1]`](hyp:p,hp0,hp1), [two functions of the
assignment that are both monotone for the pointwise order `false ≤ true`](hyp:hf,hg) are
[positively correlated in the sense `E[f]·E[g] ≤ E[f·g]`](goal). -/
theorem harris_design (p : C → ℝ) (hp0 : ∀ c, 0 ≤ p c) (hp1 : ∀ c, p c ≤ 1)
    {f g : (C → Bool) → ℝ} (hf : Monotone f) (hg : Monotone g) :
    (clusterDesign p hp0 hp1).E f * (clusterDesign p hp0 hp1).E g ≤
      (clusterDesign p hp0 hp1).E (fun z => f z * g z) := by
  set D := clusterDesign p hp0 hp1
  -- FKG for `f − f ⊥ ≥ 0` and `g − g ⊥ ≥ 0`
  have h := fkg (μ := D.p) (f := fun z => f z - f ⊥) (g := fun z => g z - g ⊥) D.p_nonneg
    (fun z => sub_nonneg.mpr (hf bot_le)) (fun z => sub_nonneg.mpr (hg bot_le))
    (fun _ _ h => sub_le_sub_right (hf h) _) (fun _ _ h => sub_le_sub_right (hg h) _)
    (fun z z' => (clusterDesign_p_mul_p p hp0 hp1 z z').le)
  beta_reduce at h
  have e : ∀ (X : (C → Bool) → ℝ) (c : ℝ), ∑ z, D.p z * (X z - c) = D.E X - c := fun X c => by
    simp only [FiniteDesign.E, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, D.p_sum, one_mul]
  have e2 : ∑ z, D.p z * ((f z - f ⊥) * (g z - g ⊥)) =
      D.E (fun z => f z * g z) - g ⊥ * D.E f - f ⊥ * D.E g + f ⊥ * g ⊥ := by
    have hz : ∀ z, D.p z * ((f z - f ⊥) * (g z - g ⊥)) = D.p z * (f z * g z)
        - g ⊥ * (D.p z * f z) - f ⊥ * (D.p z * g z) + f ⊥ * g ⊥ * D.p z := fun z => by ring
    simp only [hz, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, D.p_sum,
      mul_one, FiniteDesign.E]
  rw [e f (f ⊥), e g (g ⊥), e2, D.p_sum, one_mul] at h
  nlinarith [h]

/-- Covariance form of `harris_design`: [two monotone functions](hyp:hf,hg) of independent
cluster coins have [nonnegative covariance](goal). -/
theorem cov_nonneg_of_monotone (p : C → ℝ) (hp0 : ∀ c, 0 ≤ p c) (hp1 : ∀ c, p c ≤ 1)
    {f g : (C → Bool) → ℝ} (hf : Monotone f) (hg : Monotone g) :
    0 ≤ (clusterDesign p hp0 hp1).Cov f g := by
  rw [FiniteDesign.Cov_eq]
  linarith [harris_design p hp0 hp1 hf hg]

/-- [Two antitone functions](hyp:hf,hg) of independent cluster coins have [nonnegative
covariance](goal). -/
theorem cov_nonneg_of_antitone (p : C → ℝ) (hp0 : ∀ c, 0 ≤ p c) (hp1 : ∀ c, p c ≤ 1)
    {f g : (C → Bool) → ℝ} (hf : Antitone f) (hg : Antitone g) :
    0 ≤ (clusterDesign p hp0 hp1).Cov f g := by
  have h := harris_design p hp0 hp1 (f := fun z => -f z) (g := fun z => -g z)
    (fun _ _ h => neg_le_neg (hf h)) (fun _ _ h => neg_le_neg (hg h))
  rw [FiniteDesign.E_neg, FiniteDesign.E_neg] at h
  simp only [neg_mul_neg] at h
  rw [FiniteDesign.Cov_eq]
  linarith

/-- **Harris inequality, opposite directions.** A [monotone](hyp:hf) and an [antitone](hyp:hg)
function of independent cluster coins satisfy [`E[f·g] ≤ E[f]·E[g]`](goal). -/
theorem harris_design_antitone (p : C → ℝ) (hp0 : ∀ c, 0 ≤ p c) (hp1 : ∀ c, p c ≤ 1)
    {f g : (C → Bool) → ℝ} (hf : Monotone f) (hg : Antitone g) :
    (clusterDesign p hp0 hp1).E (fun z => f z * g z) ≤
      (clusterDesign p hp0 hp1).E f * (clusterDesign p hp0 hp1).E g := by
  have h := harris_design p hp0 hp1 (f := f) (g := fun z => -g z) hf
    (fun _ _ h => neg_le_neg (hg h))
  rw [FiniteDesign.E_neg] at h
  have h2 : (clusterDesign p hp0 hp1).E (fun z => f z * -g z) =
      -(clusterDesign p hp0 hp1).E (fun z => f z * g z) := by
    rw [← FiniteDesign.E_neg]
    exact FiniteDesign.E_congr _ (fun z => by ring)
  rw [h2] at h
  linarith

/-- Covariance form of `harris_design_antitone`: a [monotone](hyp:hf) and an
[antitone](hyp:hg) function of independent cluster coins have [nonpositive covariance](goal). -/
theorem cov_nonpos_of_monotone_antitone (p : C → ℝ) (hp0 : ∀ c, 0 ≤ p c) (hp1 : ∀ c, p c ≤ 1)
    {f g : (C → Bool) → ℝ} (hf : Monotone f) (hg : Antitone g) :
    (clusterDesign p hp0 hp1).Cov f g ≤ 0 := by
  rw [FiniteDesign.Cov_eq]
  linarith [harris_design_antitone p hp0 hp1 hf hg]

/-! ### Neighborhood exposure indicators -/

omit [Fintype C] [DecidableEq C] in
/-- For [a set of clusters](hyp:S), [the all-treated indicator `∏_{c∈S} 1(z c)`](goal) is
monotone in the assignment. -/
lemma monotone_allTreated (S : Finset C) :
    Monotone (fun z : C → Bool => ∏ c ∈ S, (if z c then (1 : ℝ) else 0)) := by
  intro z z' h
  refine Finset.prod_le_prod₀ (fun c _ => by split_ifs <;> norm_num) (fun c _ => ?_)
  have hc : z c ≤ z' c := h c
  cases hz : z c <;> cases hz' : z' c <;> rw [hz, hz'] at hc <;>
    first | exact absurd hc (by decide) | simp

omit [Fintype C] [DecidableEq C] in
/-- For [a set of clusters](hyp:S), [the all-control indicator `∏_{c∈S} 1(¬ z c)`](goal) is
antitone in the assignment. -/
lemma antitone_allControl (S : Finset C) :
    Antitone (fun z : C → Bool => ∏ c ∈ S, (if z c then (0 : ℝ) else 1)) := by
  intro z z' h
  refine Finset.prod_le_prod₀ (fun c _ => by split_ifs <;> norm_num) (fun c _ => ?_)
  have hc : z c ≤ z' c := h c
  cases hz : z c <;> cases hz' : z' c <;> rw [hz, hz'] at hc <;>
    first | exact absurd hc (by decide) | simp

/-- For [two sets of clusters](hyp:S,T), [the all-treated indicators of `S` and `T` have
nonnegative covariance](goal) under independent cluster coins. The indicators are written out
so that this applies verbatim to `ExperimentLib.T1 S` and `ExperimentLib.T1 T`. -/
theorem cov_allTreated_nonneg (p : C → ℝ) (hp0 : ∀ c, 0 ≤ p c) (hp1 : ∀ c, p c ≤ 1)
    (S T : Finset C) :
    0 ≤ (clusterDesign p hp0 hp1).Cov
      (fun z => ∏ c ∈ S, (if z c then (1 : ℝ) else 0))
      (fun z => ∏ c ∈ T, (if z c then (1 : ℝ) else 0)) :=
  cov_nonneg_of_monotone p hp0 hp1 (monotone_allTreated S) (monotone_allTreated T)

/-- For [two sets of clusters](hyp:S,T), [the all-control indicators of `S` and `T` have
nonnegative covariance](goal) under independent cluster coins. -/
theorem cov_allControl_nonneg (p : C → ℝ) (hp0 : ∀ c, 0 ≤ p c) (hp1 : ∀ c, p c ≤ 1)
    (S T : Finset C) :
    0 ≤ (clusterDesign p hp0 hp1).Cov
      (fun z => ∏ c ∈ S, (if z c then (0 : ℝ) else 1))
      (fun z => ∏ c ∈ T, (if z c then (0 : ℝ) else 1)) :=
  cov_nonneg_of_antitone p hp0 hp1 (antitone_allControl S) (antitone_allControl T)

/-- For [two sets of clusters](hyp:S,T), [the all-treated indicator of `S` and the all-control
indicator of `T` have nonpositive covariance](goal) under independent cluster coins. -/
theorem cov_allTreated_allControl_nonpos (p : C → ℝ) (hp0 : ∀ c, 0 ≤ p c)
    (hp1 : ∀ c, p c ≤ 1) (S T : Finset C) :
    (clusterDesign p hp0 hp1).Cov
      (fun z => ∏ c ∈ S, (if z c then (1 : ℝ) else 0))
      (fun z => ∏ c ∈ T, (if z c then (0 : ℝ) else 1)) ≤ 0 :=
  cov_nonpos_of_monotone_antitone p hp0 hp1 (monotone_allTreated S) (antitone_allControl T)

end ExperimentLib.Deps
