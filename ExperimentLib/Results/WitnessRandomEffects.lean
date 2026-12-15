/-
Vacuity sweep (M4, M11): the random-effects hypotheses of `E_var_tauHat_centered` and
`E_var_snipeHat_re` have a model in which both variance components are positive. See
`docs/notes/vacuity-sweep.md`.

The noise space has one fair coin per cluster and one per unit (`design (C := C ⊕ U) (1/2)`).
Cluster effects and unit effects are the Rademacher signs `±1` of these coins, so they have mean
zero, variance one, and are uncorrelated with each other and across clusters
(`σu² = σe² = 1`). A zero model would satisfy `RandomEffects` but not `0 < σu² + σe²`, so the two
hypotheses are checked together.

* `re_model`, `re_uncorr`: the `RandomEffects` structure and the across-cluster condition.
* `E_var_tauHat_centered_witness`: M4's `clustersel` formula on this model (`m₁ = m₀ = 0`).
* `E_var_snipeHat_re_witness`: M11's formula on this model (`σ² = 2`, `ρ = 1/2`).
-/
module

public import ExperimentLib.Results.SnipeVariance
@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib.Witness.RandomEffects

variable {U C K : Type*} [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C]
  [Fintype K] [DecidableEq K]

/-- The [fair-coin design](goal) on [a finite set of coins](hyp:K). -/
noncomputable abbrev coins (K : Type*) [Fintype K] [DecidableEq K] : FiniteDesign (K → Bool) :=
  design (C := K) (1 / 2) (by norm_num) (by norm_num)

/-- The [Rademacher sign](goal) `±1` of [coin `k`](hyp:k). -/
def rad (k : K) (ω : K → Bool) : ℝ := 2 * treatInd k ω - 1

lemma E_rad (k : K) : (coins K).E (rad k) = 0 := by
  unfold rad
  rw [FiniteDesign.E_sub, FiniteDesign.E_const_mul,
    E_treatInd_design (1 / 2) (by norm_num) (by norm_num), FiniteDesign.E_const]
  norm_num

lemma E_rad_mul (a b : K) :
    (coins K).E (fun ω => rad a ω * rad b ω) = if a = b then 1 else 0 := by
  have e : (fun ω => rad a ω * rad b ω) = fun ω =>
      4 * (treatInd a ω * treatInd b ω) - 2 * treatInd a ω - 2 * treatInd b ω + 1 := by
    funext ω; unfold rad; ring
  rw [e, FiniteDesign.E_add, FiniteDesign.E_sub, FiniteDesign.E_sub, FiniteDesign.E_const_mul,
    FiniteDesign.E_const_mul, FiniteDesign.E_const_mul,
    E_treatInd_pair_design (1 / 2) (by norm_num) (by norm_num),
    E_treatInd_design (1 / 2) (by norm_num) (by norm_num),
    E_treatInd_design (1 / 2) (by norm_num) (by norm_num), FiniteDesign.E_const]
  split_ifs <;> norm_num

/-- [Cluster effects](goal): the sign of [cluster `c`](hyp:c)'s coin. -/
def uRE (c : C) (ω : C ⊕ U → Bool) : ℝ := rad (Sum.inl c) ω

/-- [Unit effects](goal): the sign of [unit `i`](hyp:i)'s coin. -/
def eRE (i : U) (ω : C ⊕ U → Bool) : ℝ := rad (Sum.inr i) ω

/-- The [random-effects model](goal) with `σu² = σe² = 1`. -/
lemma re_model : RandomEffects (coins (C ⊕ U)) (uRE (U := U)) (eRE (C := C)) 1 1 where
  u_mean _ := E_rad _
  e_mean _ := E_rad _
  u_cov c := by simp only [uRE]; rw [E_rad_mul]; simp
  e_cov i j := by simp only [eRE]; rw [E_rad_mul]; simp
  ue_cov c i := by simp only [uRE, eRE]; rw [E_rad_mul]; simp

/-- Cluster effects are [uncorrelated across clusters](goal). -/
lemma re_uncorr (c g : C) (hcg : c ≠ g) :
    (coins (C ⊕ U)).E (fun ω => uRE (U := U) c ω * uRE g ω) = 0 := by
  simp only [uRE]; rw [E_rad_mul]; simp [hcg]

/-- **`E_var_tauHat_centered` is not vacuous.** On the coin model (`σu² = σe² = 1`, so
`0 < σu² + σe²`) with centered levels `m₁ = m₀ = 0`, any [nonempty population](hyp:hU), any
[clustering](hyp:clus) and any [`p ∈ (0, 1)`](hyp:hp0,hp1), the expected variance is
`clustersel`'s formula with `σ² = 2` and `ρ = 1/2`. -/
theorem E_var_tauHat_centered_witness (clus : U → C) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (hU : 0 < Fintype.card U) :
    (coins (C ⊕ U)).E (fun ω => (design (C := C) p hp0.le hp1.le).Var
        (tauHat p clus (noInterference (reOutcome clus 0 uRE eRE ω)
          (reOutcome clus 0 uRE eRE ω))))
      = (1 + 1) / ((Fintype.card U : ℝ) * (p * (1 - p))) *
          (1 + 1 / (1 + 1) *
            ((∑ c, (clusterSize clus c : ℝ) ^ 2) / (Fintype.card U : ℝ) - 1)) :=
  E_var_tauHat_centered clus (coins (C ⊕ U)) uRE eRE 1 1 0 0 p hp0 hp1 re_model
    (by norm_num) hU (by ring)

/-- **`E_var_snipeHat_re` is not vacuous.** On the coin model, with `σ² = 2` and `ρ = 1/2`
(`σu² = ρσ²`, `σe² = (1 − ρ)σ²`), level [m](hyp:m), any [analysis graph](hyp:G), any
[clustering](hyp:clus) and any [nonempty population](hyp:hU). -/
theorem E_var_snipeHat_re_witness (G : Graph U) (clus : U → C) (p : ℝ) (hp0 : 0 < p)
    (hp1 : p < 1) (m : ℝ) (hU : 0 < Fintype.card U) :
    (coins (C ⊕ U)).E (fun ω => (design (C := C) p hp0.le hp1.le).Var
        (snipeHat p G clus (noInterference (reOutcome clus m uRE eRE ω)
          (reOutcome clus m uRE eRE ω))))
      = 2 / ((Fintype.card U : ℝ) * (p * (1 - p))) *
          ((1 - 1 / 2) * snipeM1 G clus + 1 / 2 * snipeM2 G clus)
        + m ^ 2 * (∑ c, ((seenBy G clus c).card : ℝ) ^ 2)
          / ((Fintype.card U : ℝ) ^ 2 * (p * (1 - p))) :=
  E_var_snipeHat_re p hp0 hp1 G clus (coins (C ⊕ U)) uRE eRE 2 (1 / 2) 1 1 m re_model
    re_uncorr (by norm_num) (by norm_num) hU

end ExperimentLib.Witness.RandomEffects
