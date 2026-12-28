/-
Ogburn et al., §3.3, TMLE steps 3–5: the logistic fluctuation.

The fluctuation `logit m_ε = logit m' + ε` is an intercept shift fitted by logistic likelihood with
weights `Hᵢ`. The score `tmleScore H Y l ε = ∑ Hᵢ (Yᵢ − σ(lᵢ + ε))` is continuous and strictly
decreasing, so it has exactly one root when the weighted outcomes are not degenerate
(`tmle_exists_unique`; the
hypotheses are sufficient, and without them the root is at `±∞`). The root maximizes the
likelihood (`tmle_isMax`), the updated regression solves the influence-function equation
(`tmle_solves_eif`) and a second fluctuation returns a zero update (`tmle_one_step`).
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

open scoped BigOperators
open Finset

namespace ExperimentLib
namespace Ogburn

/-! ### The TMLE (§3.3, steps 1–5) -/

section TMLE

open Filter Topology

variable {ι : Type*} [Fintype ι] (H Y l : ι → ℝ)

/-- The [score of the weighted intercept-only logistic fluctuation](goal) (step 3), for
[weights `Hᵢ`](hyp:H), [outcomes `Yᵢ`](hyp:Y) and [offsets `lᵢ = logit Ŷᵢ`](hyp:l):
`S(ε) = ∑ᵢ Hᵢ (Yᵢ − expit(lᵢ + ε))`. -/
noncomputable def tmleScore (ε : ℝ) : ℝ := ∑ i, H i * (Y i - Real.sigmoid (l i + ε))

/-- The [weighted logistic log-likelihood of the fluctuation](goal),
`L(ε) = ∑ᵢ Hᵢ [Yᵢ (lᵢ + ε) − log(1 + e^{lᵢ + ε})]`, which is
`∑ᵢ Hᵢ [Yᵢ log Ŷᵢ(ε) + (1 − Yᵢ) log(1 − Ŷᵢ(ε))]`. -/
noncomputable def tmleLogLikelihood (ε : ℝ) : ℝ :=
  ∑ i, H i * (Y i * (l i + ε) - Real.log (1 + Real.exp (l i + ε)))

lemma sigmoid_eq_exp_div (x : ℝ) : Real.sigmoid x = Real.exp x / (1 + Real.exp x) := by
  rw [Real.sigmoid_def, Real.exp_neg]
  have := Real.exp_pos x
  field_simp
  ring

/-- [The log-likelihood has derivative the score](goal): `L'(ε) = S(ε)`. -/
lemma hasDerivAt_tmleLogLikelihood (ε : ℝ) : HasDerivAt (tmleLogLikelihood H Y l)
    (tmleScore H Y l ε) ε := by
  unfold tmleLogLikelihood tmleScore
  apply HasDerivAt.fun_sum
  intro i _
  have hlin0 : HasDerivAt (fun e : ℝ => l i + e) 1 ε := by
    simpa using (hasDerivAt_id ε).const_add (l i)
  have hexp : HasDerivAt (fun e => Real.exp (l i + e)) (Real.exp (l i + ε)) ε := by
    simpa using hlin0.exp
  have hlog : HasDerivAt (fun e => Real.log (1 + Real.exp (l i + e)))
      (Real.exp (l i + ε) / (1 + Real.exp (l i + ε))) ε :=
    HasDerivAt.log (hexp.const_add 1) (by positivity)
  have hlin : HasDerivAt (fun e => Y i * (l i + e)) (Y i) ε := by
    simpa using ((hasDerivAt_id ε).const_add (l i)).const_mul (Y i)
  rw [sigmoid_eq_exp_div]
  exact ((hlin.sub hlog).const_mul (H i))

/-- [The score is continuous](goal). -/
lemma continuous_tmleScore : Continuous (tmleScore H Y l) := by
  unfold tmleScore
  fun_prop

/-- With [nonnegative weights](hyp:hH) [one of them positive](hyp:hpos), [the score is strictly
decreasing](goal). -/
lemma tmleScore_strictAnti (hH : ∀ i, 0 ≤ H i) (hpos : ∃ i, 0 < H i) :
    StrictAnti (tmleScore H Y l) := by
  intro a b hab
  unfold tmleScore
  obtain ⟨j, hj⟩ := hpos
  refine Finset.sum_lt_sum (fun i _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
  · exact mul_le_mul_of_nonneg_left
      (by linarith [Real.sigmoid_le (show l i + a ≤ l i + b by linarith)]) (hH i)
  · exact mul_lt_mul_of_pos_left
      (by linarith [Real.sigmoid_lt (show l j + a < l j + b by linarith)]) hj

lemma tendsto_tmleScore_atBot :
    Tendsto (tmleScore H Y l) atBot (𝓝 (∑ i, H i * Y i)) := by
  unfold tmleScore
  refine tendsto_finsetSum _ fun i _ => ?_
  have hs : Tendsto (fun ε => Real.sigmoid (l i + ε)) atBot (𝓝 0) :=
    Real.tendsto_sigmoid_atBot.comp (tendsto_atBot_add_const_left _ (l i) tendsto_id)
  simpa using (hs.const_sub (Y i)).const_mul (H i)

lemma tendsto_tmleScore_atTop :
    Tendsto (tmleScore H Y l) atTop (𝓝 (∑ i, H i * (Y i - 1))) := by
  unfold tmleScore
  refine tendsto_finsetSum _ fun i _ => ?_
  have hs : Tendsto (fun ε => Real.sigmoid (l i + ε)) atTop (𝓝 1) :=
    Real.tendsto_sigmoid_atTop.comp (tendsto_atTop_add_const_left _ (l i) tendsto_id)
  exact (hs.const_sub (Y i)).const_mul (H i)

/-- **The targeting step has a unique finite solution.** With [nonnegative weights](hyp:hH),
[`∑ Hᵢ Yᵢ > 0`](hyp:h0) and [`∑ Hᵢ (1 − Yᵢ) > 0`](hyp:h1) (the weighted outcomes are not all
`0` or all `1`), [the score equation `S(ε) = 0` has exactly one root](goal). Without these
conditions the weighted MLE of `ε` is `±∞`. -/
theorem tmle_exists_unique (hH : ∀ i, 0 ≤ H i) (h0 : 0 < ∑ i, H i * Y i)
    (h1 : 0 < ∑ i, H i * (1 - Y i)) : ∃! ε, tmleScore H Y l ε = 0 := by
  have hpos : ∃ i, 0 < H i := by
    by_contra hne
    push Not at hne
    have : ∑ i, H i * Y i = 0 := Finset.sum_eq_zero fun i _ => by
      rw [le_antisymm (hne i) (hH i), zero_mul]
    linarith
  have hlo : ∀ᶠ ε in atBot, 0 < tmleScore H Y l ε :=
    (tendsto_tmleScore_atBot H Y l).eventually (lt_mem_nhds h0)
  have h1' : ∑ i, H i * (Y i - 1) < 0 := by
    have : ∑ i, H i * (Y i - 1) = -∑ i, H i * (1 - Y i) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    linarith
  have hhi : ∀ᶠ ε in atTop, tmleScore H Y l ε < 0 :=
    (tendsto_tmleScore_atTop H Y l).eventually (gt_mem_nhds h1')
  obtain ⟨a, ha⟩ := hlo.exists
  obtain ⟨b, hb⟩ := hhi.exists
  obtain ⟨ε, hε⟩ := intermediate_value_univ b a (continuous_tmleScore H Y l)
    ⟨hb.le, ha.le⟩
  refine ⟨ε, hε, fun ε' hε' => ?_⟩
  exact (tmleScore_strictAnti H Y l hH hpos).injective (hε'.trans hε.symm)

/-- **The root is the weighted MLE.** With [nonnegative weights, one positive](hyp:hH,hpos), [a
root `ε̂` of the score](hyp:hε) is [the unique maximizer of the weighted log-likelihood](goal). -/
theorem tmle_isMax (hH : ∀ i, 0 ≤ H i) (hpos : ∃ i, 0 < H i) {ε₀ : ℝ}
    (hε : tmleScore H Y l ε₀ = 0) (ε : ℝ) (hne : ε ≠ ε₀) :
    tmleLogLikelihood H Y l ε < tmleLogLikelihood H Y l ε₀ := by
  have hanti := tmleScore_strictAnti H Y l hH hpos
  have hcont : Continuous (tmleLogLikelihood H Y l) :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_tmleLogLikelihood H Y l x).continuousAt
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmono : StrictMonoOn (tmleLogLikelihood H Y l) (Set.Iic ε₀) := by
      refine strictMonoOn_of_deriv_pos (convex_Iic ε₀) hcont.continuousOn fun x hx => ?_
      rw [interior_Iic] at hx
      rw [(hasDerivAt_tmleLogLikelihood H Y l x).deriv, ← hε]
      exact hanti hx
    exact hmono (Set.mem_Iic.mpr hlt.le) (Set.mem_Iic.mpr le_rfl) hlt
  · have hmono : StrictAntiOn (tmleLogLikelihood H Y l) (Set.Ici ε₀) := by
      refine strictAntiOn_of_deriv_neg (convex_Ici ε₀) hcont.continuousOn fun x hx => ?_
      rw [interior_Ici] at hx
      rw [(hasDerivAt_tmleLogLikelihood H Y l x).deriv, ← hε]
      exact hanti hx
    exact hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hgt.le) hgt

/-- The [TMLE](goal) (step 5): `ψ̂ = (1/n) ∑ᵢ expit(l*ᵢ + ε)` for [counterfactual offsets
`l*ᵢ = logit m̂(V*ᵢ, Wᵢ)`](hyp:ls). -/
noncomputable def tmlePsi (ls : ι → ℝ) (ε : ℝ) : ℝ :=
  (1 / (Fintype.card ι : ℝ)) * ∑ i, Real.sigmoid (ls i + ε)

/-- **The TMLE solves the influence-function estimating equation.** At [a root `ε̂` of the
score](hyp:hε), [the plug-in estimating function `(1/n) ∑ᵢ [m̃(V*ᵢ, Wᵢ) − ψ̂ + Hᵢ(Yᵢ −
m̃(Vᵢ, Wᵢ))]` is exactly zero](goal), with `m̃` the updated fit and `ψ̂` the TMLE. -/
theorem tmle_solves_eif (ls : ι → ℝ) {ε : ℝ} (hε : tmleScore H Y l ε = 0) :
    (1 / (Fintype.card ι : ℝ)) * ∑ i, (Real.sigmoid (ls i + ε) - tmlePsi ls ε
      + H i * (Y i - Real.sigmoid (l i + ε))) = 0 := by
  unfold tmleScore at hε
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hε, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, add_zero]
  unfold tmlePsi
  rcases eq_or_ne (Fintype.card ι : ℝ) 0 with hn | hn
  · rw [hn]; simp
  · field_simp; ring

/-- **One targeting step suffices.** After [updating the offsets by a root `ε̂`](hyp:hε) (the
weights depend only on `h`, not on the fit), [the second fluctuation's score vanishes exactly at
`δ = 0`](goal), under [nonnegative weights, one positive](hyp:hH,hpos). -/
theorem tmle_one_step (hH : ∀ i, 0 ≤ H i) (hpos : ∃ i, 0 < H i) {ε : ℝ}
    (hε : tmleScore H Y l ε = 0) (δ : ℝ) :
    tmleScore H Y (fun i => l i + ε) δ = 0 ↔ δ = 0 := by
  have hshift : tmleScore H Y (fun i => l i + ε) δ = tmleScore H Y l (ε + δ) := by
    unfold tmleScore
    exact Finset.sum_congr rfl fun i _ => by rw [add_assoc]
  rw [hshift]
  constructor
  · intro h
    have := (tmleScore_strictAnti H Y l hH hpos).injective (h.trans hε.symm)
    linarith
  · rintro rfl; rw [add_zero]; exact hε

end TMLE

end Ogburn
end ExperimentLib
