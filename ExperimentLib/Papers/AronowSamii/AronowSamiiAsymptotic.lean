/-
M41a: the asymptotic results of Aronow & Samii (2017), "Estimating average causal effects under
general interference", arXiv:1305.6156, that M16 left out (Proposition 3.1 and §7). Checked
against the paper in `docs/notes/aronow-samii-proof-check.md`.

* **Proposition 3.1** (simulated exposure probabilities). `slln_draws` is the strong law for
  pairwise independent draws with the design's law (Mathlib's `strong_law_ae_real`);
  `tendsto_smoothed` handles A&S's `(X + 1)/(R + 1)`. `ae_tendsto_simSame_and_simCross`: almost
  surely, for all exposures and units, the smoothed estimate `simSame` of `πᵢⱼ(d_k)` and the
  estimate `simCross` of `πᵢⱼ(d_k, d_l)` converge; `ae_tendsto_simSame_diag` is the diagonal
  `(#{r : Dᵢ = d} + 1)/(R + 1) → πᵢ(d)`. `ae_tendsto_simSame_and_simCross_infinitePi` instantiates
  it on `D^ℕ` (`Measure.infinitePi`), so the hypotheses are satisfiable. The paper's proof says
  "without replacement"; the draws must be independent (with replacement).
* **§7.2, the Hájek estimator**, under Conditions 3 and 4 along a sequence of `Experiment`s:
  `hajekMean_consistent` and `hajekEffect_consistent` (via `μ̂_H = (ŷᵀ/N)/(Ŵ/N)`,
  `hajekMean_eq_div`, and Causalean's Slutsky ratio step); `Var_htWeight_tendsto_zero`
  (`Var(Ŵ/N) → 0`), `Var_hajekMean_tendsto_zero` (bounded convergence,
  `tendsto_mse_of_tendstoInProb`), and `hajek_bias_ratio_tendsto_zero`
  (`|bias|/sd(μ̂_H) ≤ sd(Ŵ/N) → 0`, the paper's Hartley–Ross argument). The paper asserts
  these without proof.
* **§7.1, the regression estimator** `regTotal` (eq. (14)) for the working model
  `g(xᵢ, ξ) = ξ xᵢ` with an estimated coefficient `ξ̂`. `regTotal_sub_diffTotal`: the gap to the
  fixed-`ξ*` difference estimator is exactly `(ξ̂ − ξ*)(xᵀ − x̂ᵀ)`. Under a bounded dependency
  degree `∑ᵢ ∑ⱼ gᵢⱼ ≤ K N` (stronger than Condition 4; `hdep_of_hdeg`),
  `boundedInProb_sqrt_htMean` gives `√N (x̄ − x̂̄) = O_p(1)`, so `regTotal_asymp_equiv`:
  `ξ̂ → ξ*` in probability implies `√N (ŷ_R − ŷ_G)/N → 0`. `regTotal_consistent`:
  `ŷ_R/N → μ`. `card_mul_hajekMean_eq_regTotal`: the Hájek estimator is the regression
  estimator on an intercept with `ξ̂ = μ̂_H`, so `hajek_linearization` follows:
  `√N (μ̂_H − μ − ū) → 0`, `ū` the HT mean of the residuals `yᵢ − μ`.
* **§7, the linearized variance estimators.** `htVarEstA = V̂ + Â₂` (the §5 estimator with the
  Young correction) is a quadratic form in the observed outcomes (`qform`, `htVarEst_eq_qform`,
  `htA2_eq_qform`), so `htVarEstA_shift`: `V̂_A(u − δx) = (1 + δ)V̂_A(u) − δV̂_A(u + x) +
  (δ + δ²)V̂_A(x)`. With `abs_htVarEstA_le` (`|V̂_A(w)| = O(N)` when the inverse joint
  probabilities are bounded), `linearized_varEst_equiv`: substituting the estimated residuals
  `yᵢ − ξ̂ xᵢ` for `yᵢ − ξ* xᵢ` changes `V̂_A/N` by `o_p(1)`; `hajek_linearized_varEst` is the
  Hájek case (`yᵢ − μ̂_H` for `yᵢ − μ`). The fixed-residual estimator is conservative, not
  consistent (`E_resid_varEst_ge`), so the paper's "consistent" holds only in the sense of
  asymptotic equivalence to a conservative estimator.
* **Witness.** Along M16's coin experiments (independent fair coins, `yᵢ(d) = 1[d]`; `c₁ = 1`,
  `c₂ = 2`, `c₃ = 4`, `K = 1`): `hajekEffect_consistent_witness`,
  `hajek_linearization_witness` (which also discharges `regTotal_asymp_equiv` with the random
  coefficient `ξ̂ = μ̂_H`), `regTotal_consistent_witness`, `hajek_linearized_varEst_witness`
  (which discharges `linearized_varEst_equiv`).
-/
module

public import ExperimentLib.Core.Exposure.ExposureHajek
public import ExperimentLib.Papers.AronowSamii.AronowSamii
public import ExperimentLib.Papers.AronowSamii.Witness
public import Causalean.Experimentation.DesignBased.InProb
public import Causalean.Stat.FiniteDesign.MeasureBridge
public import Mathlib.Probability.StrongLaw
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section

open scoped BigOperators Topology
open Finset Filter
open Causalean.Experimentation.DesignBased
open Causalean.Experimentation.ExposureMappingInterference

namespace ExperimentLib

/-! ### Proposition 3.1: simulated exposure probabilities -/

section Prop31

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'}

/-- **The strong law for replicate draws from a finite design.** Let [`W₀, W₁, …` be measurable
draws](hyp:W,hW) on a probability space, [pairwise independent](hyp:hindep) and [each with law
`D`](hyp:hlaw). Then for [any statistic `h`](hyp:h), [`(1/R) ∑_{r<R} h(W_r) → E_D h`
almost surely](goal). -/
theorem slln_draws (D : FiniteDesign Ω) (W : ℕ → Ω' → Ω) (hW : ∀ r, Measurable (W r))
    (hindep : Pairwise fun r s => IndepFun (W r) (W s) P)
    (hlaw : ∀ r, P.map (W r) = D.toMeasure) (h : Ω → ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun R : ℕ => (∑ r ∈ range R, h (W r ω)) / R) atTop (𝓝 (D.E h)) := by
  have hh : Measurable h := measurable_of_finite h
  have hint : Integrable (fun ω => h (W 0 ω)) P := by
    have : Integrable h (P.map (W 0)) := by
      rw [hlaw 0]; exact memLp_one_iff_integrable.1 (D.memLp_toMeasure h 1)
    exact this.comp_measurable (hW 0)
  have hident : ∀ r, IdentDistrib (fun ω => h (W r ω)) (fun ω => h (W 0 ω)) P P := by
    intro r
    have hW' : IdentDistrib (W r) (W 0) P P :=
      ⟨(hW r).aemeasurable, (hW 0).aemeasurable, by rw [hlaw r, hlaw 0]⟩
    exact hW'.comp hh
  have hind' : Pairwise (Function.onFun (fun X Y => IndepFun X Y P)
      fun r ω => h (W r ω)) := fun r s hrs => (hindep hrs).comp hh hh
  have hmean : ∫ ω, h (W 0 ω) ∂P = D.E h := by
    rw [← integral_map (hW 0).aemeasurable hh.aestronglyMeasurable, hlaw 0,
      D.integral_toMeasure]
  have := strong_law_ae_real (fun r ω => h (W r ω)) hint hind' hident
  simpa only [hmean] using this

/-- **Adding a constant to the count and one to the number of draws does not change the
limit.** If [`S_R/R → m`](hyp:h) with [`S₀ = 0`](hyp:h0), then
[`(S_R + c)/(R + 1) → m`](goal) for [any constant `c`](hyp:c). -/
lemma tendsto_smoothed {S : ℕ → ℝ} {m : ℝ} (c : ℝ) (h0 : S 0 = 0)
    (h : Tendsto (fun R : ℕ => S R / R) atTop (𝓝 m)) :
    Tendsto (fun R : ℕ => (S R + c) / ((R : ℝ) + 1)) atTop (𝓝 m) := by
  have key : ∀ R : ℕ, S R / R * ((R : ℝ) / (R + 1)) + c * (1 / ((R : ℝ) + 1))
      = (S R + c) / ((R : ℝ) + 1) := by
    intro R
    rcases Nat.eq_zero_or_pos R with rfl | hR
    · simp [h0]
    · have hR' : (R : ℝ) ≠ 0 := by positivity
      field_simp
  have hlim := (h.mul (tendsto_natCast_div_add_atTop (1 : ℝ))).add
    (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul c)
  rw [mul_one, mul_zero, add_zero] at hlim
  exact hlim.congr key

variable {ι Θ Δ : Type*} [DecidableEq ι] [DecidableEq Δ]

/-- The [smoothed simulation estimate](goal) of the joint exposure probability `πᵢⱼ(d)` from
[`R` replicate draws `W₀, …, W_{R−1}`](hyp:W,R): the number of draws in which both [units
`i`, `j`](hyp:i,j) have [exposure `d`](hyp:d), plus one on the diagonal, over `R + 1`. This is
entry `(i, j)` of A&S's `(Î_k Î_k' + ι_N)/(R + 1)` (§3). On the diagonal it is
`(#{r : D_i(W_r) = d} + 1)/(R + 1)`. -/
noncomputable def simSame (f : Ω → Θ → Δ) (θ : ι → Θ) (W : ℕ → Ω' → Ω) (d : Δ) (i j : ι)
    (R : ℕ) (ω : Ω') : ℝ :=
  ((∑ r ∈ range R, expoInd f θ i d (W r ω) * expoInd f θ j d (W r ω))
    + if i = j then 1 else 0) / ((R : ℝ) + 1)

/-- The [simulation estimate](goal) of the cross probability `πᵢⱼ(d_k, d_l)` from [`R` replicate
draws](hyp:W,R): the share of draws in which [unit `i`](hyp:i) has [exposure `d_k`](hyp:dk) and
[unit `j`](hyp:j) has [exposure `d_l`](hyp:dl), entry `(i, j)` of A&S's `Î_k Î_l'/R`. -/
noncomputable def simCross (f : Ω → Θ → Δ) (θ : ι → Θ) (W : ℕ → Ω' → Ω) (dk dl : Δ) (i j : ι)
    (R : ℕ) (ω : Ω') : ℝ :=
  (∑ r ∈ range R, expoInd f θ i dk (W r ω) * expoInd f θ j dl (W r ω)) / R

omit [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [DecidableEq ι] in
/-- The [diagonal joint probability is the marginal one](goal): `πᵢᵢ(d) = πᵢ(d)`. -/
lemma propPairSame_self (D : FiniteDesign Ω) (f : Ω → Θ → Δ) (θ : ι → Θ) (i : ι) (d : Δ) :
    propPairSame D f θ i i d = prop D f θ i d := by
  unfold propPairSame prop FiniteDesign.Pr
  exact D.E_congr fun z => by unfold expoInd FiniteDesign.ind; split_ifs <;> norm_num

/-- **Proposition 3.1.** Let [`W₀, W₁, …` be measurable draws](hyp:W,hW) of the assignment,
[pairwise independent](hyp:hindep), [each with the design's law](hyp:hlaw), for [a design and
exposure mapping](hyp:D,f,θ) with [countably many exposures](hyp:inst). Then
[almost surely, for all exposures `d_k, d_l` and units `i, j`, the smoothed estimate of
`πᵢⱼ(d_k)` and the plain estimate of `πᵢⱼ(d_k, d_l)` converge as `R → ∞`](goal).

The paper's proof says the draws are made "without replacement"; the strong law needs them
independent, that is, with replacement (`docs/notes/aronow-samii-proof-check.md`). Pairwise
independence is enough (Etemadi). -/
theorem ae_tendsto_simSame_and_simCross [Countable ι] [Countable Δ] (D : FiniteDesign Ω)
    (f : Ω → Θ → Δ) (θ : ι → Θ) (W : ℕ → Ω' → Ω) (hW : ∀ r, Measurable (W r))
    (hindep : Pairwise fun r s => IndepFun (W r) (W s) P)
    (hlaw : ∀ r, P.map (W r) = D.toMeasure) :
    ∀ᵐ ω ∂P, ∀ (dk dl : Δ) (i j : ι),
      Tendsto (fun R => simSame f θ W dk i j R ω) atTop (𝓝 (propPairSame D f θ i j dk)) ∧
      Tendsto (fun R => simCross f θ W dk dl i j R ω) atTop
        (𝓝 (propPairCross D f θ i j dk dl)) := by
  have hS : ∀ dk i j, ∀ᵐ ω ∂P,
      Tendsto (fun R => simSame f θ W dk i j R ω) atTop (𝓝 (propPairSame D f θ i j dk)) := by
    intro dk i j
    filter_upwards [slln_draws D W hW hindep hlaw
      (fun z => expoInd f θ i dk z * expoInd f θ j dk z)] with ω hω
    exact tendsto_smoothed _ (by simp) hω
  have hC : ∀ dk dl i j, ∀ᵐ ω ∂P,
      Tendsto (fun R => simCross f θ W dk dl i j R ω) atTop
        (𝓝 (propPairCross D f θ i j dk dl)) := fun dk dl i j =>
    slln_draws D W hW hindep hlaw (fun z => expoInd f θ i dk z * expoInd f θ j dl z)
  rw [ae_all_iff]; intro dk
  rw [ae_all_iff]; intro dl
  rw [ae_all_iff]; intro i
  rw [ae_all_iff]; intro j
  filter_upwards [hS dk i j, hC dk dl i j] with ω h1 h2 using ⟨h1, h2⟩

/-- **Proposition 3.1, diagonal.** Under [the hypotheses of
`ae_tendsto_simSame_and_simCross`](hyp:W,hW, hindep,hlaw), [almost surely
`(#{r < R : Dᵢ(W_r) = d} + 1)/(R + 1) → πᵢ(d)` for all units and exposures](goal). -/
theorem ae_tendsto_simSame_diag [Countable ι] [Countable Δ] (D : FiniteDesign Ω)
    (f : Ω → Θ → Δ) (θ : ι → Θ) (W : ℕ → Ω' → Ω) (hW : ∀ r, Measurable (W r))
    (hindep : Pairwise fun r s => IndepFun (W r) (W s) P)
    (hlaw : ∀ r, P.map (W r) = D.toMeasure) :
    ∀ᵐ ω ∂P, ∀ (d : Δ) (i : ι),
      Tendsto (fun R => simSame f θ W d i i R ω) atTop (𝓝 (prop D f θ i d)) := by
  filter_upwards [ae_tendsto_simSame_and_simCross D f θ W hW hindep hlaw] with ω h d i
  rw [← propPairSame_self]
  exact (h d d i i).1

/-- **Proposition 3.1 for independent draws with replacement.** For [any design and exposure
mapping](hyp:D,f,θ) with [countably many units and exposures](hyp:inst), the coordinates of the
infinite product `D^ℕ` satisfy the hypotheses of `ae_tendsto_simSame_and_simCross`, so
[the simulated probabilities converge almost surely](goal). This is the satisfiability witness
for Proposition 3.1. -/
theorem ae_tendsto_simSame_and_simCross_infinitePi [Countable ι] [Countable Δ] (D : FiniteDesign Ω)
    (f : Ω → Θ → Δ) (θ : ι → Θ) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => D.toMeasure), ∀ (dk dl : Δ) (i j : ι),
      Tendsto (fun R => simSame f θ (fun r ω => ω r) dk i j R ω) atTop
          (𝓝 (propPairSame D f θ i j dk)) ∧
      Tendsto (fun R => simCross f θ (fun r ω => ω r) dk dl i j R ω) atTop
        (𝓝 (propPairCross D f θ i j dk dl)) := by
  set P0 : Measure (ℕ → Ω) := Measure.infinitePi fun _ : ℕ => D.toMeasure
  have hind : iIndepFun (fun (r : ℕ) (ω : ℕ → Ω) => id (ω r)) P0 :=
    iIndepFun_infinitePi (P := fun _ : ℕ => D.toMeasure) (X := fun _ => id)
      (fun _ => measurable_id)
  have hpair : Pairwise fun r s => IndepFun (fun ω : ℕ → Ω => ω r) (fun ω => ω s) P0 :=
    fun r s hrs => hind.indepFun hrs
  have hlaw : ∀ r, P0.map (fun ω : ℕ → Ω => ω r) = D.toMeasure := fun r =>
    Measure.infinitePi_map_eval (fun _ : ℕ => D.toMeasure) r
  have hmeas : ∀ r, Measurable (fun ω : ℕ → Ω => ω r) := fun r => measurable_pi_apply r
  have key := ae_tendsto_simSame_and_simCross (Ω' := ℕ → Ω) (P := P0) D f θ
    (fun r (ω : ℕ → Ω) => ω r) hmeas hpair hlaw
  exact key

end Prop31

/-! ### Helpers for sequences of experiments -/

section Helpers

open FiniteDesign

/-- [The experiment `E` with its outcomes replaced by `u`](goal), for [an experiment](hyp:E)
and [outcomes](hyp:u). Design, units, exposure mapping and traits are unchanged. -/
abbrev withY (E : Experiment) (u : E.ι → E.Δ → ℝ) : Experiment := { E with y := u }

/-- [Causalean's dependency indicator is nonnegative](goal), for [an experiment](hyp:E), [an
exposure](hyp:d) and [units](hyp:i,j). -/
lemma gdep_nonneg (E : Experiment) (d : E.Δ) (i j : E.ι) : 0 ≤ E.gdep d i j := by
  unfold Experiment.gdep; split_ifs <;> norm_num

/-- [Causalean's off-diagonal dependency count is at most A&S's](goal) `∑ᵢ ∑ⱼ gᵢⱼ`, for
[an experiment](hyp:E) and [an exposure](hyp:d). -/
lemma sum_gdep_le (E : Experiment) (d : E.Δ) :
    ∑ i, ∑ j ∈ univ.erase i, E.gdep d i j ≤ ∑ i, ∑ j, gAS E i j :=
  Finset.sum_le_sum fun i _ => (Finset.sum_le_sum fun j _ => gdep_le_gAS E d i j).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      fun j _ _ => gAS_nonneg E i j)

/-- **Condition 4 in Causalean's form.** For [a sequence of experiments](hyp:Exp),
[`∑ᵢ ∑ⱼ gᵢⱼ = o(N²)`](hyp:hdep) gives [the same for Causalean's covariance indicator at every
exposure](goal). -/
lemma hdep_gdep (Exp : ℕ → Experiment) (d : ∀ n, (Exp n).Δ)
    (hdep : Tendsto (fun n => (∑ i, ∑ j, gAS (Exp n) i j) / ((Exp n).N : ℝ) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n =>
      (∑ i, ∑ j ∈ univ.erase i, (Exp n).gdep (d n) i j) / ((Exp n).N : ℝ) ^ 2)
      atTop (𝓝 0) :=
  squeeze_zero (fun _ => div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg
    fun _ _ => gdep_nonneg _ _ _ _) (sq_nonneg _))
    (fun _ => div_le_div_of_nonneg_right (sum_gdep_le _ _) (sq_nonneg _)) hdep

/-- **Bounded dependency degree implies Condition 4.** If [`∑ᵢ ∑ⱼ gᵢⱼ ≤ K N`](hyp:hdeg) along
[a sequence of experiments](hyp:Exp) whose [population grows](hyp:hN), then
[`∑ᵢ ∑ⱼ gᵢⱼ / N² → 0`](goal). -/
lemma hdep_of_hdeg (Exp : ℕ → Experiment) {K : ℝ}
    (hdeg : ∀ n, ∑ i, ∑ j, gAS (Exp n) i j ≤ K * (Exp n).N)
    (hN : Tendsto (fun n => (Exp n).N) atTop atTop) :
    Tendsto (fun n => (∑ i, ∑ j, gAS (Exp n) i j) / ((Exp n).N : ℝ) ^ 2) atTop (𝓝 0) := by
  have hN' : Tendsto (fun n => ((Exp n).N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  have hinv : Tendsto (fun n => K * ((Exp n).N : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hN').const_mul K
  refine squeeze_zero' (Eventually.of_forall fun n => div_nonneg (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => gAS_nonneg _ i j) (sq_nonneg _)) ?_ hinv
  filter_upwards [hN'.eventually_gt_atTop 0] with n hn
  rw [div_le_iff₀ (by positivity)]
  calc ∑ i, ∑ j, gAS (Exp n) i j ≤ K * (Exp n).N := hdeg n
    _ = K * ((Exp n).N : ℝ)⁻¹ * ((Exp n).N : ℝ) ^ 2 := by field_simp

/-- [The population mean is bounded by the outcome bound](goal): for [outcomes bounded by
`c`](hyp:hy) at [exposure `d`](hyp:d), `|μ(d)| ≤ c`. -/
lemma abs_muTrue_le {ι Δ : Type*} [Fintype ι] (y : ι → Δ → ℝ) (d : Δ) {c : ℝ} (hc : 0 ≤ c)
    (hy : ∀ i, |y i d| ≤ c) : |muTrue y d| ≤ c := by
  unfold muTrue
  rcases eq_or_ne (Fintype.card ι : ℝ) 0 with h | h
  · rw [h, div_zero, abs_zero]; exact hc
  · have hN : (0 : ℝ) < Fintype.card ι := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm h)
    rw [abs_div, abs_of_pos hN, div_le_iff₀ hN]
    calc |∑ i, y i d| ≤ ∑ i, |y i d| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : ι, c := Finset.sum_le_sum fun i _ => hy i
      _ = c * Fintype.card ι := by simp [mul_comm]

/-- [The mean of the constant outcome `1` is `1`](goal) for [a nonempty population](hyp:h). -/
lemma muTrue_one {ι Δ : Type*} [Fintype ι] (d : Δ) (h : (Fintype.card ι : ℝ) ≠ 0) :
    muTrue (fun (_ : ι) (_ : Δ) => (1 : ℝ)) d = 1 := by
  unfold muTrue; simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact div_self h

/-- [A design variance of an affine transform](goal): `Var(a Y − b) = a² Var Y`, for [a
design](hyp:D), [a statistic](hyp:Y) and [constants](hyp:a,b). -/
lemma Var_affine {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω) (a b : ℝ) (Y : Ω → ℝ) :
    D.Var (fun z => a * Y z - b) = a ^ 2 * D.Var Y := by
  have hE : D.E (fun z => a * Y z - b) = a * D.E Y - b := by
    have := D.E_sub (fun z => a * Y z) (fun _ => b)
    simp only [D.E_const_mul, D.E_const] at this
    exact this
  unfold FiniteDesign.Var
  rw [hE, ← D.E_const_mul (a ^ 2)]
  exact D.E_congr fun z => by beta_reduce; ring

/-- [Expectation is monotone](goal) on [a finite design](hyp:D) for [pointwise ordered
statistics](hyp:h). -/
lemma E_le_E_of_le {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω) {X Y : Ω → ℝ}
    (h : ∀ z, X z ≤ Y z) : D.E X ≤ D.E Y :=
  Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (h z) (D.p_nonneg z)

variable {Ωs : ℕ → Type*} [∀ m, Fintype (Ωs m)]

/-- **Bounded convergence for finite designs.** If [`X_m → a_m` in probability](hyp:h) and
[`|X_m − a_m| ≤ C`](hyp:C,hX), then [the mean squared error `E(X_m − a_m)²` tends to
zero](goal). -/
theorem tendsto_mse_of_tendstoInProb (D : ∀ m, FiniteDesign (Ωs m)) (X : ∀ m, Ωs m → ℝ)
    (a : ℕ → ℝ) {C : ℝ} (hX : ∀ m z, |X m z - a m| ≤ C)
    (h : TendstoInProb D X a) :
    Tendsto (fun m => (D m).mse (X m) (a m)) atTop (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun b hb => Eventually.of_forall fun m => hb.trans_le ((D m).mse_nonneg _ _),
    fun η hη => ?_⟩
  set ε : ℝ := min (1 / 2) (η / 4) with hεdef
  have hε : 0 < ε := lt_min (by norm_num) (by linarith)
  have hεle : ε ≤ 1 / 2 := min_le_left _ _
  have hεη : ε ≤ η / 4 := min_le_right _ _
  have hpos : 0 < η / (4 * (C ^ 2 + 1)) := by positivity
  filter_upwards [(tendsto_order.1 (h ε hε)).2 _ hpos] with m hm
  have hpt : ∀ z, (X m z - a m) ^ 2
      ≤ ε ^ 2 + C ^ 2 * FiniteDesign.ind (fun z => ε ≤ |X m z - a m|) z := by
    intro z
    unfold FiniteDesign.ind
    split_ifs with hz
    · have : (X m z - a m) ^ 2 ≤ C ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hX m z) 2
      nlinarith [sq_nonneg ε]
    · push Not at hz
      have : (X m z - a m) ^ 2 ≤ ε ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hz.le 2
      linarith
  have hE : (D m).mse (X m) (a m)
      ≤ ε ^ 2 + C ^ 2 * (D m).Pr (fun z => ε ≤ |X m z - a m|) := by
    unfold FiniteDesign.mse
    refine (E_le_E_of_le (D m) hpt).trans (le_of_eq ?_)
    rw [(D m).E_add, (D m).E_const, (D m).E_const_mul]
    rfl
  have h1 : ε ^ 2 ≤ η / 8 := by nlinarith
  have h2 : C ^ 2 * (D m).Pr (fun z => ε ≤ |X m z - a m|) ≤ η / 4 := by
    have hP := (D m).Pr_nonneg (fun z => ε ≤ |X m z - a m|)
    calc C ^ 2 * (D m).Pr (fun z => ε ≤ |X m z - a m|)
        ≤ (C ^ 2 + 1) * (η / (4 * (C ^ 2 + 1))) :=
          mul_le_mul (by linarith) hm.le hP (by positivity)
      _ = η / 4 := by field_simp
  linarith

/-- **Products with a vanishing factor.** If [`|X_m| ≤ M (|δ_m| + δ_m²)`](hyp:hM,hX) and
[`δ_m → 0` in probability](hyp:hδ), then [`X_m → 0` in probability](goal). -/
theorem tendstoInProb_of_abs_le (D : ∀ m, FiniteDesign (Ωs m)) (X δ : ∀ m, Ωs m → ℝ) {M : ℝ}
    (hM : 0 ≤ M) (hX : ∀ m z, |X m z| ≤ M * (|δ m z| + δ m z ^ 2))
    (hδ : TendstoInProb D δ (fun _ => 0)) : TendstoInProb D X (fun _ => 0) := by
  intro ε hε
  set ε' : ℝ := min 1 (ε / (2 * M + 1)) with hε'def
  have hε' : 0 < ε' := lt_min one_pos (by positivity)
  refine squeeze_zero (fun m => (D m).Pr_nonneg _)
    (fun m => (D m).Pr_mono _ _ fun z hz => ?_) (hδ ε' hε')
  by_contra hlt
  push Not at hlt
  simp only [sub_zero] at hz hlt
  have h1 : |δ m z| ≤ 1 := hlt.le.trans (min_le_left _ _)
  have h2 : |δ m z| * (2 * M + 1) < ε :=
    (lt_div_iff₀ (by positivity)).1 (hlt.trans_le (min_le_right _ _))
  have h3 : δ m z ^ 2 ≤ |δ m z| := by
    rw [← sq_abs]; nlinarith [abs_nonneg (δ m z)]
  have h4 := hX m z
  nlinarith [abs_nonneg (δ m z)]

end Helpers

/-! ### §7.2: the Hájek estimator under Conditions 3 and 4 -/

section Hajek

open FiniteDesign

variable {Ω : Type*} [Fintype Ω] {ι Θ Δ : Type*} [Fintype ι] [DecidableEq Δ]

variable (Exp : ℕ → Experiment)

/-- **HT consistency for any bounded outcomes.** Along [a sequence of experiments](hyp:Exp)
whose [population grows](hyp:hN) and satisfies [Condition 4](hyp:hdep), for [outcomes
`u`](hyp:u) [bounded by `c_u`](hyp:cu,hcu,hu) at [exposure `d`](hyp:d) with [nonzero](hyp:hpos)
exposure probabilities whose [inverses are bounded by `c₂`](hyp:c2,hc2,hπ),
[the HT mean converges in probability to the population mean](goal). -/
theorem tendstoInProb_htMean (u : ∀ n, (Exp n).ι → (Exp n).Δ → ℝ) (d : ∀ n, (Exp n).Δ)
    (hpos : ∀ n i, prop (Exp n).D (Exp n).f (Exp n).θ i (d n) ≠ 0)
    {cu c2 : ℝ} (hcu : 0 ≤ cu) (hc2 : 0 ≤ c2) (hu : ∀ n i, |u n i (d n)| ≤ cu)
    (hπ : ∀ n i, |1 / prop (Exp n).D (Exp n).f (Exp n).θ i (d n)| ≤ c2)
    (hN : Tendsto (fun n => (Exp n).N) atTop atTop)
    (hdep : Tendsto (fun n => (∑ i, ∑ j, gAS (Exp n) i j) / ((Exp n).N : ℝ) ^ 2)
      atTop (𝓝 0)) :
    TendstoInProb (fun n => (Exp n).D)
      (fun n => htMean (Exp n).D (u n) (Exp n).f (Exp n).θ (d n))
      (fun n => muTrue (u n) (d n)) := fun ε hε =>
  htMean_consistent_of_bounded_dependency (fun n => withY (Exp n) (u n)) d hpos
    (mul_nonneg hcu hc2)
    (fun n i => by
      rw [div_eq_mul_one_div, abs_mul]
      exact mul_le_mul (hu n i) (hπ n i) (abs_nonneg _) hcu)
    hN (hdep_gdep (fun n => withY (Exp n) (u n)) d hdep) hε

/-- **§7.2: the Hájek estimator is consistent.** Along [a sequence of experiments](hyp:Exp)
whose [population grows](hyp:hN), under Condition 3 ([outcomes bounded by
`c₁`](hyp:c1,hc1,hy), [nonzero exposure probabilities](hyp:hpos) with [inverses bounded by
`c₂`](hyp:c2,hc2,hπ)) and Condition 4 ([`∑ᵢ ∑ⱼ gᵢⱼ = o(N²)`](hyp:hdep)) at [exposure
`d`](hyp:d), [`μ̂_H(d) → μ(d)` in probability](goal). The proof writes `μ̂_H = (ŷᵀ/N)/(Ŵ/N)`:
both HT means are consistent (Causalean), `Ŵ/N → 1`, and Slutsky's ratio step applies. -/
theorem hajekMean_consistent (d : ∀ n, (Exp n).Δ)
    (hpos : ∀ n i, prop (Exp n).D (Exp n).f (Exp n).θ i (d n) ≠ 0)
    {c1 c2 : ℝ} (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hy : ∀ n i, |(Exp n).y i (d n)| ≤ c1)
    (hπ : ∀ n i, |1 / prop (Exp n).D (Exp n).f (Exp n).θ i (d n)| ≤ c2)
    (hN : Tendsto (fun n => (Exp n).N) atTop atTop)
    (hdep : Tendsto (fun n => (∑ i, ∑ j, gAS (Exp n) i j) / ((Exp n).N : ℝ) ^ 2)
      atTop (𝓝 0)) :
    TendstoInProb (fun n => (Exp n).D)
      (fun n => hajekMean (Exp n).D (Exp n).y (Exp n).f (Exp n).θ (d n))
      (fun n => muTrue (Exp n).y (d n)) := by
  have hX := tendstoInProb_htMean Exp (fun n => (Exp n).y) d hpos hc1 hc2 hy hπ hN hdep
  have hY0 := tendstoInProb_htMean Exp (fun _ _ _ => (1 : ℝ)) d hpos zero_le_one hc2
    (fun _ _ => by simp) hπ hN hdep
  have hY : TendstoInProb (fun n => (Exp n).D)
      (fun n => htMean (Exp n).D (fun _ _ => (1 : ℝ)) (Exp n).f (Exp n).θ (d n))
      (fun _ => 1) := by
    intro ε hε
    refine (hY0 ε hε).congr' ?_
    filter_upwards [hN.eventually_ne_atTop 0] with n hn
    have hm : muTrue (fun (_ : (Exp n).ι) (_ : (Exp n).Δ) => (1 : ℝ)) (d n) = 1 :=
      muTrue_one (d n) (Nat.cast_ne_zero.mpr hn)
    simp only [hm]
  have e : (fun n => hajekMean (Exp n).D (Exp n).y (Exp n).f (Exp n).θ (d n))
      = fun n z => htMean (Exp n).D (Exp n).y (Exp n).f (Exp n).θ (d n) z
        / htMean (Exp n).D (fun _ _ => (1 : ℝ)) (Exp n).f (Exp n).θ (d n) z := by
    funext n z; exact hajekMean_eq_div _ _ _ _ _ _
  rw [e]
  exact tendstoInProb_div_one _ _ _ _ c1 (fun n => abs_muTrue_le _ _ hc1 (hy n)) hX hY

/-- **The Hájek contrast is consistent.** Under [the hypotheses of
`hajekMean_consistent`](hyp:hk,hl,c1,c2,hc1,hc2,hy,hπk,hπl,hN,hdep) for [two exposures](hyp:dk,dl),
[`μ̂_H(d_k) − μ̂_H(d_l) → τ(d_k, d_l)` in probability](goal). -/
theorem hajekEffect_consistent (dk dl : ∀ n, (Exp n).Δ)
    (hk : ∀ n i, prop (Exp n).D (Exp n).f (Exp n).θ i (dk n) ≠ 0)
    (hl : ∀ n i, prop (Exp n).D (Exp n).f (Exp n).θ i (dl n) ≠ 0)
    {c1 c2 : ℝ} (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hy : ∀ n i d, |(Exp n).y i d| ≤ c1)
    (hπk : ∀ n i, |1 / prop (Exp n).D (Exp n).f (Exp n).θ i (dk n)| ≤ c2)
    (hπl : ∀ n i, |1 / prop (Exp n).D (Exp n).f (Exp n).θ i (dl n)| ≤ c2)
    (hN : Tendsto (fun n => (Exp n).N) atTop atTop)
    (hdep : Tendsto (fun n => (∑ i, ∑ j, gAS (Exp n) i j) / ((Exp n).N : ℝ) ^ 2)
      atTop (𝓝 0)) :
    TendstoInProb (fun n => (Exp n).D)
      (fun n => hajekEffect (Exp n).D (Exp n).y (Exp n).f (Exp n).θ (dk n) (dl n))
      (fun n => tauTrue (Exp n).y (dk n) (dl n)) :=
  (hajekMean_consistent Exp dk hk hc1 hc2 (fun n i => hy n i _) hπk hN hdep).sub
    (hajekMean_consistent Exp dl hl hc1 hc2 (fun n i => hy n i _) hπl hN hdep)

/-- **`Var(Ŵ/N) → 0`.** Along [a sequence of experiments](hyp:Exp) whose [population
grows](hyp:hN) and satisfies [Condition 4](hyp:hdep), with [nonzero](hyp:hpos) exposure
probabilities at [exposure `d`](hyp:d) whose [inverses are bounded by `c₂`](hyp:c2,hc2,hπ),
[the variance of the normalized weight total `Ŵ(d)/N` tends to zero](goal). -/
theorem Var_htWeight_tendsto_zero (d : ∀ n, (Exp n).Δ)
    (hpos : ∀ n i, prop (Exp n).D (Exp n).f (Exp n).θ i (d n) ≠ 0)
    {c2 : ℝ} (hc2 : 0 ≤ c2)
    (hπ : ∀ n i, |1 / prop (Exp n).D (Exp n).f (Exp n).θ i (d n)| ≤ c2)
    (hN : Tendsto (fun n => (Exp n).N) atTop atTop)
    (hdep : Tendsto (fun n => (∑ i, ∑ j, gAS (Exp n) i j) / ((Exp n).N : ℝ) ^ 2)
      atTop (𝓝 0)) :
    Tendsto (fun n => (Exp n).D.Var (fun z =>
      htWeight (Exp n).D (Exp n).f (Exp n).θ (d n) z / Fintype.card (Exp n).ι)) atTop (𝓝 0) := by
  have _ := hpos
  have hN' : Tendsto (fun n => ((Exp n).N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  have hdep' := hdep_gdep Exp d hdep
  have hlim : Tendsto (fun n => c2 ^ 2 * (((Exp n).N : ℝ)⁻¹
      + (∑ i, ∑ j ∈ univ.erase i, (Exp n).gdep (d n) i j) / ((Exp n).N : ℝ) ^ 2))
      atTop (𝓝 0) := by
    simpa using ((tendsto_inv_atTop_zero.comp hN').add hdep').const_mul (c2 ^ 2)
  refine squeeze_zero' (Eventually.of_forall fun n => (Exp n).D.Var_nonneg _) ?_ hlim
  filter_upwards [hN'.eventually_gt_atTop 0] with n hn
  have hb : (Exp n).D.Var (htMean (Exp n).D (fun _ _ => (1 : ℝ)) (Exp n).f (Exp n).θ (d n))
      ≤ c2 ^ 2 * (((Exp n).N : ℝ) + ∑ i, ∑ j ∈ univ.erase i, (Exp n).gdep (d n) i j)
        / ((Exp n).N : ℝ) ^ 2 :=
    Experiment.Var_htMean_le (withY (Exp n) (fun _ _ => 1)) (d n) hc2 (fun i => hπ n i)
  have hn0 : ((Exp n).N : ℝ) ≠ 0 := hn.ne'
  calc (Exp n).D.Var (fun z =>
        htWeight (Exp n).D (Exp n).f (Exp n).θ (d n) z / Fintype.card (Exp n).ι)
      = (Exp n).D.Var (htMean (Exp n).D (fun _ _ => (1 : ℝ)) (Exp n).f (Exp n).θ (d n)) :=
        (Exp n).D.Var_congr fun z => by rw [htWeight_eq_htTotal_one]; rfl
    _ ≤ _ := hb
    _ = _ := by
        rw [mul_div_assoc, add_div]
        congr 2
        rw [pow_two, ← div_div, div_self hn0, one_div]

/-- **§7.2: the bias ratio of the Hájek estimator vanishes.** Under [the hypotheses of
`Var_htWeight_tendsto_zero`](hyp:Exp,d,c2,hc2,hπ,hN,hdep) with [positive exposure
probabilities](hyp:hpos), [`|E μ̂_H(d) − μ(d)| / sd(μ̂_H(d)) → 0`](goal): by the Hartley–Ross
bound the ratio is at most `sd(Ŵ/N)`. (With `x/0 = 0`, the ratio is `0` when
`Var μ̂_H = 0`.) -/
theorem hajek_bias_ratio_tendsto_zero (d : ∀ n, (Exp n).Δ)
    (hpos : ∀ n i, 0 < prop (Exp n).D (Exp n).f (Exp n).θ i (d n))
    {c2 : ℝ} (hc2 : 0 ≤ c2)
    (hπ : ∀ n i, |1 / prop (Exp n).D (Exp n).f (Exp n).θ i (d n)| ≤ c2)
    (hN : Tendsto (fun n => (Exp n).N) atTop atTop)
    (hdep : Tendsto (fun n => (∑ i, ∑ j, gAS (Exp n) i j) / ((Exp n).N : ℝ) ^ 2)
      atTop (𝓝 0)) :
    Tendsto (fun n =>
      |(Exp n).D.E (hajekMean (Exp n).D (Exp n).y (Exp n).f (Exp n).θ (d n))
          - muTrue (Exp n).y (d n)|
        / Real.sqrt ((Exp n).D.Var (hajekMean (Exp n).D (Exp n).y (Exp n).f (Exp n).θ (d n))))
      atTop (𝓝 0) := by
  have hVW := Var_htWeight_tendsto_zero Exp d (fun n i => (hpos n i).ne') hc2 hπ hN hdep
  have hsq := (Real.continuous_sqrt.tendsto 0).comp hVW
  rw [Real.sqrt_zero] at hsq
  refine squeeze_zero' (Eventually.of_forall fun n =>
    div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) ?_ hsq
  filter_upwards [hN.eventually_ne_atTop 0] with n hn
  have : Nonempty (Exp n).ι := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hn)
  have hb := abs_hajekMean_bias_le (Exp n).D (Exp n).y (Exp n).f (Exp n).θ (d n) (hpos n)
  rw [Real.sqrt_mul ((Exp n).D.Var_nonneg _)] at hb
  rcases eq_or_lt_of_le (Real.sqrt_nonneg
    ((Exp n).D.Var (hajekMean (Exp n).D (Exp n).y (Exp n).f (Exp n).θ (d n)))) with h0 | hp
  · rw [← h0, div_zero]; exact Real.sqrt_nonneg _
  · rw [div_le_iff₀ hp]; exact hb

/-- **§7.2: the Hájek estimator's variance vanishes.** Under [the hypotheses of
`hajekMean_consistent`](hyp:Exp,d,hpos,c1,c2,hc1,hc2,hy,hπ,hN,hdep),
[`Var μ̂_H(d) → 0`](goal). The estimator is bounded by `c₁` and consistent, so its mean squared
error about `μ(d)` vanishes. -/
theorem Var_hajekMean_tendsto_zero (d : ∀ n, (Exp n).Δ)
    (hpos : ∀ n i, prop (Exp n).D (Exp n).f (Exp n).θ i (d n) ≠ 0)
    {c1 c2 : ℝ} (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hy : ∀ n i, |(Exp n).y i (d n)| ≤ c1)
    (hπ : ∀ n i, |1 / prop (Exp n).D (Exp n).f (Exp n).θ i (d n)| ≤ c2)
    (hN : Tendsto (fun n => (Exp n).N) atTop atTop)
    (hdep : Tendsto (fun n => (∑ i, ∑ j, gAS (Exp n) i j) / ((Exp n).N : ℝ) ^ 2)
      atTop (𝓝 0)) :
    Tendsto (fun n => (Exp n).D.Var (hajekMean (Exp n).D (Exp n).y (Exp n).f (Exp n).θ (d n)))
      atTop (𝓝 0) := by
  have hmse := tendsto_mse_of_tendstoInProb (fun n => (Exp n).D) _ _ (C := 2 * c1)
    (fun n z => by
      have h1 := abs_hajekMean_le (Exp n).D (Exp n).y (Exp n).f (Exp n).θ (d n) hc1 (hy n) z
      have h2 := abs_muTrue_le (Exp n).y (d n) hc1 (hy n)
      calc _ ≤ _ := abs_sub _ _
        _ ≤ 2 * c1 := by linarith)
    (hajekMean_consistent Exp d hpos hc1 hc2 hy hπ hN hdep)
  exact squeeze_zero (fun n => (Exp n).D.Var_nonneg _) (fun n => (Exp n).D.var_le_mse _ _) hmse

end Hajek

/-! ### §7.1: the regression estimator with an estimated coefficient -/

section Regression

open FiniteDesign

variable {Ω : Type*} [Fintype Ω] {ι Θ Δ : Type*} [Fintype ι] [DecidableEq Δ]
  (D : FiniteDesign Ω) (y : ι → Δ → ℝ) (f : Ω → Θ → Δ) (θ : ι → Θ)

/-- The [regression estimator](goal) of the exposure-`d` total (A&S eq. (14)) for the linear
working model `g(xᵢ, ξ) = ξ xᵢ(d)`: the difference estimator (eq. (12)) with predictions
`ξ̂(ω) xᵢ(d)`, for [covariates `x`](hyp:x) and [a coefficient `ξ̂` estimated from the
data](hyp:ξ). With `x ≡ 1` and `ξ̂ = μ̂_H` it is `N μ̂_H` (`card_mul_hajekMean_eq_regTotal`). -/
noncomputable def regTotal (x : ι → Δ → ℝ) (ξ : Ω → ℝ) (d : Δ) (ω : Ω) : ℝ :=
  diffTotal D y f θ (fun i e => ξ ω * x i e) d ω

/-- [The HT total is linear in the outcomes](goal): `x̂ᵀ(c x) = c x̂ᵀ(x)`, for [a
constant](hyp:c) and [outcomes](hyp:x). -/
lemma htTotal_const_mul (c : ℝ) (x : ι → Δ → ℝ) (d : Δ) (ω : Ω) :
    htTotal D (fun i e => c * x i e) f θ d ω = c * htTotal D x f θ d ω := by
  unfold htTotal Yobs
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **The coefficient error enters linearly.** For [covariates](hyp:x), [an estimated
coefficient](hyp:ξ) and [a fixed one](hyp:ξs), [`ŷ_R(d) − ŷ_G(d; ξ*) = (ξ̂ − ξ*)(xᵀ(d) −
x̂ᵀ(d))`](goal) at every assignment, where `xᵀ = ∑ᵢ xᵢ(d)` and `x̂ᵀ` is its HT estimate. -/
theorem regTotal_sub_diffTotal (x : ι → Δ → ℝ) (ξ : Ω → ℝ) (ξs : ℝ) (d : Δ) (ω : Ω) :
    regTotal D y f θ x ξ d ω - diffTotal D y f θ (fun i e => ξs * x i e) d ω
      = (ξ ω - ξs) * (∑ i, x i d - htTotal D x f θ d ω) := by
  unfold regTotal diffTotal
  rw [htTotal_const_mul, htTotal_const_mul, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-- **The Hájek estimator is the regression estimator on an intercept.** For [positive exposure
probabilities](hyp:hpos), [`N μ̂_H(d)` is the regression estimator with `x ≡ 1` and
`ξ̂ = μ̂_H(d)`](goal), at every assignment. -/
theorem card_mul_hajekMean_eq_regTotal (d : Δ) (hpos : ∀ i, 0 < prop D f θ i d) (ω : Ω) :
    (Fintype.card ι : ℝ) * hajekMean D y f θ d ω
      = regTotal D y f θ (fun _ _ => 1) (hajekMean D y f θ d) d ω := by
  unfold regTotal diffTotal
  rw [htTotal_const_mul, ← htWeight_eq_htTotal_one,
    htTotal_eq_hajekMean_mul D y f θ d hpos ω]
  simp

variable (Exp : ℕ → Experiment)

/-- **`√N`-boundedness of the HT mean.** Along [a sequence of experiments](hyp:Exp) with
[bounded dependency degree `∑ᵢ ∑ⱼ gᵢⱼ ≤ K N`](hyp:K,hK,hdeg), for [outcomes `u`](hyp:u)
[bounded by `c_u`](hyp:cu,hcu,hu) at [exposure `d`](hyp:d) with [nonzero](hyp:hpos) exposure
probabilities whose [inverses are bounded by `c₂`](hyp:c2,hc2,hπ),
[`√N (μ_u(d) − μ̂_u(d))` is bounded in probability](goal): its variance is at most
`(c_u c₂)² (1 + K)`. -/
theorem boundedInProb_sqrt_htMean (u : ∀ n, (Exp n).ι → (Exp n).Δ → ℝ) (d : ∀ n, (Exp n).Δ)
    (hpos : ∀ n i, prop (Exp n).D (Exp n).f (Exp n).θ i (d n) ≠ 0)
    {cu c2 K : ℝ} (hcu : 0 ≤ cu) (hc2 : 0 ≤ c2) (hK : 0 ≤ K) (hu : ∀ n i, |u n i (d n)| ≤ cu)
    (hπ : ∀ n i, |1 / prop (Exp n).D (Exp n).f (Exp n).θ i (d n)| ≤ c2)
    (hdeg : ∀ n, ∑ i, ∑ j, gAS (Exp n) i j ≤ K * (Exp n).N) :
    BoundedInProb (fun n => (Exp n).D) (fun n z => Real.sqrt (Exp n).N
      * (muTrue (u n) (d n) - htMean (Exp n).D (u n) (Exp n).f (Exp n).θ (d n) z)) := by
  refine boundedInProb_of_var_bound _ _ (V := (cu * c2) ^ 2 * (1 + K)) (c := 0)
    (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => ?_)
  · set h := htMean (Exp n).D (u n) (Exp n).f (Exp n).θ (d n)
    set N : ℝ := ((Exp n).N : ℝ) with hNdef
    have hN0 : 0 ≤ N := Nat.cast_nonneg _
    have hvar : (Exp n).D.Var (fun z => Real.sqrt N * (muTrue (u n) (d n) - h z))
        = N * (Exp n).D.Var h := by
      rw [(Exp n).D.Var_congr (Y := fun z => (-Real.sqrt N) * h z
          - (-(Real.sqrt N * muTrue (u n) (d n)))) fun z => by ring,
        Var_affine, neg_sq, Real.sq_sqrt hN0]
    rw [hvar]
    have hb : (Exp n).D.Var h ≤ (cu * c2) ^ 2
        * (N + ∑ i, ∑ j ∈ univ.erase i, (Exp n).gdep (d n) i j) / N ^ 2 :=
      Experiment.Var_htMean_le (withY (Exp n) (u n)) (d n) (mul_nonneg hcu hc2)
        (fun i => by
          rw [div_eq_mul_one_div, abs_mul]
          exact mul_le_mul (hu n i) (hπ n i) (abs_nonneg _) hcu)
    have hS : ∑ i, ∑ j ∈ univ.erase i, (Exp n).gdep (d n) i j ≤ K * N :=
      (sum_gdep_le _ _).trans (hdeg n)
    rcases eq_or_lt_of_le hN0 with h0 | hpos'
    · rw [← h0, zero_mul]; positivity
    · calc N * (Exp n).D.Var h
          ≤ N * ((cu * c2) ^ 2 * (N + ∑ i, ∑ j ∈ univ.erase i, (Exp n).gdep (d n) i j) / N ^ 2) :=
            mul_le_mul_of_nonneg_left hb hN0
        _ = (cu * c2) ^ 2 * ((N + ∑ i, ∑ j ∈ univ.erase i, (Exp n).gdep (d n) i j) / N) := by
            field_simp
        _ ≤ (cu * c2) ^ 2 * ((N + K * N) / N) := by
            gcongr
        _ = (cu * c2) ^ 2 * (1 + K) := by
            field_simp
  · have hE := E_htMean (Exp n).D (u n) (Exp n).f (Exp n).θ (d n) (hpos n)
    have : (Exp n).D.E (fun z => Real.sqrt (Exp n).N
        * (muTrue (u n) (d n) - htMean (Exp n).D (u n) (Exp n).f (Exp n).θ (d n) z)) = 0 := by
      rw [(Exp n).D.E_const_mul, (Exp n).D.E_sub (fun _ => muTrue (u n) (d n)), (Exp n).D.E_const,
        hE, sub_self, mul_zero]
    rw [this, abs_zero]

/-- **§7.1: the regression estimator is `√N`-equivalent to the difference estimator.** Along
[a sequence of experiments](hyp:Exp) with [bounded dependency degree](hyp:K,hK,hdeg), for
[covariates](hyp:x) [bounded by `c_x`](hyp:cx,hcx,hx) at [exposure `d`](hyp:d) with
[nonzero](hyp:hpos) exposure probabilities whose [inverses are bounded by
`c₂`](hyp:c2,hc2,hπ), if [the estimated coefficient `ξ̂` converges in probability to
`ξ*_n`](hyp:ξ,ξs,hξ), then [`√N (ŷ_R(d)/N − ŷ_G(d; ξ*)/N) → 0` in probability](goal), where
`ŷ_G(d; ξ*)` is the difference estimator with the fixed predictions `ξ* xᵢ`. So the regression
estimator inherits the difference estimator's first-order behaviour (unbiasedness, variance
`Var_diffTotal`, and the conservative residual variance estimator `E_resid_varEst_ge`). -/
theorem regTotal_asymp_equiv (x : ∀ n, (Exp n).ι → (Exp n).Δ → ℝ) (ξ : ∀ n, (Exp n).Ω → ℝ)
    (ξs : ℕ → ℝ) (d : ∀ n, (Exp n).Δ)
    (hpos : ∀ n i, prop (Exp n).D (Exp n).f (Exp n).θ i (d n) ≠ 0)
    {cx c2 K : ℝ} (hcx : 0 ≤ cx) (hc2 : 0 ≤ c2) (hK : 0 ≤ K) (hx : ∀ n i, |x n i (d n)| ≤ cx)
    (hπ : ∀ n i, |1 / prop (Exp n).D (Exp n).f (Exp n).θ i (d n)| ≤ c2)
    (hdeg : ∀ n, ∑ i, ∑ j, gAS (Exp n) i j ≤ K * (Exp n).N)
    (hξ : TendstoInProb (fun n => (Exp n).D) ξ ξs) :
    TendstoInProb (fun n => (Exp n).D)
      (fun n ω => Real.sqrt (Exp n).N
        * ((regTotal (Exp n).D (Exp n).y (Exp n).f (Exp n).θ (x n) (ξ n) (d n) ω
          - diffTotal (Exp n).D (Exp n).y (Exp n).f (Exp n).θ (fun i e => ξs n * x n i e) (d n) ω)
          / (Exp n).N))
      (fun _ => 0) := by
  have hU : TendstoInProb (fun n => (Exp n).D) (fun n ω => ξ n ω - ξs n) (fun _ => 0) :=
    fun ε hε => by simpa using hξ ε hε
  have hprod := hU.mul_boundedInProb
    (boundedInProb_sqrt_htMean Exp x d hpos hcx hc2 hK hx hπ hdeg)
  have e : ∀ n ω, Real.sqrt (Exp n).N
      * ((regTotal (Exp n).D (Exp n).y (Exp n).f (Exp n).θ (x n) (ξ n) (d n) ω
        - diffTotal (Exp n).D (Exp n).y (Exp n).f (Exp n).θ (fun i e => ξs n * x n i e) (d n) ω)
        / (Exp n).N)
      = (ξ n ω - ξs n) * (Real.sqrt (Exp n).N * (muTrue (x n) (d n)
          - htMean (Exp n).D (x n) (Exp n).f (Exp n).θ (d n) ω)) := by
    intro n ω
    rw [regTotal_sub_diffTotal]
    unfold muTrue htMean Experiment.N
    ring
  intro ε hε
  simpa only [e] using hprod ε hε

/-- **§7.1: the regression estimator is consistent.** Under [the hypotheses of
`regTotal_asymp_equiv`](hyp:Exp,x,ξ,ξs,d,hpos,cx,c2,K,hcx,hc2,hK,hx,hπ,hdeg,hξ), with
[outcomes bounded by `c₁`](hyp:c1,hc1,hy), [`ξ*_n` bounded by `c_ξ`](hyp:cξ,hcξ,hξs) and
[a growing population](hyp:hN), [`ŷ_R(d)/N → μ(d)` in probability](goal). -/
theorem regTotal_consistent (x : ∀ n, (Exp n).ι → (Exp n).Δ → ℝ) (ξ : ∀ n, (Exp n).Ω → ℝ)
    (ξs : ℕ → ℝ) (d : ∀ n, (Exp n).Δ)
    (hpos : ∀ n i, prop (Exp n).D (Exp n).f (Exp n).θ i (d n) ≠ 0)
    {c1 cx cξ c2 K : ℝ} (hc1 : 0 ≤ c1) (hcx : 0 ≤ cx) (hcξ : 0 ≤ cξ) (hc2 : 0 ≤ c2) (hK : 0 ≤ K)
    (hy : ∀ n i, |(Exp n).y i (d n)| ≤ c1) (hx : ∀ n i, |x n i (d n)| ≤ cx)
    (hξs : ∀ n, |ξs n| ≤ cξ)
    (hπ : ∀ n i, |1 / prop (Exp n).D (Exp n).f (Exp n).θ i (d n)| ≤ c2)
    (hN : Tendsto (fun n => (Exp n).N) atTop atTop)
    (hdeg : ∀ n, ∑ i, ∑ j, gAS (Exp n) i j ≤ K * (Exp n).N)
    (hξ : TendstoInProb (fun n => (Exp n).D) ξ ξs) :
    TendstoInProb (fun n => (Exp n).D)
      (fun n ω => regTotal (Exp n).D (Exp n).y (Exp n).f (Exp n).θ (x n) (ξ n) (d n) ω / (Exp n).N)
      (fun n => muTrue (Exp n).y (d n)) := by
  -- the scaled gap, without the `√N`
  have hgap : TendstoInProb (fun n => (Exp n).D)
      (fun n ω => (regTotal (Exp n).D (Exp n).y (Exp n).f (Exp n).θ (x n) (ξ n) (d n) ω
          - diffTotal (Exp n).D (Exp n).y (Exp n).f (Exp n).θ (fun i e => ξs n * x n i e) (d n) ω)
          / (Exp n).N) (fun _ => 0) := by
    have h := regTotal_asymp_equiv Exp x ξ ξs d hpos hcx hc2 hK hx hπ hdeg hξ
    intro ε hε
    refine squeeze_zero' (Eventually.of_forall fun n => (Exp n).D.Pr_nonneg _) ?_ (h ε hε)
    filter_upwards [hN.eventually_ge_atTop 1] with n hn
    refine (Exp n).D.Pr_mono _ _ fun ω hω => hω.trans ?_
    simp only [sub_zero, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have : (1 : ℝ) ≤ Real.sqrt (Exp n).N := Real.one_le_sqrt.2 (by exact_mod_cast hn)
    exact le_mul_of_one_le_left (abs_nonneg _) this
  -- the difference estimator, an HT mean of the residuals `y − ξ* x`
  have hres := tendstoInProb_htMean Exp (fun n i e => (Exp n).y i e - ξs n * x n i e) d hpos
    (add_nonneg hc1 (mul_nonneg hcξ hcx)) hc2
    (fun n i => (abs_sub _ _).trans (add_le_add (hy n i) (by
      rw [abs_mul]; exact mul_le_mul (hξs n) (hx n i) (abs_nonneg _) hcξ)))
    hπ hN (hdep_of_hdeg Exp hdeg hN)
  have hsum := hgap.add hres
  have key : ∀ n ω,
      (regTotal (Exp n).D (Exp n).y (Exp n).f (Exp n).θ (x n) (ξ n) (d n) ω
          - diffTotal (Exp n).D (Exp n).y (Exp n).f (Exp n).θ (fun i e => ξs n * x n i e) (d n) ω)
          / (Exp n).N
        + htMean (Exp n).D (fun i e => (Exp n).y i e - ξs n * x n i e) (Exp n).f (Exp n).θ
            (d n) ω
        - (0 + muTrue (fun i e => (Exp n).y i e - ξs n * x n i e) (d n))
      = regTotal (Exp n).D (Exp n).y (Exp n).f (Exp n).θ (x n) (ξ n) (d n) ω / (Exp n).N
        - muTrue (Exp n).y (d n) := by
    intro n ω
    rw [diffTotal_eq_resid]
    simp only [muTrue, htMean, Experiment.N, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  intro ε hε
  refine (hsum ε hε).congr fun n => ?_
  simp only [key n]

/-- **§7.2: the Hájek estimator is asymptotically linear.** Along [a sequence of
experiments](hyp:Exp) whose [population grows](hyp:hN), with [bounded dependency
degree](hyp:K,hK,hdeg), [outcomes bounded by `c₁`](hyp:c1,hc1,hy) at [exposure `d`](hyp:d),
[positive](hyp:hpos) exposure probabilities and [inverses bounded by `c₂`](hyp:c2,hc2,hπ),
[`√N (μ̂_H(d) − μ(d) − ū(d)) → 0` in probability](goal), where `ū(d)` is the HT mean of the
residuals `uᵢ = yᵢ(d) − μ(d)`. This is the Taylor linearization behind §7.2's variance
estimator: to first order `μ̂_H − μ` is the HT mean of the residuals. -/
theorem hajek_linearization (d : ∀ n, (Exp n).Δ)
    (hpos : ∀ n i, 0 < prop (Exp n).D (Exp n).f (Exp n).θ i (d n))
    {c1 c2 K : ℝ} (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hK : 0 ≤ K)
    (hy : ∀ n i, |(Exp n).y i (d n)| ≤ c1)
    (hπ : ∀ n i, |1 / prop (Exp n).D (Exp n).f (Exp n).θ i (d n)| ≤ c2)
    (hN : Tendsto (fun n => (Exp n).N) atTop atTop)
    (hdeg : ∀ n, ∑ i, ∑ j, gAS (Exp n) i j ≤ K * (Exp n).N) :
    TendstoInProb (fun n => (Exp n).D)
      (fun n ω => Real.sqrt (Exp n).N
        * (hajekMean (Exp n).D (Exp n).y (Exp n).f (Exp n).θ (d n) ω - muTrue (Exp n).y (d n)
          - htMean (Exp n).D (fun i e => (Exp n).y i e - muTrue (Exp n).y (d n))
              (Exp n).f (Exp n).θ (d n) ω))
      (fun _ => 0) := by
  have hpos' : ∀ n i, prop (Exp n).D (Exp n).f (Exp n).θ i (d n) ≠ 0 :=
    fun n i => (hpos n i).ne'
  have hcons := hajekMean_consistent Exp d hpos' hc1 hc2 hy hπ hN (hdep_of_hdeg Exp hdeg hN)
  have h := regTotal_asymp_equiv Exp (fun _ _ _ => 1)
    (fun n => hajekMean (Exp n).D (Exp n).y (Exp n).f (Exp n).θ (d n))
    (fun n => muTrue (Exp n).y (d n)) d hpos' zero_le_one hc2 hK (fun _ _ => by simp) hπ hdeg
    hcons
  have key : ∀ n, (Exp n).N ≠ 0 → ∀ ω, Real.sqrt (Exp n).N
      * ((regTotal (Exp n).D (Exp n).y (Exp n).f (Exp n).θ (fun _ _ => 1)
          (hajekMean (Exp n).D (Exp n).y (Exp n).f (Exp n).θ (d n)) (d n) ω
        - diffTotal (Exp n).D (Exp n).y (Exp n).f (Exp n).θ
            (fun i e => muTrue (Exp n).y (d n) * (fun _ _ => (1 : ℝ)) i e) (d n) ω)
        / (Exp n).N)
      = Real.sqrt (Exp n).N
        * (hajekMean (Exp n).D (Exp n).y (Exp n).f (Exp n).θ (d n) ω - muTrue (Exp n).y (d n)
          - htMean (Exp n).D (fun i e => (Exp n).y i e - muTrue (Exp n).y (d n))
              (Exp n).f (Exp n).θ (d n) ω) := by
    intro n hn ω
    have hn' : (Fintype.card (Exp n).ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [← card_mul_hajekMean_eq_regTotal _ _ _ _ _ (hpos n), diffTotal_eq_resid]
    simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, htMean,
      Experiment.N]
    congr 1
    field_simp
    ring
  intro ε hε
  refine (h ε hε).congr' ?_
  filter_upwards [hN.eventually_ne_atTop 0] with n hn
  simp only [key n hn]

end Regression

/-! ### §7: the linearized variance estimators -/

section QForm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A [quadratic form](goal) in [a vector `a`](hyp:a) with [diagonal coefficients `α`](hyp:α)
and, for each ordered pair `i ≠ j`, [coefficients `β`, `γ`, `η`](hyp:β,γ,η) on `aᵢaⱼ`, `aᵢ²`
and `aⱼ²`. The §5 variance estimator and its Young correction are of this form in the observed
outcomes (`htVarEst_eq_qform`, `htA2_eq_qform`). -/
noncomputable def qform (α : ι → ℝ) (β γ η : ι → ι → ℝ) (a : ι → ℝ) : ℝ :=
  ∑ i, α i * a i ^ 2
    + ∑ i, ∑ j ∈ univ.erase i, (β i j * (a i * a j) + γ i j * a i ^ 2 + η i j * a j ^ 2)

private lemma sum_shift {κ : Type*} (s : Finset κ) (L A B C : κ → ℝ) (δ : ℝ)
    (h : ∀ k ∈ s, L k = (1 + δ) * A k - δ * B k + (δ + δ ^ 2) * C k) :
    ∑ k ∈ s, L k
      = (1 + δ) * ∑ k ∈ s, A k - δ * ∑ k ∈ s, B k + (δ + δ ^ 2) * ∑ k ∈ s, C k := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl h

/-- **Shifting a quadratic form.** For [a quadratic form](hyp:α,β,γ,η), [vectors `u`,
`x`](hyp:u,x) and [a scalar `δ`](hyp:δ), [`Q(u − δx) = (1 + δ) Q(u) − δ Q(u + x) +
(δ + δ²) Q(x)`](goal). -/
theorem qform_shift (α : ι → ℝ) (β γ η : ι → ι → ℝ) (u x : ι → ℝ) (δ : ℝ) :
    qform α β γ η (fun i => u i - δ * x i)
      = (1 + δ) * qform α β γ η u - δ * qform α β γ η (fun i => u i + x i)
        + (δ + δ ^ 2) * qform α β γ η x := by
  have h1 : ∑ i, α i * (u i - δ * x i) ^ 2 = (1 + δ) * ∑ i, α i * u i ^ 2
      - δ * ∑ i, α i * (u i + x i) ^ 2 + (δ + δ ^ 2) * ∑ i, α i * x i ^ 2 :=
    sum_shift _ _ _ _ _ δ fun i _ => by ring
  have h2 : ∑ i, ∑ j ∈ univ.erase i, (β i j * ((u i - δ * x i) * (u j - δ * x j))
        + γ i j * (u i - δ * x i) ^ 2 + η i j * (u j - δ * x j) ^ 2)
      = (1 + δ) * ∑ i, ∑ j ∈ univ.erase i,
          (β i j * (u i * u j) + γ i j * u i ^ 2 + η i j * u j ^ 2)
        - δ * ∑ i, ∑ j ∈ univ.erase i, (β i j * ((u i + x i) * (u j + x j))
            + γ i j * (u i + x i) ^ 2 + η i j * (u j + x j) ^ 2)
        + (δ + δ ^ 2) * ∑ i, ∑ j ∈ univ.erase i,
          (β i j * (x i * x j) + γ i j * x i ^ 2 + η i j * x j ^ 2) :=
    sum_shift _ _ _ _ _ δ fun i _ => sum_shift _ _ _ _ _ δ fun j _ => by ring
  simp only [qform]
  rw [h1, h2]
  ring

/-- **Bounding a quadratic form.** For [a quadratic form](hyp:α,β,γ,η) and [a vector with
`|aᵢ| ≤ A`](hyp:a,A,ha), [`|Q(a)| ≤ A² (∑ᵢ |αᵢ| + ∑_{i≠j} (|βᵢⱼ| + |γᵢⱼ| + |ηᵢⱼ|))`](goal). -/
theorem abs_qform_le (α : ι → ℝ) (β γ η : ι → ι → ℝ) (a : ι → ℝ) {A : ℝ}
    (ha : ∀ i, |a i| ≤ A) :
    |qform α β γ η a|
      ≤ A ^ 2 * (∑ i, |α i| + ∑ i, ∑ j ∈ univ.erase i, (|β i j| + |γ i j| + |η i j|)) := by
  have hA2 : ∀ i j, |a i * a j| ≤ A ^ 2 := fun i j => by
    rw [abs_mul, sq]
    exact mul_le_mul (ha i) (ha j) (abs_nonneg _) ((abs_nonneg _).trans (ha i))
  have hsq : ∀ i, |a i ^ 2| ≤ A ^ 2 := fun i => by rw [sq]; exact hA2 i i
  have h1 : |∑ i, α i * a i ^ 2| ≤ ∑ i, |α i| * A ^ 2 :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hsq i) (abs_nonneg _))
  have h2 : |∑ i, ∑ j ∈ univ.erase i,
        (β i j * (a i * a j) + γ i j * a i ^ 2 + η i j * a j ^ 2)|
      ≤ ∑ i, ∑ j ∈ univ.erase i, (|β i j| + |γ i j| + |η i j|) * A ^ 2 :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
        calc |β i j * (a i * a j) + γ i j * a i ^ 2 + η i j * a j ^ 2|
            ≤ |β i j * (a i * a j)| + |γ i j * a i ^ 2| + |η i j * a j ^ 2| :=
              (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
          _ ≤ |β i j| * A ^ 2 + |γ i j| * A ^ 2 + |η i j| * A ^ 2 := by
              have := mul_le_mul_of_nonneg_left (hA2 i j) (abs_nonneg (β i j))
              have := mul_le_mul_of_nonneg_left (hsq i) (abs_nonneg (γ i j))
              have := mul_le_mul_of_nonneg_left (hsq j) (abs_nonneg (η i j))
              rw [abs_mul (β i j), abs_mul (γ i j), abs_mul (η i j)]
              linarith
          _ = (|β i j| + |γ i j| + |η i j|) * A ^ 2 := by ring))
  unfold qform
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ _ := add_le_add h1 h2
    _ = _ := by simp only [← Finset.sum_mul]; ring

end QForm

section LinVar

open FiniteDesign

variable {Ω : Type*} [Fintype Ω] {ι Θ Δ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq Δ]
  (D : FiniteDesign Ω) (f : Ω → Θ → Δ) (θ : ι → Θ)

/-- The [diagonal coefficients of `V̂`](goal) at [an assignment](hyp:z) and [exposure](hyp:d):
`αᵢ = 1(Dᵢ = d)(1 − πᵢ)/πᵢ²`. -/
noncomputable def vAlpha (d : Δ) (z : Ω) (i : ι) : ℝ :=
  expoInd f θ i d z * (1 - prop D f θ i d) / prop D f θ i d ^ 2

/-- The [off-diagonal coefficients of `V̂`](goal) at [an assignment](hyp:z) and
[exposure](hyp:d): `βᵢⱼ = 1(Dᵢ = d)1(Dⱼ = d)((πᵢⱼ − πᵢπⱼ)/πᵢⱼ)/(πᵢπⱼ)`. -/
noncomputable def vBeta (d : Δ) (z : Ω) (i j : ι) : ℝ :=
  expoInd f θ i d z * expoInd f θ j d z
    * ((propPairSame D f θ i j d - prop D f θ i d * prop D f θ j d) / propPairSame D f θ i j d)
    / (prop D f θ i d * prop D f θ j d)

/-- The [coefficients of `Â₂` on `Yᵢ²`](goal): `1(πᵢⱼ = 0) 1(Dᵢ = d)/(2πᵢ)`. -/
noncomputable def aGamma (d : Δ) (z : Ω) (i j : ι) : ℝ :=
  (if propPairSame D f θ i j d = 0 then (1 : ℝ) else 0) * expoInd f θ i d z
    / (2 * prop D f θ i d)

/-- The [coefficients of `Â₂` on `Yⱼ²`](goal): `1(πᵢⱼ = 0) 1(Dⱼ = d)/(2πⱼ)`. -/
noncomputable def aEta (d : Δ) (z : Ω) (i j : ι) : ℝ :=
  (if propPairSame D f θ i j d = 0 then (1 : ℝ) else 0) * expoInd f θ j d z
    / (2 * prop D f θ j d)

/-- [The §5 variance estimator is a quadratic form in the observed outcomes](goal), for
[outcomes](hyp:y), [an exposure](hyp:d) and [an assignment](hyp:z). -/
theorem htVarEst_eq_qform (y : ι → Δ → ℝ) (d : Δ) (z : Ω) :
    htVarEst D y f θ d z
      = qform (vAlpha D f θ d z) (vBeta D f θ d z) 0 0 (fun i => Yobs y f θ i z) := by
  simp only [htVarEst, qform, vAlpha, vBeta, Pi.zero_apply, zero_mul, add_zero]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by ring
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- [The Young correction `Â₂` is a quadratic form in the observed outcomes](goal), for
[outcomes](hyp:y), [an exposure](hyp:d) and [an assignment](hyp:z). -/
theorem htA2_eq_qform (y : ι → Δ → ℝ) (d : Δ) (z : Ω) :
    htA2 D y f θ d z
      = qform 0 0 (aGamma D f θ d z) (aEta D f θ d z) (fun i => Yobs y f θ i z) := by
  simp only [htA2, qform, aGamma, aEta, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    zero_add]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- [A&S's variance estimator for the exposure-`d` total with the Young correction](goal),
`V̂(ŷᵀ(d)) + Â₂(d)` (§5, Proposition 5.2), for [a design and exposure model](hyp:D,y,f,θ), [an
exposure](hyp:d) and [an assignment](hyp:z). It is conservative
(`E_htVarEst_add_htA2_ge`). -/
noncomputable def htVarEstA (D : FiniteDesign Ω) (y : ι → Δ → ℝ) (f : Ω → Θ → Δ) (θ : ι → Θ)
    (d : Δ) (z : Ω) : ℝ :=
  htVarEst D y f θ d z + htA2 D y f θ d z

/-- **Shifting the residuals.** For [outcomes `u`, covariates `x`](hyp:u,x) and [a
scalar `δ`](hyp:δ), [`V̂_A(u − δx) = (1 + δ) V̂_A(u) − δ V̂_A(u + x) + (δ + δ²) V̂_A(x)`](goal)
at every assignment: the estimator is a quadratic form in the observed outcomes. -/
theorem htVarEstA_shift (u x : ι → Δ → ℝ) (δ : ℝ) (d : Δ) (z : Ω) :
    htVarEstA D (fun i e => u i e - δ * x i e) f θ d z
      = (1 + δ) * htVarEstA D u f θ d z - δ * htVarEstA D (fun i e => u i e + x i e) f θ d z
        + (δ + δ ^ 2) * htVarEstA D x f θ d z := by
  unfold htVarEstA
  rw [htVarEst_eq_qform, htVarEst_eq_qform, htVarEst_eq_qform, htVarEst_eq_qform,
    htA2_eq_qform, htA2_eq_qform, htA2_eq_qform, htA2_eq_qform]
  have e1 : (fun i => Yobs (fun i e => u i e - δ * x i e) f θ i z)
      = fun i => Yobs u f θ i z - δ * Yobs x f θ i z := rfl
  have e2 : (fun i => Yobs (fun i e => u i e + x i e) f θ i z)
      = fun i => Yobs u f θ i z + Yobs x f θ i z := rfl
  rw [e1, e2, qform_shift, qform_shift]
  ring

/-! Coefficient bounds in the `Experiment` setting. -/

omit [Fintype Ω] [Fintype ι] [DecidableEq ι] in
/-- [An exposure indicator lies in `[−1, 1]`](goal), for [a unit](hyp:i), [an exposure](hyp:d)
and [an assignment](hyp:z). -/
lemma abs_expoInd_le (i : ι) (d : Δ) (z : Ω) : |expoInd f θ i d z| ≤ 1 := by
  have h0 : 0 ≤ expoInd f θ i d z := FiniteDesign.ind_nonneg _ _
  have h1 : expoInd f θ i d z ≤ 1 := FiniteDesign.ind_le_one _ _
  exact abs_le.2 ⟨by linarith, h1⟩

omit [Fintype ι] [DecidableEq ι] in
/-- [`|αᵢ| ≤ c₂²`](goal) when [`|1/πᵢ(d)| ≤ c₂`](hyp:c2,hπ). -/
lemma abs_vAlpha_le (d : Δ) (z : Ω) (i : ι) {c2 : ℝ}
    (hπ : |1 / prop D f θ i d| ≤ c2) : |vAlpha D f θ d z i| ≤ c2 ^ 2 := by
  have hp0 : 0 ≤ prop D f θ i d := D.Pr_nonneg _
  have hp1 : prop D f θ i d ≤ 1 := D.Pr_le_one _
  have e : vAlpha D f θ d z i
      = expoInd f θ i d z * (1 - prop D f θ i d) * (1 / prop D f θ i d) ^ 2 := by
    unfold vAlpha; ring
  rw [e, abs_mul, abs_mul, abs_pow]
  have h1 : |1 - prop D f θ i d| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  calc |expoInd f θ i d z| * |1 - prop D f θ i d| * |1 / prop D f θ i d| ^ 2
      ≤ 1 * 1 * c2 ^ 2 := by
        gcongr
        · exact abs_expoInd_le f θ i d z
    _ = c2 ^ 2 := by ring

/-- [`|βᵢⱼ| ≤ gᵢⱼ (1 + c₃) c₂²`](goal), for [an experiment](hyp:E) at [an assignment](hyp:z) and
[exposure](hyp:d), [units](hyp:i,j) with [`|1/πᵢ|, |1/πⱼ| ≤ c₂`](hyp:c2,hc2,hπi,hπj) and
[`|1/πᵢⱼ| ≤ c₃`](hyp:c3,hj): the coefficient vanishes when the two exposure indicators are
uncorrelated. -/
lemma abs_vBeta_le (E : Experiment) (d : E.Δ) (z : E.Ω) (i j : E.ι) {c2 c3 : ℝ}
    (hc2 : 0 ≤ c2) (hπi : |1 / prop E.D E.f E.θ i d| ≤ c2)
    (hπj : |1 / prop E.D E.f E.θ j d| ≤ c2)
    (hj : |1 / propPairSame E.D E.f E.θ i j d| ≤ c3) :
    |vBeta E.D E.f E.θ d z i j| ≤ E.gdep d i j * ((1 + c3) * c2 ^ 2) := by
  unfold Experiment.gdep
  split_ifs with hcov
  · rw [Cov_expoInd_same, sub_eq_zero] at hcov
    simp [vBeta, hcov]
  · rw [one_mul]
    have e : vBeta E.D E.f E.θ d z i j = expoInd E.f E.θ i d z * expoInd E.f E.θ j d z
        * ((propPairSame E.D E.f E.θ i j d - prop E.D E.f E.θ i d * prop E.D E.f E.θ j d)
          / propPairSame E.D E.f E.θ i j d)
        * (1 / prop E.D E.f E.θ i d) * (1 / prop E.D E.f E.θ j d) := by
      unfold vBeta; ring
    have hpi0 : 0 ≤ prop E.D E.f E.θ i d := E.D.Pr_nonneg _
    have hpi1 : prop E.D E.f E.θ i d ≤ 1 := E.D.Pr_le_one _
    have hpj0 : 0 ≤ prop E.D E.f E.θ j d := E.D.Pr_nonneg _
    have hpj1 : prop E.D E.f E.θ j d ≤ 1 := E.D.Pr_le_one _
    have hw : |(propPairSame E.D E.f E.θ i j d - prop E.D E.f E.θ i d * prop E.D E.f E.θ j d)
        / propPairSame E.D E.f E.θ i j d| ≤ 1 + c3 := by
      rw [sub_div]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rcases eq_or_ne (propPairSame E.D E.f E.θ i j d) 0 with h | h
        · rw [h, div_zero, abs_zero]; norm_num
        · rw [div_self h, abs_one]
      · rw [div_eq_mul_one_div, abs_mul]
        have hp : |prop E.D E.f E.θ i d * prop E.D E.f E.θ j d| ≤ 1 := by
          rw [abs_mul, abs_of_nonneg hpi0, abs_of_nonneg hpj0]
          exact mul_le_one₀ hpi1 hpj0 hpj1
        calc _ ≤ 1 * c3 := mul_le_mul hp hj (abs_nonneg _) zero_le_one
          _ = c3 := one_mul _
    rw [e, abs_mul, abs_mul, abs_mul, abs_mul]
    calc |expoInd E.f E.θ i d z| * |expoInd E.f E.θ j d z|
          * |(propPairSame E.D E.f E.θ i j d - prop E.D E.f E.θ i d * prop E.D E.f E.θ j d)
            / propPairSame E.D E.f E.θ i j d|
          * |1 / prop E.D E.f E.θ i d| * |1 / prop E.D E.f E.θ j d|
        ≤ 1 * 1 * (1 + c3) * c2 * c2 := by
          have := abs_expoInd_le E.f E.θ i d z
          have := abs_expoInd_le E.f E.θ j d z
          have hc3 : 0 ≤ c3 := (abs_nonneg _).trans hj
          gcongr
      _ = (1 + c3) * c2 ^ 2 := by ring

/-- [`|γᵢⱼ| ≤ gᵢⱼ c₂/2`](goal), for [an experiment](hyp:E) at [an assignment](hyp:z) and
[exposure](hyp:d), [units](hyp:i,j) with [positive](hyp:hpi,hpj) exposure probabilities and
[`|1/πᵢ| ≤ c₂`](hyp:c2,hc2,hπ): a zero joint probability makes the pair dependent. -/
lemma abs_aGamma_le (E : Experiment) (d : E.Δ) (z : E.Ω) (i j : E.ι)
    (hpi : 0 < prop E.D E.f E.θ i d) (hpj : 0 < prop E.D E.f E.θ j d) {c2 : ℝ} (hc2 : 0 ≤ c2)
    (hπ : |1 / prop E.D E.f E.θ i d| ≤ c2) :
    |aGamma E.D E.f E.θ d z i j| ≤ E.gdep d i j * (c2 / 2) := by
  unfold aGamma
  split_ifs with h0
  · have hg : E.gdep d i j = 1 := by
      unfold Experiment.gdep
      rw [if_neg]
      rw [Cov_expoInd_same, h0]
      have := mul_pos hpi hpj
      linarith
    rw [hg, one_mul, one_mul, div_eq_mul_one_div, abs_mul]
    have e : |1 / (2 * prop E.D E.f E.θ i d)| = |1 / prop E.D E.f E.θ i d| / 2 := by
      rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]; field_simp
    rw [e]
    calc |expoInd E.f E.θ i d z| * (|1 / prop E.D E.f E.θ i d| / 2) ≤ 1 * (c2 / 2) := by
          have := abs_expoInd_le E.f E.θ i d z
          gcongr
      _ = c2 / 2 := one_mul _
  · simp only [zero_mul, zero_div, abs_zero]
    exact mul_nonneg (gdep_nonneg _ _ _ _) (by positivity)

/-- [`|ηᵢⱼ| ≤ gᵢⱼ c₂/2`](goal), for [an experiment](hyp:E) at [an assignment](hyp:z) and
[exposure](hyp:d), [units](hyp:i,j) with [positive](hyp:hpi,hpj) exposure probabilities and
[`|1/πⱼ| ≤ c₂`](hyp:c2,hc2,hπ). -/
lemma abs_aEta_le (E : Experiment) (d : E.Δ) (z : E.Ω) (i j : E.ι)
    (hpi : 0 < prop E.D E.f E.θ i d) (hpj : 0 < prop E.D E.f E.θ j d) {c2 : ℝ} (hc2 : 0 ≤ c2)
    (hπ : |1 / prop E.D E.f E.θ j d| ≤ c2) :
    |aEta E.D E.f E.θ d z i j| ≤ E.gdep d i j * (c2 / 2) := by
  unfold aEta
  split_ifs with h0
  · have hg : E.gdep d i j = 1 := by
      unfold Experiment.gdep
      rw [if_neg]
      rw [Cov_expoInd_same, h0]
      have := mul_pos hpi hpj
      linarith
    rw [hg, one_mul, one_mul, div_eq_mul_one_div, abs_mul]
    have e : |1 / (2 * prop E.D E.f E.θ j d)| = |1 / prop E.D E.f E.θ j d| / 2 := by
      rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]; field_simp
    rw [e]
    calc |expoInd E.f E.θ j d z| * (|1 / prop E.D E.f E.θ j d| / 2) ≤ 1 * (c2 / 2) := by
          have := abs_expoInd_le E.f E.θ j d z
          gcongr
      _ = c2 / 2 := one_mul _
  · simp only [zero_mul, zero_div, abs_zero]
    exact mul_nonneg (gdep_nonneg _ _ _ _) (by positivity)

/-- **A deterministic bound on the variance estimator.** For [an experiment](hyp:E) at
[exposure `d`](hyp:d) with [positive](hyp:hpos) exposure probabilities, [inverse marginal
probabilities bounded by `c₂`](hyp:c2,hc2,hπ), [inverse joint probabilities bounded by
`c₃`](hyp:c3,hc3,hj) and [dependency degree `∑ᵢ ∑ⱼ gᵢⱼ ≤ K N`](hyp:K,hdeg), and for [outcomes
`w` bounded by `A`](hyp:w,A,hw), [`|V̂_A(w)| ≤ A² (c₂² + ((1 + c₃) c₂² + c₂) K) N` at every
assignment](goal) [`z`](hyp:z). -/
theorem abs_htVarEstA_le (E : Experiment) (d : E.Δ) (hpos : ∀ i, 0 < prop E.D E.f E.θ i d)
    {c2 c3 K A : ℝ} (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3)
    (hπ : ∀ i, |1 / prop E.D E.f E.θ i d| ≤ c2)
    (hj : ∀ i j, |1 / propPairSame E.D E.f E.θ i j d| ≤ c3)
    (hdeg : ∑ i, ∑ j, gAS E i j ≤ K * E.N)
    (w : E.ι → E.Δ → ℝ) (hw : ∀ i e, |w i e| ≤ A) (z : E.Ω) :
    |htVarEstA E.D w E.f E.θ d z|
      ≤ A ^ 2 * ((c2 ^ 2 + ((1 + c3) * c2 ^ 2 + c2) * K) * E.N) := by
  have hS : ∑ i, ∑ j ∈ univ.erase i, E.gdep d i j ≤ K * E.N := (sum_gdep_le E d).trans hdeg
  have hS0 : 0 ≤ ∑ i, ∑ j ∈ univ.erase i, E.gdep d i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => gdep_nonneg _ _ _ _
  have ha : ∀ i, |Yobs w E.f E.θ i z| ≤ A := fun i => hw i (expo E.f E.θ i z)
  have hA : 0 ≤ A ^ 2 := sq_nonneg A
  have h1 := abs_qform_le (vAlpha E.D E.f E.θ d z) (vBeta E.D E.f E.θ d z) 0 0 _ ha
  have h2 := abs_qform_le 0 0 (aGamma E.D E.f E.θ d z) (aEta E.D E.f E.θ d z) _ ha
  have m1 : ∑ i, |vAlpha E.D E.f E.θ d z i| + ∑ i, ∑ j ∈ univ.erase i,
        (|vBeta E.D E.f E.θ d z i j| + |(0 : E.ι → E.ι → ℝ) i j| + |(0 : E.ι → E.ι → ℝ) i j|)
      ≤ c2 ^ 2 * E.N + (1 + c3) * c2 ^ 2 * (K * E.N) := by
    simp only [Pi.zero_apply, abs_zero, add_zero]
    refine add_le_add ?_ ?_
    · calc ∑ i, |vAlpha E.D E.f E.θ d z i| ≤ ∑ _i : E.ι, c2 ^ 2 :=
            Finset.sum_le_sum fun i _ => abs_vAlpha_le E.D E.f E.θ d z i (hπ i)
        _ = c2 ^ 2 * E.N := by simp [Experiment.N, mul_comm]
    · calc ∑ i, ∑ j ∈ univ.erase i, |vBeta E.D E.f E.θ d z i j|
          ≤ ∑ i, ∑ j ∈ univ.erase i, E.gdep d i j * ((1 + c3) * c2 ^ 2) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
              abs_vBeta_le E d z i j hc2 (hπ i) (hπ j) (hj i j)
        _ = (1 + c3) * c2 ^ 2 * ∑ i, ∑ j ∈ univ.erase i, E.gdep d i j := by
            simp only [← Finset.sum_mul]; ring
        _ ≤ (1 + c3) * c2 ^ 2 * (K * E.N) := mul_le_mul_of_nonneg_left hS (by positivity)
  have m2 : ∑ i, |(0 : E.ι → ℝ) i| + ∑ i, ∑ j ∈ univ.erase i,
        (|(0 : E.ι → E.ι → ℝ) i j| + |aGamma E.D E.f E.θ d z i j| + |aEta E.D E.f E.θ d z i j|)
      ≤ c2 * (K * E.N) := by
    simp only [Pi.zero_apply, abs_zero, Finset.sum_const_zero, zero_add]
    calc ∑ i, ∑ j ∈ univ.erase i, (|aGamma E.D E.f E.θ d z i j| + |aEta E.D E.f E.θ d z i j|)
        ≤ ∑ i, ∑ j ∈ univ.erase i, E.gdep d i j * c2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
            have := abs_aGamma_le E d z i j (hpos i) (hpos j) hc2 (hπ i)
            have := abs_aEta_le E d z i j (hpos i) (hpos j) hc2 (hπ j)
            linarith
      _ = c2 * ∑ i, ∑ j ∈ univ.erase i, E.gdep d i j := by
          simp only [← Finset.sum_mul]; ring
      _ ≤ c2 * (K * E.N) := mul_le_mul_of_nonneg_left hS hc2
  unfold htVarEstA
  rw [htVarEst_eq_qform, htA2_eq_qform]
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ _ := add_le_add h1 h2
    _ ≤ A ^ 2 * (c2 ^ 2 * E.N + (1 + c3) * c2 ^ 2 * (K * E.N)) + A ^ 2 * (c2 * (K * E.N)) :=
        add_le_add (mul_le_mul_of_nonneg_left m1 hA) (mul_le_mul_of_nonneg_left m2 hA)
    _ = _ := by ring

variable (Exp : ℕ → Experiment)

/-- **§7: the linearized variance estimator is asymptotically the fixed-residual one.** Along
[a sequence of experiments](hyp:Exp) at [exposure `d`](hyp:d) with [positive](hyp:hpos)
exposure probabilities, [inverse marginal probabilities bounded by `c₂`](hyp:c2,hc2,hπ),
[inverse joint probabilities bounded by `c₃`](hyp:c3,hc3,hj) and [dependency degree
`∑ᵢ ∑ⱼ gᵢⱼ ≤ K N`](hyp:K,hK,hdeg), for [outcomes `u` bounded by `c_u`](hyp:u,cu,hcu,hu),
[covariates `x` bounded by `c_x`](hyp:x,cx,hcx,hx) and [coefficients `ξ*_n` bounded by
`c_ξ`](hyp:ξs,cξ,hcξ,hξs): if [`ξ̂ → ξ*` in probability](hyp:ξ,hξ), then
[`(V̂_A(u − ξ̂ x) − V̂_A(u − ξ* x))/N → 0` in probability](goal). Since `V̂_A/N²` estimates the
variance of a mean, which is of order `1/N`, plugging in the estimated residuals changes the
variance estimate by `o_p(1/N)`. The fixed-residual estimator is conservative
(`E_resid_varEst_ge`), so the linearized estimator is asymptotically conservative; it is not
consistent in general, because the fixed-residual one is not. -/
theorem linearized_varEst_equiv (d : ∀ n, (Exp n).Δ) (u x : ∀ n, (Exp n).ι → (Exp n).Δ → ℝ)
    (ξ : ∀ n, (Exp n).Ω → ℝ) (ξs : ℕ → ℝ)
    (hpos : ∀ n i, 0 < prop (Exp n).D (Exp n).f (Exp n).θ i (d n))
    {cu cx cξ c2 c3 K : ℝ} (hcu : 0 ≤ cu) (hcx : 0 ≤ cx) (hcξ : 0 ≤ cξ) (hc2 : 0 ≤ c2)
    (hc3 : 0 ≤ c3) (hK : 0 ≤ K)
    (hu : ∀ n i e, |u n i e| ≤ cu) (hx : ∀ n i e, |x n i e| ≤ cx) (hξs : ∀ n, |ξs n| ≤ cξ)
    (hπ : ∀ n i, |1 / prop (Exp n).D (Exp n).f (Exp n).θ i (d n)| ≤ c2)
    (hj : ∀ n i j, |1 / propPairSame (Exp n).D (Exp n).f (Exp n).θ i j (d n)| ≤ c3)
    (hdeg : ∀ n, ∑ i, ∑ j, gAS (Exp n) i j ≤ K * (Exp n).N)
    (hξ : TendstoInProb (fun n => (Exp n).D) ξ ξs) :
    TendstoInProb (fun n => (Exp n).D)
      (fun n z => (htVarEstA (Exp n).D (fun i e => u n i e - ξ n z * x n i e) (Exp n).f
            (Exp n).θ (d n) z
          - htVarEstA (Exp n).D (fun i e => u n i e - ξs n * x n i e) (Exp n).f
            (Exp n).θ (d n) z) / (Exp n).N)
      (fun _ => 0) := by
  set A : ℝ := cu + cξ * cx + cx with hAdef
  set C0 : ℝ := c2 ^ 2 + ((1 + c3) * c2 ^ 2 + c2) * K with hC0def
  have hC0 : 0 ≤ C0 := by positivity
  have hA2 : 0 ≤ A ^ 2 := sq_nonneg A
  have hδ : TendstoInProb (fun n => (Exp n).D) (fun n z => ξ n z - ξs n) (fun _ => 0) :=
    fun ε hε => by simpa using hξ ε hε
  refine tendstoInProb_of_abs_le _ _ _ (M := 3 * (A ^ 2 * C0)) (by positivity)
    (fun n z => ?_) hδ
  have hux : ∀ i e, |ξs n * x n i e| ≤ cξ * cx := fun i e => by
    rw [abs_mul]; exact mul_le_mul (hξs n) (hx n i e) (abs_nonneg _) hcξ
  have hU : ∀ i e, |u n i e - ξs n * x n i e| ≤ A := fun i e => by
    have := (abs_sub _ _).trans (add_le_add (hu n i e) (hux i e)); linarith
  have hUx : ∀ i e, |(u n i e - ξs n * x n i e) + x n i e| ≤ A := fun i e => by
    have := (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans
      (add_le_add (hu n i e) (hux i e))) (hx n i e))
    linarith
  have hX : ∀ i e, |x n i e| ≤ A := fun i e => by
    have := hx n i e; have := mul_nonneg hcξ hcx; linarith
  have bnd := fun (w : (Exp n).ι → (Exp n).Δ → ℝ) (hw : ∀ i e, |w i e| ≤ A) =>
    abs_htVarEstA_le (Exp n) (d n) (hpos n) hc2 hc3 (hπ n) (hj n) (hdeg n) w hw z
  have hfun : (fun i e => u n i e - ξ n z * x n i e)
      = fun i e => (u n i e - ξs n * x n i e) - (ξ n z - ξs n) * x n i e := by
    funext i e; ring
  rw [hfun, htVarEstA_shift]
  set δ := ξ n z - ξs n
  set VU := htVarEstA (Exp n).D (fun i e => u n i e - ξs n * x n i e) (Exp n).f (Exp n).θ (d n) z
  set VUx := htVarEstA (Exp n).D (fun i e => (u n i e - ξs n * x n i e) + x n i e) (Exp n).f
    (Exp n).θ (d n) z
  set VX := htVarEstA (Exp n).D (x n) (Exp n).f (Exp n).θ (d n) z
  have b1 : |VU| ≤ A ^ 2 * (C0 * (Exp n).N) := bnd _ hU
  have b2 : |VUx| ≤ A ^ 2 * (C0 * (Exp n).N) := bnd _ hUx
  have b3 : |VX| ≤ A ^ 2 * (C0 * (Exp n).N) := bnd _ hX
  have e : (1 + δ) * VU - δ * VUx + (δ + δ ^ 2) * VX - VU
      = δ * (VU - VUx + VX) + δ ^ 2 * VX := by ring
  rw [e]
  rcases eq_or_lt_of_le (Nat.cast_nonneg (Exp n).N : (0 : ℝ) ≤ (Exp n).N) with h0 | hN
  · rw [← h0, div_zero, abs_zero]; positivity
  · rw [abs_div, abs_of_pos hN, div_le_iff₀ hN]
    have hB : 0 ≤ A ^ 2 * (C0 * (Exp n).N) := by positivity
    have hsum : |VU - VUx + VX| ≤ 3 * (A ^ 2 * (C0 * (Exp n).N)) := by
      have := (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add b1 b2)) b3)
      linarith
    calc |δ * (VU - VUx + VX) + δ ^ 2 * VX|
        ≤ |δ| * |VU - VUx + VX| + δ ^ 2 * |VX| := by
          refine (abs_add_le _ _).trans (le_of_eq ?_)
          rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg δ)]
      _ ≤ |δ| * (3 * (A ^ 2 * (C0 * (Exp n).N))) + δ ^ 2 * (A ^ 2 * (C0 * (Exp n).N)) := by
          gcongr
      _ ≤ 3 * (A ^ 2 * C0) * (|δ| + δ ^ 2) * (Exp n).N := by
          have : 0 ≤ δ ^ 2 * (A ^ 2 * (C0 * (Exp n).N)) := by positivity
          nlinarith

/-- **§7.2: the linearized variance estimator of the Hájek estimator.** Along [a sequence of
experiments](hyp:Exp) whose [population grows](hyp:hN), at [exposure `d`](hyp:d) with
[positive](hyp:hpos) exposure probabilities, [outcomes bounded by `c₁`](hyp:c1,hc1,hy),
[inverse marginal and joint probabilities bounded by `c₂` and
`c₃`](hyp:c2,c3,hc2,hc3,hπ,hj) and [dependency degree `∑ᵢ ∑ⱼ gᵢⱼ ≤ K N`](hyp:K,hK,hdeg),
[the estimator with residuals `yᵢ − μ̂_H(d)` differs from the one with `yᵢ − μ(d)` by
`o_p(N)`](goal). -/
theorem hajek_linearized_varEst (d : ∀ n, (Exp n).Δ)
    (hpos : ∀ n i, 0 < prop (Exp n).D (Exp n).f (Exp n).θ i (d n))
    {c1 c2 c3 K : ℝ} (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3) (hK : 0 ≤ K)
    (hy : ∀ n i e, |(Exp n).y i e| ≤ c1)
    (hπ : ∀ n i, |1 / prop (Exp n).D (Exp n).f (Exp n).θ i (d n)| ≤ c2)
    (hj : ∀ n i j, |1 / propPairSame (Exp n).D (Exp n).f (Exp n).θ i j (d n)| ≤ c3)
    (hN : Tendsto (fun n => (Exp n).N) atTop atTop)
    (hdeg : ∀ n, ∑ i, ∑ j, gAS (Exp n) i j ≤ K * (Exp n).N) :
    TendstoInProb (fun n => (Exp n).D)
      (fun n z => (htVarEstA (Exp n).D
            (fun i e => (Exp n).y i e - hajekMean (Exp n).D (Exp n).y (Exp n).f (Exp n).θ (d n) z)
            (Exp n).f (Exp n).θ (d n) z
          - htVarEstA (Exp n).D (fun i e => (Exp n).y i e - muTrue (Exp n).y (d n))
            (Exp n).f (Exp n).θ (d n) z) / (Exp n).N)
      (fun _ => 0) := by
  have hcons := hajekMean_consistent Exp d (fun n i => (hpos n i).ne') hc1 hc2
    (fun n i => hy n i _) hπ hN (hdep_of_hdeg Exp hdeg hN)
  have h := linearized_varEst_equiv Exp d (fun n => (Exp n).y) (fun _ _ _ => 1)
    (fun n => hajekMean (Exp n).D (Exp n).y (Exp n).f (Exp n).θ (d n))
    (fun n => muTrue (Exp n).y (d n)) hpos hc1 zero_le_one hc1 hc2 hc3 hK hy
    (fun _ _ _ => by simp) (fun n => abs_muTrue_le _ _ hc1 (fun i => hy n i _)) hπ hj hdeg hcons
  simpa only [mul_one] using h

end LinVar

/-! ### Satisfiability witness: independent fair coins -/

section Witness

open FiniteDesign
open ExperimentLib.Witness.AronowSamii
open ExperimentLib.Witness.Deps (fair)

/-- [Every joint exposure probability of the coin experiments is at least `1/4`](goal), for
[`n` units](hyp:n), [units](hyp:i,j) and [an exposure](hyp:d). -/
lemma propPairSame_coin_ge (n : ℕ) (i j : Fin n) (d : Bool) :
    1 / 4 ≤ propPairSame (coinExp n).D (coinExp n).f (coinExp n).θ i j d := by
  by_cases hij : i = j
  · subst hij
    rw [propPairSame_self, prop_coin]; norm_num
  · have e : propPairSame (coinExp n).D (coinExp n).f (coinExp n).θ i j d
        = (fair n).Pr (fun z => z i = d ∧ z j = d) := by
      unfold propPairSame FiniteDesign.Pr
      refine (fair n).E_congr fun z => ?_
      unfold expoInd FiniteDesign.ind expo
      by_cases h1 : z i = d <;> by_cases h2 : z j = d <;> simp [h1, h2]
    rw [e, ExperimentLib.Witness.Deps.pr_pair n hij, ExperimentLib.Witness.Deps.pr_coord,
      ExperimentLib.Witness.Deps.pr_coord]; norm_num

/-- [`|1/πᵢⱼ(d)| ≤ 4` in the coin experiments](goal), for [`n` units](hyp:n), [units](hyp:i,j)
and [an exposure](hyp:d). -/
lemma abs_inv_propPairSame_coin (n : ℕ) (i j : Fin n) (d : Bool) :
    |1 / propPairSame (coinExp n).D (coinExp n).f (coinExp n).θ i j d| ≤ 4 := by
  have h := propPairSame_coin_ge n i j d
  have hp : 0 < propPairSame (coinExp n).D (coinExp n).f (coinExp n).θ i j d :=
    lt_of_lt_of_le (by norm_num) h
  rw [abs_of_pos (one_div_pos.2 hp), div_le_iff₀ hp]
  linarith

/-- [The coin experiments have dependency degree `∑ᵢ ∑ⱼ gᵢⱼ ≤ N`](goal), for [`n`
units](hyp:n). -/
lemma hdeg_coin (n : ℕ) : ∑ i, ∑ j, gAS (coinExp n) i j ≤ 1 * (coinExp n).N := by
  rw [one_mul, N_coin]; exact sum_gAS_le n

/-- [The coin experiments' population grows](goal). -/
lemma hN_coin : Tendsto (fun n => (coinExp n).N) atTop atTop := by
  simp only [N_coin]; exact tendsto_id

/-- **`hajekEffect_consistent` is not vacuous.** Its hypotheses hold along the coin experiments
(`n` units, independent fair coins, `yᵢ(d) = 1[d]`), so [the Hájek contrast is consistent
there](goal). -/
theorem hajekEffect_consistent_witness :
    TendstoInProb (fun n => (coinExp n).D)
      (fun n => hajekEffect (coinExp n).D (coinExp n).y (coinExp n).f (coinExp n).θ true false)
      (fun n => tauTrue (coinExp n).y true false) :=
  hajekEffect_consistent coinExp (fun _ => true) (fun _ => false)
    (fun n i => by rw [prop_coin]; norm_num) (fun n i => by rw [prop_coin]; norm_num)
    (c1 := 1) (c2 := 2) zero_le_one zero_le_two (fun n i d => by cases d <;> simp)
    (fun n i => by rw [prop_coin]; norm_num) (fun n i => by rw [prop_coin]; norm_num)
    hN_coin hdep_coin

/-- **`hajek_linearization` is not vacuous.** Its hypotheses hold along the coin experiments,
so [`√N (μ̂_H − μ − ū) → 0` in probability there](goal). Its proof applies
`regTotal_asymp_equiv` with `ξ̂ = μ̂_H`, so the hypotheses of that theorem (including
`ξ̂ → ξ*` in probability) are met by a nonconstant estimated coefficient. -/
theorem hajek_linearization_witness :
    TendstoInProb (fun n => (coinExp n).D)
      (fun n ω => Real.sqrt (coinExp n).N
        * (hajekMean (coinExp n).D (coinExp n).y (coinExp n).f (coinExp n).θ true ω
            - muTrue (coinExp n).y true
          - htMean (coinExp n).D (fun i e => (coinExp n).y i e - muTrue (coinExp n).y true)
              (coinExp n).f (coinExp n).θ true ω))
      (fun _ => 0) :=
  hajek_linearization coinExp (fun _ => true) (fun n i => by rw [prop_coin]; norm_num)
    (c1 := 1) (c2 := 2) (K := 1) zero_le_one zero_le_two zero_le_one (fun n i => by simp)
    (fun n i => by rw [prop_coin]; norm_num) hN_coin hdeg_coin

/-- **`hajek_linearized_varEst` is not vacuous.** Its hypotheses hold along the coin
experiments (`c₁ = 1`, `c₂ = 2`, `c₃ = 4`, `K = 1`), so [the linearized and fixed-residual
variance estimators agree to `o_p(N)` there](goal). -/
theorem hajek_linearized_varEst_witness :
    TendstoInProb (fun n => (coinExp n).D)
      (fun n z => (htVarEstA (coinExp n).D
            (fun i e => (coinExp n).y i e
              - hajekMean (coinExp n).D (coinExp n).y (coinExp n).f (coinExp n).θ true z)
            (coinExp n).f (coinExp n).θ true z
          - htVarEstA (coinExp n).D (fun i e => (coinExp n).y i e - muTrue (coinExp n).y true)
            (coinExp n).f (coinExp n).θ true z) / (coinExp n).N)
      (fun _ => 0) :=
  hajek_linearized_varEst coinExp (fun _ => true) (fun n i => by rw [prop_coin]; norm_num)
    (c1 := 1) (c2 := 2) (c3 := 4) (K := 1) zero_le_one zero_le_two (by norm_num) zero_le_one
    (fun n i e => by cases e <;> simp) (fun n i => by rw [prop_coin]; norm_num)
    (fun n i j => abs_inv_propPairSame_coin n i j true) hN_coin hdeg_coin

/-- **`regTotal_consistent` is not vacuous.** Along the coin experiments with the intercept
covariate `x ≡ 1` and the estimated coefficient `ξ̂ = μ̂_H(true)` (random, and consistent for
`ξ* = μ(true)` by `hajekMean_consistent`), [the regression estimator divided by `N` converges in
probability to `μ(true)`](goal). -/
theorem regTotal_consistent_witness :
    TendstoInProb (fun n => (coinExp n).D)
      (fun n ω => regTotal (coinExp n).D (coinExp n).y (coinExp n).f (coinExp n).θ
          (fun _ _ => 1) (hajekMean (coinExp n).D (coinExp n).y (coinExp n).f (coinExp n).θ true)
          true ω / (coinExp n).N)
      (fun n => muTrue (coinExp n).y true) :=
  regTotal_consistent coinExp (fun _ _ _ => 1)
    (fun n => hajekMean (coinExp n).D (coinExp n).y (coinExp n).f (coinExp n).θ true)
    (fun n => muTrue (coinExp n).y true) (fun _ => true)
    (fun n i => by rw [prop_coin]; norm_num)
    (c1 := 1) (cx := 1) (cξ := 1) (c2 := 2) (K := 1) zero_le_one zero_le_one zero_le_one
    zero_le_two zero_le_one (fun n i => by simp) (fun n i => by simp)
    (fun n => abs_muTrue_le _ _ zero_le_one (fun i => by simp))
    (fun n i => by rw [prop_coin]; norm_num) hN_coin hdeg_coin
    (hajekMean_consistent coinExp (fun _ => true) (fun n i => by rw [prop_coin]; norm_num)
      (c1 := 1) (c2 := 2) zero_le_one zero_le_two (fun n i => by simp)
      (fun n i => by rw [prop_coin]; norm_num) hN_coin hdep_coin)

end Witness

end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib

@[deprecated (since := "2026-12-13")] alias aronow_samii_prop_3_1 := ae_tendsto_simSame_and_simCross
@[deprecated (since := "2026-12-13")] alias aronow_samii_prop_3_1_diag := ae_tendsto_simSame_diag
@[deprecated (since := "2026-12-13")]
alias aronow_samii_prop_3_1_infinitePi := ae_tendsto_simSame_and_simCross_infinitePi

end ExperimentLib
