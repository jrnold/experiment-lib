module

public import ExperimentLib.Papers.DengXuKohaviWalker.PopulationStrata
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.UniformOn

/-!
# The hypotheses of the general statements can hold

Concrete samples to which the theorems of `Population.lean` and `PopulationStrata.lean` apply.

* `witness_one_sample`: a standard normal covariate `X`, `Y = 2X`, and `n` draws. The population
  has infinite support, so the finite-design versions do not cover it.
* `witness_two_arm`: the same covariate, `Y₁ = 5X`, `Y₀ = X`, and any positive arm sizes.
* `witness_strata`: two equally likely strata with means `1` and `0`, one draw from each; the
  stratified mean has strictly smaller variance than a sample mean of two draws.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open ExperimentLib.Statistics.Regression.Population

namespace ExperimentLib.DengXuKohaviWalker.Population

/-- The standard normal law of the covariate. -/
noncomputable abbrev stdNormal : Measure ℝ := gaussianReal 0 1

lemma memLp_mul_stdNormal (c : ℝ) : MemLp (fun x : ℝ => c * x) 2 stdNormal :=
  (memLp_id_gaussianReal 2).const_mul c

lemma memLp_id_stdNormal : MemLp (fun x : ℝ => x) 2 stdNormal := memLp_id_gaussianReal 2

lemma variance_stdNormal : Var[fun x : ℝ => x; stdNormal] = 1 := by
  simp [stdNormal]

/-- The product law of `n` standard normal users. -/
noncomputable abbrev draws (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ => stdNormal

/-- Equations (3) to (6) apply to `n > 0` draws with a standard normal covariate and
`Y = 2X`. -/
theorem witness_one_sample (n : ℕ) (hn : 0 < n) :
    let Ys := fun (i : Fin n) (ω : Fin n → ℝ) => 2 * ω i
    let Xs := fun (i : Fin n) (ω : Fin n → ℝ) => ω i
    let Y := fun x : ℝ => 2 * x
    let X := fun x : ℝ => x
    ∫ ω, cvMean Ys Xs 3 (∫ x, X x ∂stdNormal) ω ∂draws n = ∫ x, Y x ∂stdNormal ∧
      Var[cvMean Ys Xs 3 0; draws n] = Var[fun x => Y x - 3 * X x; stdNormal] / n ∧
      Var[cvMean Ys Xs (cvCoef Y X stdNormal) 0; draws n] ≤ Var[cvMean Ys Xs 3 0; draws n] ∧
      Var[cvMean Ys Xs (cvCoef Y X stdNormal) 0; draws n] =
        Var[avg Ys; draws n] * (1 - pearsonCorr Y X stdNormal ^ 2) ∧
      ∃ g : ℝ → ℝ, Var[adjMean Ys Xs X stdNormal g; draws n] ≤
        Var[adjMean Ys Xs X stdNormal (fun _ => 0); draws n] := by
  intro Ys Xs Y X
  have h : IsSample (fun i ω => (Ys i ω, Xs i ω)) (fun x => (Y x, X x)) (draws n) stdNormal :=
    isSample_pi n (ζ := fun x : ℝ => (2 * x, x)) (by fun_prop)
  have hY : MemLp Y 2 stdNormal := memLp_mul_stdNormal 2
  have hX : MemLp X 2 stdNormal := memLp_id_stdNormal
  have hpos : 0 < Var[X; stdNormal] := by
    change 0 < Var[fun x : ℝ => x; stdNormal]
    rw [variance_stdNormal]; exact one_pos
  refine ⟨integral_cvMean hn h (hY.integrable one_le_two) (hX.integrable one_le_two) 3,
    (variance_cvMean h hY hX 3 0).2.1, variance_cvMean_le h hY hX hpos 3 0,
    variance_cvMean_cvCoef h hY hX hpos 0, ?_⟩
  obtain ⟨⟨g, hgm, hg⟩, hopt⟩ := adjMean_optimal h measurable_id hY
  exact ⟨g, hopt g hgm hg _ measurable_const (memLp_const 0)⟩

/-- Equations (1) and (7), §3.2.2, and §4.3 apply to arms of any positive sizes with a standard
normal covariate, `Y₁ = 5X`, and `Y₀ = X`. -/
theorem witness_two_arm (nt nc : ℕ) (hnt : 0 < nt) (hnc : 0 < nc) :
    let P : Measure (Fin nt ⊕ Fin nc → ℝ) := Measure.pi fun _ => stdNormal
    let Yt := fun (i : Fin nt) (ω : Fin nt ⊕ Fin nc → ℝ) => 5 * ω (.inl i)
    let Xt := fun (i : Fin nt) (ω : Fin nt ⊕ Fin nc → ℝ) => ω (.inl i)
    let Yc := fun (i : Fin nc) (ω : Fin nt ⊕ Fin nc → ℝ) => ω (.inr i)
    let Y₁ := fun x : ℝ => 5 * x
    let X := fun x : ℝ => x
    ∫ ω, delta Yt Yc ω ∂P = ∫ x, Y₁ x ∂stdNormal - ∫ x, X x ∂stdNormal ∧
      Var[delta Yt Yc; P] = Var[avg Yt; P] + Var[avg Yc; P] ∧
      ∫ ω, deltaCv Yt Xt Yc Yc 2 ω ∂P = ∫ x, Y₁ x ∂stdNormal - ∫ x, X x ∂stdNormal ∧
      ∫ ω, deltaCv Yt Xt Yc Yc 2 ω ∂P = (∫ x, Y₁ x ∂stdNormal - ∫ x, X x ∂stdNormal) -
        2 * (∫ x, X x ∂stdNormal - ∫ x, X x ∂stdNormal) ∧
      Var[deltaCv Yt Xt Yc Yc (cvCoef (delta Yt Yc) (delta Xt Yc) P); P] =
        Var[delta Yt Yc; P] * (1 - pearsonCorr (delta Yt Yc) (delta Xt Yc) P ^ 2) := by
  intro P Yt Xt Yc Y₁ X
  have h : IsPairedSample Yt Xt Yc Yc Y₁ X X X P stdNormal :=
    isTwoArmSample_pi nt nc (ζ₁ := fun x : ℝ => (5 * x, x)) (ζ₀ := fun x : ℝ => (x, x))
      (by fun_prop) (by fun_prop)
  have hY : MemLp Y₁ 2 stdNormal := memLp_mul_stdNormal 5
  have hX : MemLp X 2 stdNormal := memLp_id_stdNormal
  have iY := hY.integrable one_le_two
  have iX := hX.integrable one_le_two
  have hpos : 0 < Var[delta Xt Yc; P] := by
    rw [(variance_delta h.snd hX hX).2]
    have h1 : Var[X; stdNormal] = 1 := variance_stdNormal
    have ht : (0 : ℝ) < nt := by exact_mod_cast hnt
    have hc : (0 : ℝ) < nc := by exact_mod_cast hnc
    rw [h1]
    positivity
  exact ⟨integral_delta hnt hnc h.fst iY iX, (variance_delta h.fst hY hX).1,
    (deltaCv_unbiased hnt hnc h iY iX iX iX rfl 2).2,
    (integral_deltaCv hnt hnc h iY iX iX iX 2).1, (variance_deltaCv_opt h hY hX hX hX hpos).1⟩

/-- A fair coin as a measure on `Bool`. -/
noncomputable abbrev coinLaw : Measure Bool := uniformOn Set.univ

/-- The outcome of a user in stratum `b`: `1` or `0`. -/
def coinY (b : Bool) : ℝ := if b then 1 else 0

lemma stratWt_coin (b : Bool) : stratWt (fun b : Bool => b) coinLaw b = 1 / 2 := by
  have h : (fun b : Bool => b) ⁻¹' {b} = {b} := rfl
  rw [stratWt, h, measureReal_def, coinLaw, uniformOn_univ]
  simp

lemma stratMu_coin (b : Bool) : stratMu coinY (fun b : Bool => b) coinLaw b = coinY b := by
  have := isProbabilityMeasure_stratLaw (S := fun b : Bool => b) (ν := coinLaw) (k := b)
    (by rw [stratWt_coin]; norm_num)
  have hconst : coinY =ᵐ[stratLaw (fun b : Bool => b) coinLaw b] fun _ => coinY b := by
    have h := ae_cond_mem (μ := coinLaw) (s := (fun b : Bool => b) ⁻¹' {b})
      (measurable_id (measurableSet_singleton b))
    filter_upwards [h] with u hu
    have : u = b := hu
    rw [this]
  rw [stratMu, integral_congr_ae hconst, integral_const, probReal_univ, one_smul]

/-- §3.1.1 and eq. (2) apply to two equally likely strata with one draw from each, and the
stratified mean has strictly smaller variance than the mean of two draws. -/
theorem witness_strata :
    let nk := fun _ : Bool => 1
    let Ys := fun (i : Σ k, Fin (nk k)) (ω : (Σ k, Fin (nk k)) → Bool) => coinY (ω i)
    let P : Measure ((Σ k, Fin (nk k)) → Bool) :=
      Measure.pi fun i => stratLaw (fun b : Bool => b) coinLaw i.1
    let Zs := fun (i : Fin 2) (ω : Fin 2 → Bool) => coinY (ω i)
    let P₂ : Measure (Fin 2 → Bool) := Measure.pi fun _ => coinLaw
    ∫ ω, stratMean Ys (fun b : Bool => b) coinLaw ω ∂P = ∫ b, coinY b ∂coinLaw ∧
      Var[stratMean Ys (fun b : Bool => b) coinLaw; P] < Var[avg Zs; P₂] ∧
      Var[stratMean Ys (fun b : Bool => b) coinLaw; P] =
        ∑ k, stratWt (fun b : Bool => b) coinLaw k / (2 : ℕ) *
          stratVar coinY (fun b : Bool => b) coinLaw k := by
  intro nk Ys P Zs P₂
  have hm : Measurable coinY := measurable_of_finite _
  have hw : ∀ k, stratWt (fun b : Bool => b) coinLaw k ≠ 0 := fun k => by
    rw [stratWt_coin]; norm_num
  have h : IsStratSample Ys coinY (fun b : Bool => b) P coinLaw := isStratSample_pi nk hm hw
  have hZ : IsSample Zs coinY P₂ coinLaw := isSample_pi 2 hm
  have hY : MemLp coinY 2 coinLaw := MemLp.of_discrete
  have hprop : ∀ k, (nk k : ℝ) = (2 : ℕ) * stratWt (fun b : Bool => b) coinLaw k := fun k => by
    rw [stratWt_coin]; norm_num [nk]
  refine ⟨integral_stratMean measurable_id h (fun _ => one_pos) (hY.integrable one_le_two), ?_,
    (variance_avg_strata measurable_id hZ h hY hprop).2.2⟩
  refine (stratMean_vs_avg measurable_id hZ h hY two_pos (fun _ => one_pos) hprop).2
    ⟨true, false, ?_⟩
  change stratMu coinY (fun b : Bool => b) coinLaw true ≠
    stratMu coinY (fun b : Bool => b) coinLaw false
  rw [stratMu_coin, stratMu_coin]
  norm_num [coinY]

end ExperimentLib.DengXuKohaviWalker.Population
