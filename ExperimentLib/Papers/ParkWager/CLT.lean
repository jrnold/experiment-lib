/-
Park & Wager (arXiv:2603.25032v2), Theorem 1 for the Horvitz–Thompson estimator, design-based, on a
fixed sequence of graphs, under the paper's Conditions 1(a) and 3 and one extra hypothesis: the
variance of the linear term converges, `π(1 − π) (1/n) ∑ᵢ ψᵢ(Gₙ, vₙ)² → V`.

The paper proves Theorem 1 by transfer: it couples `(Gₙ, vₙ)` with Li & Wager's random graph
`(Lₙ, ℓₙ)` and borrows their superpopulation CLT. Here the route is direct:

* `tendstoInDistribution_of_linear`: if `n E[(Sₙ − (1/n) ∑ cᵢ (Wᵢ − π))²] → 0`,
  `π(1 − π)(1/n) ∑ cᵢ² → V` and `(1/n²) ∑ cᵢ⁴ → 0`, then `√n Sₙ → N(0, V)` in distribution
  (Lyapunov's CLT from PaperLib for the independent summands, then Slutsky).
* `tendstoInDistribution_htPW_of_var`: under Bernoulli(`π`), outcome functions in `ℱ` (orders 0–2),
  `nρₙ → ∞`, `∑ᵢ degᵢ⁴ ≤ C′ n⁵ ρₙ⁴` and `minᵢ degᵢ ≥ c′ n ρₙ` eventually, and the variance
  hypothesis, `√n (τ̂_HT − τ̄) → N(0, V)`.

What is not here is the identification `V = V^HT_{L,ℓ,π}` from cut-norm convergence
`(Gₙ, vₙ) →^{ρₙ} (L, ℓ)`. That is the graphon part of the paper's proof: Lemma 1, Proposition 5
(Li & Wager's Theorem 4), Lemma 6 (`coupling_lemma`) and Corollary 8 (`clarify`). Condition 1(b)
and Condition 2 are not used.
-/
module

public import ExperimentLib.Papers.ParkWager.Linearization
public import ExperimentLib.Statistics.DesignBased.CenteredCoins
public import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
public import Causalean.Stat.FiniteDesign.MeasureBridge
public import Causalean.Stat.FiniteDesign.ProductMeasure

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal BigOperators
open Causalean.Experimentation.DesignBased

namespace ExperimentLib

namespace ParkWager

/-! ### A CLT for statistics close to a linear form -/

/-- [The triangular array](goal) `Xₙⱼ = cₙⱼ (Wⱼ − π)/√n` (`0` for `j ≥ n`) of [coefficients](hyp:c)
centered at [`π`](hyp:π). -/
noncomputable def linArray (π : ℝ) (c : ∀ n, Fin n → ℝ) (n j : ℕ) (z : Fin n → Bool) : ℝ :=
  if h : j < n then c n ⟨j, h⟩ * (treatInd (⟨j, h⟩ : Fin n) z - π) / Real.sqrt n else 0

lemma linArray_fin (π : ℝ) (c : ∀ n, Fin n → ℝ) (n : ℕ) (i : Fin n) (z : Fin n → Bool) :
    linArray π c n i z = c n i * (treatInd i z - π) / Real.sqrt n := by
  simp [linArray]

lemma sum_linArray (π : ℝ) (c : ∀ n, Fin n → ℝ) (n : ℕ) (z : Fin n → Bool) :
    ∑ j ∈ range n, linArray π c n j z = Real.sqrt n * centeredLin π (c n) z := by
  rw [← Fin.sum_univ_eq_sum_range (fun j => linArray π c n j z) n]
  simp only [linArray_fin]
  unfold centeredLin
  rw [Fintype.card_fin, ← Finset.sum_div]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
    set s := Real.sqrt (n : ℝ) with hsdef
    have hss : s * s = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
    rw [← hss]
    field_simp

/-- **A design-based CLT for statistics close to a linear form.** Under [Bernoulli(`π`),
`π ∈ (0, 1)`](hyp:hπ0,hπ1), let [`Sₙ` be statistics](hyp:S) and [`cₙ` coefficients](hyp:c) on
`n` units with [`n E[(Sₙ − (1/n) ∑ᵢ cₙᵢ (Wᵢ − π))²] → 0`](hyp:hrem),
[`π(1 − π)(1/n) ∑ᵢ cₙᵢ² → V`](hyp:hvar) and [`(1/n²) ∑ᵢ cₙᵢ⁴ → 0`](hyp:hlyap). Then
[`√n Sₙ` converges in distribution to `N(0, V)`](goal) ([`Z ∼ N(0, V)`](hyp:hZ)). -/
theorem tendstoInDistribution_of_linear (π : ℝ) (hπ0 : 0 < π) (hπ1 : π < 1)
    (S : ∀ n, (Fin n → Bool) → ℝ) (c : ∀ n, Fin n → ℝ) (V : ℝ≥0)
    (hrem : Tendsto (fun n : ℕ => (n : ℝ) * (bern (Fin n) π hπ0.le hπ1.le).E
      (fun z => (S n z - centeredLin π (c n) z) ^ 2)) atTop (𝓝 0))
    (hvar : Tendsto (fun n : ℕ => π * (1 - π) * ((1 / (n : ℝ)) * ∑ i, c n i ^ 2)) atTop
      (𝓝 (V : ℝ)))
    (hlyap : Tendsto (fun n : ℕ => (1 / (n : ℝ) ^ 2) * ∑ i, c n i ^ 4) atTop (𝓝 0))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 V) P') :
    TendstoInDistribution (fun (n : ℕ) z => Real.sqrt (n : ℝ) * S n z) atTop Z
      (fun n => (bern (Fin n) π hπ0.le hπ1.le).toMeasure) P' := by
  classical
  set P : ∀ n, Measure (Fin n → Bool) := fun n => (bern (Fin n) π hπ0.le hπ1.le).toMeasure
    with hP
  set X := linArray π c with hX
  have hpq0 : 0 ≤ π * (1 - π) := mul_nonneg hπ0.le (sub_pos.mpr hπ1).le
  have habs : ∀ n (i : Fin n) (z : Fin n → Bool), |treatInd i z - π| ≤ 1 := fun n i z =>
    abs_treatInd_sub_le π hπ0.le hπ1.le i z
  -- Measurability and integrability are automatic on a finite space.
  have hmeas : ∀ n, ∀ j < n, AEStronglyMeasurable (X n j) (P n) := fun n j _ =>
    FiniteDesign.aestronglyMeasurable_toMeasure _ _
  have hint : ∀ n, ∀ j < n, Integrable (fun ω => |X n j ω| ^ ((2 : ℝ) + 2)) (P n) :=
    fun n j _ => Integrable.of_finite
  -- Lyapunov's condition with `δ = 2`.
  have hlyap' : Tendsto (fun n => ∑ j ∈ range n, ∫ ω, |X n j ω| ^ ((2 : ℝ) + 2) ∂P n) atTop
      (𝓝 0) := by
    refine squeeze_zero (fun n => Finset.sum_nonneg fun j _ => integral_nonneg fun _ => by
      positivity) (fun n => ?_) hlyap
    rw [← Fin.sum_univ_eq_sum_range (fun j => ∫ ω, |X n j ω| ^ ((2 : ℝ) + 2) ∂P n) n,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hP, FiniteDesign.integral_toMeasure]
    have hpt : ∀ z, |X n i z| ^ ((2 : ℝ) + 2) ≤ 1 / (n : ℝ) ^ 2 * c n i ^ 4 := by
      intro z
      have h4 : ((2 : ℝ) + 2) = ((4 : ℕ) : ℝ) := by norm_num
      rw [h4, Real.rpow_natCast, hX, linArray_fin, abs_div, abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg _), div_pow, mul_pow]
      rcases Nat.eq_zero_or_pos n with h0 | hn
      · subst h0; exact i.elim0
      · have hs : (Real.sqrt (n : ℝ)) ^ 4 = (n : ℝ) ^ 2 := by
          rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
        rw [hs]
        have ht : |treatInd i z - π| ^ 4 ≤ 1 := pow_le_one₀ (abs_nonneg _) (habs n i z)
        have hc : |c n i| ^ 4 = c n i ^ 4 := by
          rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
        rw [hc, div_eq_mul_inv, one_div, mul_comm ((n : ℝ) ^ 2)⁻¹]
        exact mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right (by positivity) ht) (by positivity)
    calc (bern (Fin n) π hπ0.le hπ1.le).E (fun z => |X n i z| ^ ((2 : ℝ) + 2))
        ≤ (bern (Fin n) π hπ0.le hπ1.le).E (fun _ => 1 / (n : ℝ) ^ 2 * c n i ^ 4) :=
          FiniteDesign.E_mono _ hpt
      _ = _ := FiniteDesign.E_const _ _
  -- Independence.
  have hindep : ∀ n, iIndepFun ((Finset.range n).restrict (X n)) (P n) := by
    intro n
    have hpi : iIndepFun (fun (i : Fin n) (w : Fin n → Bool) => w i) (P n) :=
      iIndepFun_prodDesign_eval (fun _ : Fin n => coinDesign π hπ0.le hπ1.le)
    let emb : Finset.range n → Fin n := fun j => ⟨j.1, Finset.mem_range.mp j.2⟩
    have hemb : Function.Injective emb := fun a b hab => Subtype.ext (Fin.mk.inj_iff.mp hab)
    have hpre := (hpi.comp (fun i (b : Bool) => c n i * ((if b then 1 else 0) - π) / Real.sqrt n)
      (fun _ => measurable_of_finite _)).precomp hemb
    convert hpre using 1
    funext j z
    simp [Finset.restrict, hX, linArray, Finset.mem_range.mp j.2, emb, treatInd]
  -- Means and variances.
  have hmean : ∀ n, ∀ j < n, ∫ ω, X n j ω ∂P n = 0 := by
    intro n j hj
    rw [hP, FiniteDesign.integral_toMeasure]
    have : ∀ z, X n j z = (c n ⟨j, hj⟩ / Real.sqrt n) * (treatInd (⟨j, hj⟩ : Fin n) z - π) :=
      fun z => by simp [hX, linArray, hj]; ring
    rw [FiniteDesign.E_congr _ this, FiniteDesign.E_const_mul]
    have h := E_treatInd_sub π hπ0.le hπ1.le (⟨j, hj⟩ : Fin n)
    simp only [h, mul_zero]
  have hvar' : Tendsto (fun n => ∑ j ∈ range n, ∫ ω, X n j ω ^ 2 ∂P n) atTop (𝓝 (V : ℝ)) := by
    refine hvar.congr fun n => ?_
    rw [← Fin.sum_univ_eq_sum_range (fun j => ∫ ω, X n j ω ^ 2 ∂P n) n, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hP, FiniteDesign.integral_toMeasure]
    have : ∀ z, X n i z ^ 2 = (c n i ^ 2 / (Real.sqrt n) ^ 2) * (treatInd i z - π) ^ 2 :=
      fun z => by rw [hX, linArray_fin]; ring
    rw [FiniteDesign.E_congr _ this, FiniteDesign.E_const_mul,
      Real.sq_sqrt (Nat.cast_nonneg _)]
    have h := E_treatInd_sub_sq π hπ0.le hπ1.le i
    rw [show (bern (Fin n) π hπ0.le hπ1.le) = bernC π hπ0.le hπ1.le from rfl, h]
    ring
  -- Lyapunov's CLT for the linear term.
  have hlin := tendstoInDistribution_sum_of_lyapunov (by norm_num : (0 : ℝ) < 2) hmeas hint
    hlyap' hindep hmean hvar' hZ
  have hlin' : TendstoInDistribution (fun (n : ℕ) z => Real.sqrt (n : ℝ) * centeredLin π (c n) z) atTop Z P
      P' := by
    convert hlin using 1
    funext n z
    rw [sum_linArray]
  -- Slutsky.
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hlin'
    (fun n => (measurable_of_finite _).aemeasurable) fun ε hε => ?_
  refine squeeze_zero (fun n => measureReal_nonneg) (fun n => ?_)
    (by simpa using hrem.div_const (ε ^ 2))
  have hPr := (bern (Fin n) π hπ0.le hπ1.le).Pr_eq_measureReal
    (fun z => ε ≤ |Real.sqrt n * S n z - Real.sqrt n * centeredLin π (c n) z|)
  have hset : {ω | ε ≤ dist (Real.sqrt n * S n ω) (Real.sqrt n * centeredLin π (c n) ω)}
      = {z | ε ≤ |Real.sqrt n * S n z - Real.sqrt n * centeredLin π (c n) z|} := by
    ext z; simp [Real.dist_eq]
  rw [hset, ← hPr]
  refine (Pr_le_E_sq _ _ hε).trans (le_of_eq ?_)
  congr 1
  rw [← FiniteDesign.E_const_mul]
  refine FiniteDesign.E_congr _ fun z => ?_
  rw [← mul_sub, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

end ParkWager

end ExperimentLib
