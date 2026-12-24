/-
Ogburn et al., eq. (5) and §3.3: the influence function and the clever covariate.

`eif` is the sample-average estimating function of eq. (5) at a working regression `m'`, a weight
`H` and a value `ψ`. `E_eif` computes its mean with no model assumption, which gives double
robustness in each argument (`eif_doubleRobust_h`, `eif_doubleRobust_m`), and
`psiPool_eq_causal` identifies the centre `ψ_pool` with the causal parameter under homogeneity.
That `D_n` is an influence function, and how efficient it is, is not formalized.

TMLE step 1 prints the weight `h̄*(V*ᵢ, Wᵢ)/h̄(Vᵢ, Wᵢ)`, evaluated at the intervened summary in the
numerator. Eq. (5) uses `h̄*(Vᵢ, Wᵢ)/h̄(Vᵢ, Wᵢ)`. `printedClever_counterexample` shows the printed
weight biases the estimating function (mean `−1` instead of `0`) when the working regression is
wrong.
-/
module

public import ExperimentLib.Papers.Ogburn.Identification

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib
namespace Ogburn

/-! ### The influence function and double robustness (§3.3, eq. 5) -/

section DoubleRobust

variable {Ω : Type*} [Fintype Ω] (P : FiniteDesign Ω)
variable {ι 𝒱 𝒲 : Type*} [Fintype ι] [Fintype 𝒱] [Fintype 𝒲] [DecidableEq 𝒱] [DecidableEq 𝒲]

/-- The [sample-average influence function of eq. (5)](goal), at [a working regression
`m'`](hyp:m'), [a weight `H(v, w)`](hyp:H) and [a value `ψ`](hyp:ψ):
`(1/n) ∑ᵢ [m'(V*ᵢ, Wᵢ) − ψ + H(Vᵢ, Wᵢ)(Yᵢ − m'(Vᵢ, Wᵢ))]`. The paper's first term is
`E[m'(V*ᵢ, Wᵢ) | C]`, which has the same mean. -/
noncomputable def eif (Y : ι → Ω → ℝ) (V Vs : ι → Ω → 𝒱) (W : ι → Ω → 𝒲) (m' H : 𝒱 → 𝒲 → ℝ)
    (ψ : ℝ) (ω : Ω) : ℝ :=
  (1 / (Fintype.card ι : ℝ)) * ∑ i, (m' (Vs i ω) (W i ω) - ψ
    + H (V i ω) (W i ω) * (Y i ω - m' (V i ω) (W i ω)))

/-- The [clever covariate](goal) `h̄*(v, w)/h̄(v, w)` of eq. (5). -/
noncomputable def cleverPool (V Vs : ι → Ω → 𝒱) (W : ι → Ω → 𝒲) (v : 𝒱) (w : 𝒲) : ℝ :=
  hBar P Vs W v w / hBar P V W v w

/-- **The mean of the estimating function.** For [any working regression `m'`](hyp:m'), [any
weight `H`](hyp:H) and [any `ψ`](hyp:ψ), [`E[D] = ∑_{v,w} h̄*(v, w) m'(v, w) − ψ +
∑_{v,w} H(v, w)(q̄(v, w) − h̄(v, w) m'(v, w))`](goal) (no structural model is used). -/
lemma E_eif [Nonempty ι] (Y : ι → Ω → ℝ) (V Vs : ι → Ω → 𝒱) (W : ι → Ω → 𝒲)
    (m' H : 𝒱 → 𝒲 → ℝ) (ψ : ℝ) :
    P.E (eif Y V Vs W m' H ψ)
      = ∑ v, ∑ w, hBar P Vs W v w * m' v w - ψ
        + ∑ v, ∑ w, H v w * (qBar P Y V W v w - hBar P V W v w * m' v w) := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hi : ∀ i, P.E (fun ω => m' (Vs i ω) (W i ω) - ψ
        + H (V i ω) (W i ω) * (Y i ω - m' (V i ω) (W i ω)))
      = ∑ v, ∑ w, hJoint P Vs W i v w * m' v w - ψ
        + (∑ v, ∑ w, qJoint P Y V W i v w * H v w
          - ∑ v, ∑ w, hJoint P V W i v w * (H v w * m' v w)) := by
    intro i
    rw [sum_hJoint_mul, sum_qJoint_mul, sum_hJoint_mul]
    rw [P.E_add, P.E_sub, P.E_const]
    congr 1
    rw [← P.E_sub]
    exact P.E_congr fun ω => by ring
  unfold eif
  rw [P.E_const_mul, P.E_sum]
  simp_rw [hi]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_add, mul_sub, mul_sub]
  rw [avg_sum_hJoint P Vs W m', avg_sum_hJoint P V W (fun v w => H v w * m' v w)]
  have hq : (1 / (Fintype.card ι : ℝ)) * ∑ i, ∑ v, ∑ w, qJoint P Y V W i v w * H v w
      = ∑ v, ∑ w, qBar P Y V W v w * H v w := by
    unfold qBar
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    conv_lhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun i _ => by ring
  rw [hq]
  have h1 : 1 / (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * ψ) = ψ := by field_simp
  rw [h1]
  congr 1
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun w _ => by ring

/-- **Double robustness, `h` correct.** With [the clever covariate `h̄*/h̄`](hyp:cleverPool),
[pooled positivity `h̄*(v, w) ≠ 0 → h̄(v, w) ≠ 0`](hyp:hpos) and [any working regression
`m'`](hyp:m'), [the estimating function has mean zero at `ψ_pool`](goal). -/
theorem eif_doubleRobust_h [Nonempty ι] (Y : ι → Ω → ℝ) (V Vs : ι → Ω → 𝒱) (W : ι → Ω → 𝒲)
    (hpos : ∀ v w, hBar P Vs W v w ≠ 0 → hBar P V W v w ≠ 0) (m' : 𝒱 → 𝒲 → ℝ) :
    P.E (eif Y V Vs W m' (cleverPool P V Vs W) (psiPool P Y V Vs W)) = 0 := by
  rw [E_eif]
  have hterm : ∀ v w, cleverPool P V Vs W v w * (qBar P Y V W v w - hBar P V W v w * m' v w)
      = hBar P Vs W v w * mPool P Y V W v w - hBar P Vs W v w * m' v w := by
    intro v w
    by_cases hs : hBar P Vs W v w = 0
    · simp [cleverPool, hs]
    · have h0 := hpos v w hs
      unfold cleverPool
      rw [qBar_eq_mul]
      field_simp
  simp_rw [hterm, Finset.sum_sub_distrib]
  unfold psiPool
  ring

/-- **Double robustness, `m` correct.** With [the pooled regression `m`](hyp:mPool) and [any
weight `H`](hyp:H), [the estimating function has mean zero at `ψ_pool`](goal); no positivity
is needed. -/
theorem eif_doubleRobust_m [Nonempty ι] (Y : ι → Ω → ℝ) (V Vs : ι → Ω → 𝒱) (W : ι → Ω → 𝒲)
    (H : 𝒱 → 𝒲 → ℝ) :
    P.E (eif Y V Vs W (mPool P Y V W) H (psiPool P Y V Vs W)) = 0 := by
  rw [E_eif]
  simp_rw [← qBar_eq_mul, sub_self, mul_zero, Finset.sum_const_zero]
  unfold psiPool
  ring

/-- The [weight printed in step 1 of the TMLE, read literally](goal),
`Hᵢ = h̄*(V*ᵢ, Wᵢ)/h̄(Vᵢ, Wᵢ)`. This is a typo-level slip: `V*ᵢ` should be `Vᵢ`, as in eq. (5),
the surrounding text and standard implementations. The literal reading loses double robustness
(`printedClever_counterexample`). -/
noncomputable def printedClever (V Vs : ι → Ω → 𝒱) (W : ι → Ω → 𝒲) (i : ι) (ω : Ω) : ℝ :=
  hBar P Vs W (Vs i ω) (W i ω) / hBar P V W (V i ω) (W i ω)

/-- The [estimating function with a unit- and sample-dependent weight](goal) `Hᵢ(ω)`. -/
noncomputable def eifW (Y : ι → Ω → ℝ) (V Vs : ι → Ω → 𝒱) (W : ι → Ω → 𝒲) (m' : 𝒱 → 𝒲 → ℝ)
    (H : ι → Ω → ℝ) (ψ : ℝ) (ω : Ω) : ℝ :=
  (1 / (Fintype.card ι : ℝ)) * ∑ i, (m' (Vs i ω) (W i ω) - ψ
    + H i ω * (Y i ω - m' (V i ω) (W i ω)))

end DoubleRobust

section PrintedCounterexample

/-- One unit, `V = ε` a fair coin, no covariates. -/
def pcV : Unit → Bool → Bool := fun _ a => a

/-- Treat: `V* = 1`. -/
def pcVs : Unit → Bool → Bool := fun _ _ => true

/-- No covariates. -/
def pcW : Unit → Bool → Unit := fun _ _ => ()

/-- `Y = V`. -/
noncomputable def pcY : Unit → Bool → ℝ := fun _ a => if a then 1 else 0

/-- **The literal reading of the step-1 weight is not doubly robust.** With [the correct
`h`](hyp:coin) and [the misspecified working regression `m' ≡ 1`](hyp:pcY), [the estimating function
with the clever covariate of eq. (5) has mean `0`, but with the weight printed in step 1 it has mean
`−1`](goal); `ψ_pool = 1`. -/
theorem printedClever_counterexample :
    psiPool coin pcY pcV pcVs pcW = 1 ∧
      coin.E (eif pcY pcV pcVs pcW (fun _ _ => 1) (cleverPool coin pcV pcVs pcW)
        (psiPool coin pcY pcV pcVs pcW)) = 0 ∧
      coin.E (eifW pcY pcV pcVs pcW (fun _ _ => 1) (printedClever coin pcV pcVs pcW)
        (psiPool coin pcY pcV pcVs pcW)) = -1 := by
  have hpsi : psiPool coin pcY pcV pcVs pcW = 1 := by
    simp [psiPool, hBar, mPool, qBar, hJoint, qJoint, FiniteDesign.Pr, FiniteDesign.E,
      FiniteDesign.ind, coin, pcY, pcV, pcVs, pcW, Fintype.sum_bool]
  refine ⟨hpsi, ?_, ?_⟩
  · exact eif_doubleRobust_h coin pcY pcV pcVs pcW (fun v w _ => by
      cases v <;> simp [hBar, hJoint, FiniteDesign.Pr, FiniteDesign.E, FiniteDesign.ind, coin,
        pcV, Fintype.sum_bool]) _
  · rw [hpsi]
    simp [eifW, printedClever, hBar, hJoint, FiniteDesign.Pr, FiniteDesign.E, FiniteDesign.ind,
      coin, pcY, pcV, pcVs, pcW, Fintype.sum_bool]
    norm_num

end PrintedCounterexample

/-- **`ψ_pool` is the causal parameter under homogeneity.** Under [(A1)](hyp:h),
[homogeneity](hyp:hhom) and [pooled positivity](hyp:hpos), [`ψ_pool`, the centre
at which `eif_doubleRobust_h` and `eif_doubleRobust_m` give mean zero, is `E[Ȳ*]`](goal). -/
theorem psiPool_eq_causal {ΩA ΩY : Type*} [Fintype ΩA] [Fintype ΩY]
    (P : FiniteDesign (ΩA × ΩY)) (PA : FiniteDesign ΩA) (PY : FiniteDesign ΩY)
    {ι 𝒱 𝒲 : Type*} [Fintype ι] [Fintype 𝒱] [Fintype 𝒲] [DecidableEq 𝒱] [DecidableEq 𝒲]
    (h : BlockIndep P PA PY) (F : ι → 𝒱 → 𝒲 → ΩY → ℝ) (V Vs : ι → ΩA → 𝒱) (W : ι → ΩA → 𝒲)
    (hhom : ∀ i j v w, muY PY F i v w = muY PY F j v w)
    (hpos : ∀ i v w, hJoint P (liftA Vs) (liftA W) i v w ≠ 0 →
      hBar P (liftA V) (liftA W) v w ≠ 0) :
    psiPool P (Yobs F V W) (liftA V) (liftA Vs) (liftA W)
      = P.E (fun ω => (1 / (Fintype.card ι : ℝ)) * ∑ i, Ycf F Vs W i ω) :=
  (gFormula_pooled P PA PY h F V Vs W hhom hpos).symm

end Ogburn
end ExperimentLib
