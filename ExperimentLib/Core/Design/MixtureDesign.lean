/-
M18a: randomized designs as mixtures (paper-independent).

A *mixture design* first draws `θ` from a design `M` on `Θ` and then an assignment `ω` from a
design `D θ` that may depend on `θ`. It is Causalean's two-stage `compoundCore`. Randomized graph
cluster randomization (Ugander & Yin 2023, arXiv:2009.02297, §3) is the case where `θ` is the
seed of a random clustering and `D θ` randomizes that clustering's clusters. Nothing here depends
on graphs or clusters.

* `E_mixDesign`, `Pr_mixDesign`: expectations and probabilities average over `θ`.
  `expProb_mixDesign` and `jointProb_mixDesign` are the paper's eq. (3.1): the unconditional
  exposure probability is the average of the conditional ones.
* `var_mixDesign` (law of total variance) and `var_mixDesign_ge`.
* `inv_E_le_E_inv` (Jensen for `1/x`) and `sum_div_expProb_mixDesign_le`: averaging exposure
  probabilities can only lower `∑ᵢ cᵢ/πᵢ`, the inverse-probability part of the HT variance
  (the Figure 1 intuition).
* `E_hatY_mixDesign_cond`: given `θ`, the mixture HT estimator of a mean outcome has mean
  `(1/n) ∑ᵢ yᵢ πᵢ(θ)/πᵢ`, which is not the target unless `πᵢ(θ) = πᵢ`.
* Monte Carlo estimation of exposure probabilities (paper eq. (4.1), Theorem 4.5):
  `var_condProb_le` (`Var_θ πᵢ(θ) ≤ πᵢ(1 − πᵢ)`), `E_mcProb`, `var_mcProb`,
  `mse_rel_mcProb_le` (the relative error has mean square at most `(1 − πᵢ)/(K πᵢ)`).
-/
module

public import ExperimentLib.Core.Exposure.Exposure
public import ExperimentLib.Statistics.DesignBased.Designs
public import Causalean.Experimentation.DesignBased.TwoStage
public import Causalean.Experimentation.DesignBased.ProductVariance

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased
open ExperimentLib.Statistics.DesignBased (uniformDesign E_uniformDesign E_uniformDesign_comp)

namespace ExperimentLib

/-! ### Uniform designs -/

/-! ### Mixture designs -/

variable {Θ Ω : Type*} [Fintype Θ] [Fintype Ω]

/-- The [mixture design](goal): draw `θ` from [the first-stage design](hyp:M), then an assignment
from [the design `D θ`](hyp:D). This is Causalean's two-stage `compoundCore`. -/
noncomputable def mixDesign (M : FiniteDesign Θ) (D : Θ → FiniteDesign Ω) :
    FiniteDesign (Θ × Ω) :=
  compoundCore M D

/-- Under [a mixture design](hyp:M,D), [the expectation of `X`](goal) is the `M`-average of the
conditional expectations. -/
lemma E_mixDesign (M : FiniteDesign Θ) (D : Θ → FiniteDesign Ω) (X : Θ × Ω → ℝ) :
    (mixDesign M D).E X = M.E (fun θ => (D θ).E (fun ω => X (θ, ω))) := by
  unfold FiniteDesign.E mixDesign compoundCore
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun ω _ => by ring

lemma Pr_mixDesign (M : FiniteDesign Θ) (D : Θ → FiniteDesign Ω) (A : Θ × Ω → Prop)
    [DecidablePred A] :
    (mixDesign M D).Pr A = M.E (fun θ => (D θ).Pr (fun ω => A (θ, ω))) := by
  unfold FiniteDesign.Pr
  rw [E_mixDesign]
  rfl

variable {U : Type*} [Fintype U]

omit [Fintype U] in
/-- **Eq. (3.1).** Under [a mixture design](hyp:M,D) with [unit assignment `a`](hyp:a), [the
exposure probability](goal) of [a unit](hyp:i) for [the conditions `σ`](hyp:σ) is the average over
`θ` of the conditional exposure probabilities. -/
theorem expProb_mixDesign (M : FiniteDesign Θ) (D : Θ → FiniteDesign Ω) (a : Θ × Ω → U → Bool)
    (σ : U → (U → Bool) → Prop) [∀ i, DecidablePred (σ i)] (i : U) :
    expProb (mixDesign M D) a σ i
      = M.E (fun θ => expProb (D θ) (fun ω => a (θ, ω)) σ i) :=
  Pr_mixDesign M D _

omit [Fintype U] in
/-- The same for [joint exposure probabilities](goal). -/
theorem jointProb_mixDesign (M : FiniteDesign Θ) (D : Θ → FiniteDesign Ω)
    (a : Θ × Ω → U → Bool) (σ σ' : U → (U → Bool) → Prop) [∀ i, DecidablePred (σ i)]
    [∀ i, DecidablePred (σ' i)] (i j : U) :
    jointProb (mixDesign M D) a σ σ' i j
      = M.E (fun θ => jointProb (D θ) (fun ω => a (θ, ω)) σ σ' i j) :=
  Pr_mixDesign M D _

/-- **Law of total variance** for [a mixture design](hyp:M,D): [`Var X = E_θ Var(X | θ) +
Var_θ E(X | θ)`](goal). -/
theorem var_mixDesign (M : FiniteDesign Θ) (D : Θ → FiniteDesign Ω) (X : Θ × Ω → ℝ) :
    (mixDesign M D).Var X
      = M.E (fun θ => (D θ).Var (fun ω => X (θ, ω)))
        + M.Var (fun θ => (D θ).E (fun ω => X (θ, ω))) := by
  rw [FiniteDesign.Var_eq, FiniteDesign.Var_eq, E_mixDesign, E_mixDesign]
  simp only [FiniteDesign.Var_eq]
  rw [FiniteDesign.E_sub]
  ring

/-- [The variance under a mixture is at least the variance of the conditional mean](goal). -/
theorem var_mixDesign_ge (M : FiniteDesign Θ) (D : Θ → FiniteDesign Ω) (X : Θ × Ω → ℝ) :
    M.Var (fun θ => (D θ).E (fun ω => X (θ, ω))) ≤ (mixDesign M D).Var X := by
  rw [var_mixDesign]
  have : 0 ≤ M.E (fun θ => (D θ).Var (fun ω => X (θ, ω))) :=
    M.E_nonneg fun θ => (D θ).E_nonneg fun _ => sq_nonneg _
  linarith

/-! ### Averaging exposure probabilities (Figure 1) -/

omit [Fintype U] in
/-- **Jensen for `1/x`.** For [a positive random variable](hyp:hX), [`1/E X ≤ E(1/X)`](goal). -/
theorem inv_E_le_E_inv (M : FiniteDesign Θ) (X : Θ → ℝ) (hX : ∀ θ, 0 < X θ) :
    1 / M.E X ≤ M.E (fun θ => 1 / X θ) := by
  set m := M.E X
  have hm : 0 < m := by
    obtain ⟨θ₀, hθ₀⟩ : ∃ θ, 0 < M.p θ := by
      by_contra h
      push Not at h
      have : ∑ θ, M.p θ = 0 :=
        Finset.sum_eq_zero fun θ _ => le_antisymm (h θ) (M.p_nonneg θ)
      rw [M.p_sum] at this
      exact one_ne_zero this
    have hle : M.p θ₀ * X θ₀ ≤ m :=
      Finset.single_le_sum (f := fun θ => M.p θ * X θ)
        (fun θ _ => mul_nonneg (M.p_nonneg θ) (hX θ).le) (Finset.mem_univ θ₀)
    exact lt_of_lt_of_le (mul_pos hθ₀ (hX θ₀)) hle
  -- tangent line: `1/x ≥ 2/m − x/m²`
  have htan : ∀ θ, 2 / m - X θ / m ^ 2 ≤ 1 / X θ := fun θ => by
    have hx := hX θ
    rw [div_sub_div _ _ hm.ne' (by positivity), div_le_div_iff₀ (by positivity) hx]
    nlinarith [sq_nonneg (X θ - m)]
  have := M.E_congr (X := fun θ => 2 / m - X θ / m ^ 2) (Y := fun θ => 2 / m + (-1 / m ^ 2) * X θ)
    fun θ => by ring
  have hE : M.E (fun θ => 2 / m - X θ / m ^ 2) = 1 / m := by
    rw [this, FiniteDesign.E_add, FiniteDesign.E_const, FiniteDesign.E_const_mul]
    field_simp
    ring
  calc 1 / m = M.E (fun θ => 2 / m - X θ / m ^ 2) := hE.symm
    _ ≤ M.E (fun θ => 1 / X θ) := by
        unfold FiniteDesign.E
        exact Finset.sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left (htan θ) (M.p_nonneg θ)

/-- **Averaging exposure probabilities lowers `∑ᵢ cᵢ/πᵢ`** (Figure 1: "averaging across many
clusterings washes out extremely small probabilities"). If [every conditional exposure
probability is positive](hyp:hpos) and [the weights are nonnegative](hyp:hc), then [`∑ᵢ cᵢ/πᵢ`
under the mixture is at most the `θ`-average of `∑ᵢ cᵢ/πᵢ(θ)`](goal). With `cᵢ = yᵢ²` this is the
inverse-probability part `∑ᵢ yᵢ²/πᵢ` of the HT variance. -/
theorem sum_div_expProb_mixDesign_le (M : FiniteDesign Θ) (D : Θ → FiniteDesign Ω)
    (a : Θ × Ω → U → Bool) (σ : U → (U → Bool) → Prop) [∀ i, DecidablePred (σ i)]
    (hpos : ∀ θ i, 0 < expProb (D θ) (fun ω => a (θ, ω)) σ i) (c : U → ℝ) (hc : ∀ i, 0 ≤ c i) :
    ∑ i, c i / expProb (mixDesign M D) a σ i
      ≤ M.E (fun θ => ∑ i, c i / expProb (D θ) (fun ω => a (θ, ω)) σ i) := by
  rw [FiniteDesign.E_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [expProb_mixDesign]
  have h := inv_E_le_E_inv M _ fun θ => hpos θ i
  have hc' := mul_le_mul_of_nonneg_left h (hc i)
  calc c i / M.E (fun θ => expProb (D θ) (fun ω => a (θ, ω)) σ i)
      = c i * (1 / M.E (fun θ => expProb (D θ) (fun ω => a (θ, ω)) σ i)) := by ring
    _ ≤ c i * M.E (fun θ => 1 / expProb (D θ) (fun ω => a (θ, ω)) σ i) := hc'
    _ = M.E (fun θ => c i / expProb (D θ) (fun ω => a (θ, ω)) σ i) := by
        rw [← FiniteDesign.E_const_mul]; exact M.E_congr fun θ => by ring

/-- **The mixture HT estimator given `θ`.** Under [a mixture design](hyp:M,D), the conditional mean
of [`Ŷ` for the conditions `σ` and outcomes `y`](goal) given `θ` is `(1/n) ∑ᵢ yᵢ πᵢ(θ)/πᵢ`: the
estimator weights by the unconditional `πᵢ`, so it is unbiased only on average over `θ`. -/
theorem E_hatY_mixDesign_cond (M : FiniteDesign Θ) (D : Θ → FiniteDesign Ω)
    (a : Θ × Ω → U → Bool) (σ : U → (U → Bool) → Prop) [∀ i, DecidablePred (σ i)]
    (y : U → ℝ) (θ : Θ) :
    (D θ).E (fun ω => hatY (mixDesign M D) a σ y (θ, ω))
      = (1 / (Fintype.card U : ℝ)) * ∑ i, y i * expProb (D θ) (fun ω => a (θ, ω)) σ i
          / expProb (mixDesign M D) a σ i := by
  unfold hatY
  rw [FiniteDesign.E_const_mul, FiniteDesign.E_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [div_eq_mul_inv]
  rw [FiniteDesign.E_mul_const, FiniteDesign.E_mul_const]
  change expProb (D θ) (fun ω => a (θ, ω)) σ i * _ * _ = _
  ring

/-! ### Monte Carlo estimation of exposure probabilities (eq. (4.1), Theorem 4.5) -/

/-- [The conditional probability of an event varies at most like a Bernoulli](goal): for [a
mixture](hyp:M,D) and [an event `A`](hyp:A) with probability `π`, `Var_θ Pr(A | θ) ≤ π(1 − π)`. -/
theorem var_condProb_le (M : FiniteDesign Θ) (D : Θ → FiniteDesign Ω) (A : Θ × Ω → Prop)
    [DecidablePred A] :
    M.Var (fun θ => (D θ).Pr (fun ω => A (θ, ω)))
      ≤ (mixDesign M D).Pr A * (1 - (mixDesign M D).Pr A) := by
  rw [Pr_mixDesign, FiniteDesign.Var_eq]
  set q := fun θ => (D θ).Pr (fun ω => A (θ, ω))
  have hsq : M.E (fun θ => q θ ^ 2) ≤ M.E q := by
    unfold FiniteDesign.E
    refine Finset.sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left ?_ (M.p_nonneg θ)
    have h0 := (D θ).Pr_nonneg (fun ω => A (θ, ω))
    have h1 := (D θ).Pr_le_one (fun ω => A (θ, ω))
    nlinarith
  nlinarith

/-- The [Monte Carlo estimate](goal) (eq. (4.1)) of [an event's probability](hyp:A) under [a
mixture](hyp:M,D) from [`K` draws `θ⁽¹⁾, …, θ⁽ᴷ⁾`](hyp:θs): `(1/K) ∑ₖ Pr(A | θ⁽ᵏ⁾)`. -/
noncomputable def mcProb {K : ℕ} (D : Θ → FiniteDesign Ω) (A : Θ × Ω → Prop) [DecidablePred A]
    (θs : Fin K → Θ) : ℝ :=
  ∑ k, (1 / (K : ℝ)) * (D (θs k)).Pr (fun ω => A (θs k, ω))

/-- With [`K ≥ 1` independent draws](hyp:hK) from [the first stage](hyp:M), [the Monte Carlo
estimate is unbiased](goal). -/
theorem E_mcProb {K : ℕ} (hK : 0 < K) (M : FiniteDesign Θ) (D : Θ → FiniteDesign Ω)
    (A : Θ × Ω → Prop) [DecidablePred A] :
    (prodDesign fun _ : Fin K => M).E (mcProb D A) = (mixDesign M D).Pr A := by
  unfold mcProb
  rw [FiniteDesign.E_sum]
  simp only [FiniteDesign.E_const_mul]
  have : ∀ k : Fin K, (prodDesign fun _ : Fin K => M).E
      (fun θs => (D (θs k)).Pr (fun ω => A (θs k, ω))) = (mixDesign M D).Pr A := fun k => by
    rw [FiniteDesign.E_prod_apply (fun _ : Fin K => M) k
      (fun θ => (D θ).Pr (fun ω => A (θ, ω))), Pr_mixDesign]
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  field_simp

/-- [The Monte Carlo estimate from `K` independent draws has variance
`Var_θ Pr(A | θ)/K`](goal). -/
theorem var_mcProb {K : ℕ} (M : FiniteDesign Θ) (D : Θ → FiniteDesign Ω) (A : Θ × Ω → Prop)
    [DecidablePred A] :
    (prodDesign fun _ : Fin K => M).Var (mcProb D A)
      = M.Var (fun θ => (D θ).Pr (fun ω => A (θ, ω))) / K := by
  unfold mcProb
  rw [FiniteDesign.Var_prod_linear_comb (fun _ : Fin K => M) (fun _ => 1 / (K : ℝ))
    (fun _ θ => (D θ).Pr (fun ω => A (θ, ω)))]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  · have : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
    field_simp

/-- **Theorem 4.5, generic part.** With [`K ≥ 1` independent draws](hyp:hK) and [an event of
positive probability `π`](hyp:hπ), [the relative error of the Monte Carlo estimate has mean square
at most `(1 − π)/(Kπ)`](goal). Theorem 4.5 then follows from `π ≥ p/|B₂(i)|`. -/
theorem mse_rel_mcProb_le {K : ℕ} (hK : 0 < K) (M : FiniteDesign Θ) (D : Θ → FiniteDesign Ω)
    (A : Θ × Ω → Prop) [DecidablePred A] (hπ : 0 < (mixDesign M D).Pr A) :
    (prodDesign fun _ : Fin K => M).E
        (fun θs => ((mcProb D A θs - (mixDesign M D).Pr A) / (mixDesign M D).Pr A) ^ 2)
      ≤ (1 - (mixDesign M D).Pr A) / (K * (mixDesign M D).Pr A) := by
  set P := prodDesign fun _ : Fin K => M
  set π := (mixDesign M D).Pr A
  have hE := E_mcProb hK M D A
  have hvar : P.E (fun θs => ((mcProb D A θs - π) / π) ^ 2) = P.Var (mcProb D A) / π ^ 2 := by
    unfold FiniteDesign.Var
    rw [hE, div_eq_mul_inv, ← FiniteDesign.E_mul_const]
    exact P.E_congr fun θs => by rw [div_pow, div_eq_mul_inv]
  rw [hvar, var_mcProb]
  have hv := var_condProb_le M D A
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hv (le_of_lt (mul_pos hK' hπ)),
    show 0 ≤ π by linarith]

end ExperimentLib

/-! ### Deprecated names

These names were `export`ed here before JRN-696. They are `protected`, so a bare name inside
`namespace ExperimentLib` resolves to the canonical declaration when that is opened. -/

namespace ExperimentLib

@[deprecated (since := "2026-12-13")]
protected alias uniformDesign := Statistics.DesignBased.uniformDesign
@[deprecated (since := "2026-12-13")]
protected alias E_uniformDesign := Statistics.DesignBased.E_uniformDesign
@[deprecated (since := "2026-12-13")]
protected alias E_uniformDesign_comp := Statistics.DesignBased.E_uniformDesign_comp

end ExperimentLib
