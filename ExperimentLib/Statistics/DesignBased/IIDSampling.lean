module

public import Causalean.Experimentation.DesignBased.ProductVariance

/-!
# Independent sampling from a finite superpopulation

`n` independent draws from a finite design `D` (`iidDesign`), and two independent arms of `nt`
and `nc` draws (`expDesign`), with the sample and arm means. These are the sampling models of
online A/B tests in which users are independent draws from a superpopulation [deng2013].

## Main definitions

* `iidDesign D n`: `n` independent draws from `D`, a product design.
* `sampleMean f`: the sample mean `n⁻¹ ∑ᵢ f(wᵢ)`.
* `expDesign D nt nc`: `nt + nc` independent draws; the first `nt` form the treatment arm.
* `meanT f`, `meanC f`: the treatment-arm and control-arm means.

## Main results

* `E_sampleMean`, `Var_sampleMean`: the sample mean is unbiased with variance `Var f / n`.
* `E_meanT`, `E_meanC`: the arm means are unbiased.

## Implementation notes

Moved from `Papers/DengXuKohaviWalker/Sampling.lean`, which DengHagarStevens and
DengYuanTriggering imported for these definitions.

## References

* [deng2013]
-/

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib.Statistics.DesignBased

variable {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω)

/-! ### One sample of `n` independent draws -/

/-- `n` independent draws from `D`. -/
def iidDesign (n : ℕ) : FiniteDesign (Fin n → Ω) :=
  prodDesign (α := fun _ => Ω) (fun _ : Fin n => D)

/-- The sample mean `f̄ = n⁻¹ ∑ᵢ f(wᵢ)`. -/
noncomputable def sampleMean {n : ℕ} (f : Ω → ℝ) (w : Fin n → Ω) : ℝ :=
  (1 / (n : ℝ)) * ∑ i, f (w i)

omit [Fintype Ω] in
lemma sampleMean_cv {n : ℕ} (f g : Ω → ℝ) (θ : ℝ) (w : Fin n → Ω) :
    sampleMean (fun u => f u - θ * g u) w = sampleMean f w - θ * sampleMean g w := by
  unfold sampleMean; rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; ring

/-- The sample mean is unbiased. -/
theorem E_sampleMean {n : ℕ} (hn : 0 < n) (f : Ω → ℝ) :
    (iidDesign D n).E (sampleMean f) = D.E f := by
  unfold sampleMean iidDesign
  rw [FiniteDesign.E_const_mul, FiniteDesign.E_sum]
  simp only [FiniteDesign.E_prod_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

/-- `var(f̄) = var f / n`. -/
theorem Var_sampleMean {n : ℕ} (f : Ω → ℝ) :
    (iidDesign D n).Var (sampleMean f) = D.Var f / n := by
  have h : ∀ w : Fin n → Ω, sampleMean f w = ∑ i, (fun _ => 1 / (n : ℝ)) i * (fun _ => f) i (w i) :=
    fun w => by unfold sampleMean; rw [Finset.mul_sum]
  rw [FiniteDesign.Var_congr _ h]
  unfold iidDesign
  rw [FiniteDesign.Var_prod_linear_comb]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0; simp
  · have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp

/-! ### Two arms -/

/-- `nt + nc` independent draws from `D`: the first `nt` are the treatment arm. -/
def expDesign (nt nc : ℕ) : FiniteDesign (Fin nt ⊕ Fin nc → Ω) :=
  prodDesign (α := fun _ => Ω) (fun _ : Fin nt ⊕ Fin nc => D)

/-- The treatment-arm mean of `f`. -/
noncomputable def meanT {nt nc : ℕ} (f : Ω → ℝ) (w : Fin nt ⊕ Fin nc → Ω) : ℝ :=
  (1 / (nt : ℝ)) * ∑ j, f (w (Sum.inl j))

/-- The control-arm mean of `f`. -/
noncomputable def meanC {nt nc : ℕ} (f : Ω → ℝ) (w : Fin nt ⊕ Fin nc → Ω) : ℝ :=
  (1 / (nc : ℝ)) * ∑ j, f (w (Sum.inr j))

variable {nt nc : ℕ}

omit [Fintype Ω] in
lemma meanT_cv (f g : Ω → ℝ) (θ : ℝ) (w : Fin nt ⊕ Fin nc → Ω) :
    meanT (fun u => f u - θ * g u) w = meanT f w - θ * meanT g w := by
  unfold meanT; rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; ring

omit [Fintype Ω] in
lemma meanC_cv (f g : Ω → ℝ) (θ : ℝ) (w : Fin nt ⊕ Fin nc → Ω) :
    meanC (fun u => f u - θ * g u) w = meanC f w - θ * meanC g w := by
  unfold meanC; rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; ring

theorem E_meanT (hnt : 0 < nt) (f : Ω → ℝ) : (expDesign D nt nc).E (meanT f) = D.E f := by
  unfold meanT expDesign
  rw [FiniteDesign.E_const_mul, FiniteDesign.E_sum]
  simp only [FiniteDesign.E_prod_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have : (nt : ℝ) ≠ 0 := by exact_mod_cast hnt.ne'
  field_simp

theorem E_meanC (hnc : 0 < nc) (f : Ω → ℝ) : (expDesign D nt nc).E (meanC f) = D.E f := by
  unfold meanC expDesign
  rw [FiniteDesign.E_const_mul, FiniteDesign.E_sum]
  simp only [FiniteDesign.E_prod_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have : (nc : ℝ) ≠ 0 := by exact_mod_cast hnc.ne'
  field_simp

end ExperimentLib.Statistics.DesignBased
