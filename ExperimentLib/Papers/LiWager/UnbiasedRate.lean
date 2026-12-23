/-
Li & Wager (arXiv:2007.13302v6), Proposition 5 (`prop:unbiased_rate`): the variance of the unbiased
indirect-effect estimator `τ̂ᵁ_IND`.

The proposition says `Var(τ̂ᵁ_IND)/(nρₙ²) → ν` with `ν` built from `bᵢNᵢ`, `bᵢ = πfᵢ(1, π) +
(1 − π)fᵢ(0, π)`. The rate `nρₙ²` is right, but the proof relabels `∑ᵢ bᵢ(Mᵢ − πNᵢ)` as
`∑ᵢ bᵢNᵢ(Wᵢ − π)` where the weight on `Wᵢ − π` is `Aᵢ = ∑_{j ∈ Nᵢ} bⱼ` (`lw_sum_mul_nbrDev`), and
the display drops a factor `1/(π(1 − π))`. The exact variance of the linear term is
`∑ᵢ Aᵢ²/(n²π(1 − π))` (`lw_var_linear_term`).

Counterexamples: on the path `0 – 1 – 2` the three candidate values differ
(`lw_unbiased_rate_counterexample`); on the complete graph `Kₙ` (graphon `G ≡ 1`, `ρₙ = 1`) with
constant outcomes `Yᵢ ≡ c`, `Var(τ̂ᵁ_IND)/n` and `Var(τ̂ᵁ_TOT)/n` tend to `c²/(π(1 − π))`, while
the paper's `ν` is `c²` (`lw_unbiased_rate_complete_tendsto`,
`lw_unbiased_rate_complete_total_tendsto`). A corrected limit for general outcomes is not proved.
-/
module

public import ExperimentLib.Papers.LiWager.Unbiased

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased
open Causalean.Experimentation.UnknownInterference (htEst htSummand)

namespace ExperimentLib

variable {U : Type*} [Fintype U] [DecidableEq U]

/-! ### Proposition `prop:unbiased_rate`: the leading term and the counterexamples -/

/-- The [neighbor sum](goal) `Aᵢ = ∑_{j ∈ Nᵢ} bⱼ` of [unit weights](hyp:b) at [unit
`i`](hyp:i) in [a graph](hyp:G). -/
noncomputable def nbrSum (G : Graph U) (b : U → ℝ) (i : U) : ℝ := ∑ j ∈ G.N i, b j

/-- **The relabeling in the proof of `prop:unbiased_rate`, corrected.**
`∑ᵢ bᵢ(Mᵢ − πNᵢ) = ∑ᵢ Aᵢ(Wᵢ − π)` with `Aᵢ = ∑_{j ∈ Nᵢ} bⱼ`: the weight on `Wᵢ − π` sums the
neighbors' `b`, not `bᵢNᵢ`. -/
theorem lw_sum_mul_nbrDev (G : Graph U) (b : U → ℝ) (π : ℝ) (z : U → Bool) :
    ∑ i, b i * (numTreatedNbrs G z i - π * degR G i)
      = ∑ i, nbrSum G b i * (treatInd i z - π) := by
  simp only [numTreatedNbrs_sub, Finset.mul_sum]
  rw [sum_nbr_swap G (fun i j => b i * (treatInd j z - π))]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold nbrSum
  rw [Finset.sum_mul]

omit [Fintype U] in
/-- The paper's weight is right when `b` is constant on the neighborhood (as in its
stochastic-block-model discussion, eq. `why_unbiased_fail`): then `Aᵢ = bᵢNᵢ`. -/
theorem lw_nbrSum_of_const (G : Graph U) (b : U → ℝ) (i : U) (h : ∀ j ∈ G.N i, b j = b i) :
    nbrSum G b i = b i * degR G i := by
  unfold nbrSum degR
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul]
  ring

/-- `τ̂ᵁ_IND = (1/(nπ(1 − π))) ∑ᵢ Yᵢ(Mᵢ − πNᵢ)` (for `π ≠ 0, 1`). -/
lemma uIndEst_eq_dev (G : Graph U) (π : ℝ) (hπ0 : π ≠ 0) (hπ1 : 1 - π ≠ 0)
    (y : U → (U → Bool) → ℝ) (z : U → Bool) :
    uIndEst G π y z = 1 / ((Fintype.card U : ℝ) * (π * (1 - π)))
      * ∑ i, y i z * (numTreatedNbrs G z i - π * degR G i) := by
  unfold uIndEst
  have h : ∀ i, y i z * (numTreatedNbrs G z i / π - (degR G i - numTreatedNbrs G z i) / (1 - π))
      = 1 / (π * (1 - π)) * (y i z * (numTreatedNbrs G z i - π * degR G i)) := fun i => by
    field_simp
    ring
  simp only [h, ← Finset.mul_sum]
  simp only [one_div, mul_inv]
  ring

/-- **The exact split of `τ̂ᵁ_IND` in the proof of `prop:unbiased_rate`** (`B₁ + B₂`, with
eq. `baseline_split`). Under anonymous interference, with `bᵢ = πfᵢ(1, π) + (1 − π)fᵢ(0, π)` and
`αᵢ = fᵢ(1, π) − fᵢ(0, π)`, `τ̂ᵁ_IND` is the linear term `(1/(nπ(1 − π))) ∑ᵢ Aᵢ(Wᵢ − π)`, the
bilinear term in `αᵢ`, and the interference remainder. -/
theorem lw_uInd_decomp (G : Graph U) (π : ℝ) (hπ0 : π ≠ 0) (hπ1 : 1 - π ≠ 0)
    (f : U → Bool → ℝ → ℝ) (z : U → Bool) :
    uIndEst G π (anonOutcome G f) z
      = 1 / ((Fintype.card U : ℝ) * (π * (1 - π))) * ∑ i,
          nbrSum G (fun j => π * f j true π + (1 - π) * f j false π) i * (treatInd i z - π)
      + 1 / ((Fintype.card U : ℝ) * (π * (1 - π))) * ∑ i,
          (treatInd i z - π) * (f i true π - f i false π) * (numTreatedNbrs G z i - π * degR G i)
      + 1 / ((Fintype.card U : ℝ) * (π * (1 - π))) * ∑ i,
          (f i (z i) (fracTreated G z i) - f i (z i) π) *
            (numTreatedNbrs G z i - π * degR G i) := by
  rw [uIndEst_eq_dev G π hπ0 hπ1, ← lw_sum_mul_nbrDev, ← mul_add, ← mul_add,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold anonOutcome treatInd
  cases z i <;> simp <;> ring

/-- The variance of a linear form in the centered coins: under Bernoulli(`π`), `0 < π < 1`, for
fixed weights `a`, `Var((1/(nπ(1 − π))) ∑ᵢ aᵢ(Wᵢ − π)) = ∑ᵢ aᵢ²/(n²π(1 − π))`. -/
lemma lw_var_linForm (π : ℝ) (hπ0 : 0 < π) (hπ1 : π < 1) (a : U → ℝ) :
    (bernC π hπ0.le hπ1.le).Var (fun z => 1 / ((Fintype.card U : ℝ) * (π * (1 - π)))
        * ∑ i, a i * (treatInd i z - π))
      = (∑ i, a i ^ 2) / ((Fintype.card U : ℝ) ^ 2 * (π * (1 - π))) := by
  set D := bernC (U := U) π hπ0.le hπ1.le with hD
  have hpq : π * (1 - π) ≠ 0 := (mul_pos hπ0 (by linarith)).ne'
  rw [FiniteDesign.Var_eq, D.E_const_mul, E_linForm, mul_zero,
    D.E_congr (fun z => mul_pow (1 / ((Fintype.card U : ℝ) * (π * (1 - π))))
      (∑ i, a i * (treatInd i z - π)) 2), D.E_const_mul, E_linForm_sq]
  by_cases hn : (Fintype.card U : ℝ) = 0
  · simp [hn]
  · field_simp
    ring

/-- **The variance of the leading term in `prop:unbiased_rate`.** Under
Bernoulli(`π`), `0 < π < 1`, for any weights `b`,
`Var((1/(nπ(1 − π))) ∑ᵢ Aᵢ(Wᵢ − π)) = ∑ᵢ Aᵢ²/(n²π(1 − π))`, `Aᵢ = ∑_{j ∈ Nᵢ} bⱼ`. -/
theorem lw_var_linear_term (G : Graph U) (π : ℝ) (hπ0 : 0 < π) (hπ1 : π < 1) (b : U → ℝ) :
    (bernC π hπ0.le hπ1.le).Var (fun z => 1 / ((Fintype.card U : ℝ) * (π * (1 - π)))
        * ∑ i, nbrSum G b i * (treatInd i z - π))
      = (∑ i, nbrSum G b i ^ 2) / ((Fintype.card U : ℝ) ^ 2 * (π * (1 - π))) :=
  lw_var_linForm π hπ0 hπ1 (nbrSum G b)

/-- **The variance of `τ̂ᵁ_IND` with outcomes `Yᵢ ≡ bᵢ`** (no effects at all, `τ̄_IND = 0`), where
the linear term is the whole estimator: `∑ᵢ Aᵢ²/(n²π(1 − π))`. -/
theorem lw_var_uInd_const (G : Graph U) (π : ℝ) (hπ0 : 0 < π) (hπ1 : π < 1) (b : U → ℝ) :
    (bernC π hπ0.le hπ1.le).Var (uIndEst G π (fun i _ => b i))
      = (∑ i, nbrSum G b i ^ 2) / ((Fintype.card U : ℝ) ^ 2 * (π * (1 - π))) := by
  rw [← lw_var_linear_term G π hπ0 hπ1 b]
  refine FiniteDesign.Var_congr _ fun z => ?_
  rw [uIndEst_eq_dev G π hπ0.ne' (sub_ne_zero.mpr hπ1.ne'), lw_sum_mul_nbrDev]

/-- **The variance of `τ̂ᵁ_TOT` with outcomes `Yᵢ ≡ bᵢ`**: `∑ᵢ (Aᵢ + bᵢ)²/(n²π(1 − π))`. The
direct (HT) part adds `bᵢ` to the weight `Aᵢ` on `Wᵢ − π`. -/
theorem lw_var_uTot_const (G : Graph U) (π : ℝ) (hπ0 : 0 < π) (hπ1 : π < 1) (b : U → ℝ) :
    (bernC π hπ0.le hπ1.le).Var (uTotEst G π (fun i _ => b i))
      = (∑ i, (nbrSum G b i + b i) ^ 2) / ((Fintype.card U : ℝ) ^ 2 * (π * (1 - π))) := by
  rw [← lw_var_linForm π hπ0 hπ1 (fun i => nbrSum G b i + b i)]
  refine FiniteDesign.Var_congr _ fun z => ?_
  have hp : π ≠ 0 := hπ0.ne'
  have hq : 1 - π ≠ 0 := sub_ne_zero.mpr hπ1.ne'
  rw [lw_uTot_eq_ht_add_uInd, uIndEst_eq_dev G π hp hq, lw_sum_mul_nbrDev, htEst_const_eq]
  have h : ∀ i, b i * (treatInd i z / π - (1 - treatInd i z) / (1 - π))
      = 1 / (π * (1 - π)) * (b i * (treatInd i z - π)) := fun i => by
    field_simp
    ring
  simp only [h, ← Finset.mul_sum, add_mul, Finset.sum_add_distrib]
  simp only [one_div, mul_inv]
  ring

/-- The [path `0 – 1 – 2`](goal). -/
def lwPath3 : Graph (Fin 3) where
  N := fun i => if i = 1 then {0, 2} else {1}
  symm := by decide
  irrefl := by decide

/-- **The printed variance in `prop:unbiased_rate` is wrong.** On the path `0 – 1 – 2` with
`Yᵢ ≡ bᵢ`, `b = (0, 1, 0)`, `π = 1/2`: `Var(τ̂ᵁ_IND) = 8/9` (`Aᵢ = (1, 0, 1)`), but the proof's
weight `bᵢNᵢ = (0, 2, 0)` gives `∑(bᵢNᵢ)²/(n²π(1 − π)) = 16/9`, and the displayed formula, which
also drops `1/(π(1 − π))`, gives `∑(bᵢNᵢ)²/n² = 4/9`. -/
theorem lw_unbiased_rate_counterexample :
    (bernC (U := Fin 3) (1 / 2) (by norm_num) (by norm_num)).Var
        (uIndEst lwPath3 (1 / 2) (fun i _ => if i = 1 then (1 : ℝ) else 0)) = 8 / 9
      ∧ (∑ i : Fin 3, ((if i = 1 then (1 : ℝ) else 0) * degR lwPath3 i) ^ 2)
          / ((3 : ℝ) ^ 2 * (1 / 2 * (1 - 1 / 2))) = 16 / 9
      ∧ (∑ i : Fin 3, ((if i = 1 then (1 : ℝ) else 0) * degR lwPath3 i) ^ 2) / (3 : ℝ) ^ 2
          = 4 / 9 := by
  have hdeg : ∀ i : Fin 3, degR lwPath3 i = if i = 1 then 2 else 1 := by
    intro i; fin_cases i <;> simp [degR, lwPath3]
  have hA : ∀ i : Fin 3, nbrSum lwPath3 (fun i => if i = 1 then (1 : ℝ) else 0) i
      = if i = 1 then 0 else 1 := by
    intro i; fin_cases i <;> simp [nbrSum, lwPath3]
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [lw_var_uInd_const lwPath3 (1 / 2) (by norm_num) (by norm_num), Fin.sum_univ_three]
    simp only [hA, Fintype.card_fin, if_neg h21, if_neg h01, if_true]
    norm_num
  · rw [Fin.sum_univ_three]
    simp only [hdeg, if_neg h21, if_neg h01, if_true]
    norm_num
  · rw [Fin.sum_univ_three]
    simp only [hdeg, if_neg h21, if_neg h01, if_true]
    norm_num

/-- **Lemma 24 (`lemm:M_pi_N_ai`), exactly.** Under Bernoulli(`π`), for [weights `a` fixed in
advance](hyp:a), [`E[(∑ᵢ (Mᵢ − πNᵢ)aᵢ)²] = π(1 − π)‖Ea‖²`](goal), `(Ea)ᵢ = ∑_{j ∈ Nᵢ} aⱼ`; by
Chebyshev the sum is `O_p(‖Ea‖)`, the lemma's claim. -/
theorem E_sq_sum_nbrDev_mul_eq (G : Graph U) (π : ℝ) (h0 : 0 ≤ π) (h1 : π ≤ 1) (a : U → ℝ) :
    (bernC π h0 h1).E (fun z => (∑ i, (numTreatedNbrs G z i - π * degR G i) * a i) ^ 2)
      = π * (1 - π) * ∑ i, nbrSum G a i ^ 2 := by
  have h : ∀ z, (∑ i, (numTreatedNbrs G z i - π * degR G i) * a i) ^ 2
      = (∑ i ∈ Finset.univ, nbrSum G a i * (treatInd i z - π)) ^ 2 := by
    intro z
    rw [← lw_sum_mul_nbrDev]
    congr 1
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [FiniteDesign.E_congr _ h, E_linForm_sq]
  ring

/-- The [complete graph](goal) on [a finite type](hyp:V). -/
def lwComplete (V : Type*) [Fintype V] [DecidableEq V] : Graph V where
  N i := Finset.univ.erase i
  symm i j := by simp [eq_comm]
  irrefl i := by simp

/-- **`Var(τ̂ᵁ_IND)` on `Kₙ` with constant outcomes.** On [the complete graph on `n ≥ 1`
units](hyp:hn) with [`0 < π < 1`](hyp:hπ0,hπ1) and outcomes `Yᵢ ≡ c` for [a constant](hyp:c),
[`Var(τ̂ᵁ_IND) = c²(n − 1)²/(nπ(1 − π))`](goal). -/
theorem lw_var_uInd_complete (n : ℕ) (hn : 1 ≤ n) (π : ℝ) (hπ0 : 0 < π) (hπ1 : π < 1) (c : ℝ) :
    (bernC (U := Fin n) π hπ0.le hπ1.le).Var (uIndEst (lwComplete (Fin n)) π (fun _ _ => c))
      = c ^ 2 * ((n : ℝ) - 1) ^ 2 / ((n : ℝ) * (π * (1 - π))) := by
  have hA : ∀ i : Fin n, nbrSum (lwComplete (Fin n)) (fun _ => c) i = c * ((n : ℝ) - 1) := by
    intro i
    simp [nbrSum, lwComplete, Finset.card_erase_of_mem, Nat.cast_sub hn]
    ring
  rw [lw_var_uInd_const _ π hπ0 hπ1 (fun _ => c)]
  simp only [hA, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hpq : 0 < π * (1 - π) := mul_pos hπ0 (by linarith)
  field_simp

/-- **Proposition 5's limit is wrong (asymptotic counterexample).** On `Kₙ` (`ρₙ = 1`) with
[`0 < π < 1`](hyp:hπ0,hπ1) and outcomes `Yᵢ ≡ c` for [a constant](hyp:c), [`Var(τ̂ᵁ_IND)/(nρₙ²)
→ c²/(π(1 − π))`](goal). For this population the paper's `ν` is `c²` under either reading
(`E[b(U′)G(U, U′)]²` or `E[b(U′)²G(U, U′)²]`, `b ≡ c`, `G ≡ 1`); see `lw_unbiased_rate_ne`. -/
theorem lw_unbiased_rate_complete_tendsto (π : ℝ) (hπ0 : 0 < π) (hπ1 : π < 1) (c : ℝ) :
    Filter.Tendsto (fun n : ℕ => (bernC (U := Fin n) π hπ0.le hπ1.le).Var
        (uIndEst (lwComplete (Fin n)) π (fun _ _ => c)) / ((n : ℝ) * 1 ^ 2))
      Filter.atTop (nhds (c ^ 2 / (π * (1 - π)))) := by
  have hpq : 0 < π * (1 - π) := mul_pos hπ0 (by linarith)
  have hlim : Filter.Tendsto (fun n : ℕ => c ^ 2 / (π * (1 - π)) * (1 - 1 / (n : ℝ)) ^ 2)
      Filter.atTop (nhds (c ^ 2 / (π * (1 - π)))) := by
    have h := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h2 := ((tendsto_const_nhds (x := (1 : ℝ))).sub h).pow 2
    simpa using (tendsto_const_nhds (x := c ^ 2 / (π * (1 - π)))).mul h2
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [lw_var_uInd_complete n hn π hπ0 hπ1 c]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  field_simp

/-- **Proposition 5's limit for `τ̂ᵁ_TOT` is wrong too.** On `Kₙ` (`ρₙ = 1`) with
[`0 < π < 1`](hyp:hπ0,hπ1) and outcomes `Yᵢ ≡ c` for [a constant](hyp:c), [`Var(τ̂ᵁ_TOT)/(nρₙ²)
→ c²/(π(1 − π))`](goal) (it equals the limit for every `n ≥ 1`), while the paper's `ν` is `c²`. -/
theorem lw_unbiased_rate_complete_total_tendsto (π : ℝ) (hπ0 : 0 < π) (hπ1 : π < 1) (c : ℝ) :
    Filter.Tendsto (fun n : ℕ => (bernC (U := Fin n) π hπ0.le hπ1.le).Var
        (uTotEst (lwComplete (Fin n)) π (fun _ _ => c)) / ((n : ℝ) * 1 ^ 2))
      Filter.atTop (nhds (c ^ 2 / (π * (1 - π)))) := by
  have hpq : 0 < π * (1 - π) := mul_pos hπ0 (by linarith)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hA : ∀ i : Fin n, nbrSum (lwComplete (Fin n)) (fun _ => c) i + c = c * (n : ℝ) := by
    intro i
    simp [nbrSum, lwComplete, Finset.card_erase_of_mem, Nat.cast_sub hn]
    ring
  rw [lw_var_uTot_const _ π hπ0 hπ1 (fun _ => c)]
  simp only [hA, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  field_simp

/-- The limit `c²/(π(1 − π))` is not the paper's `ν = c²` unless [`c = 0`](hyp:hc), since
`0 < π(1 − π) < 1`: [the two differ](goal). -/
theorem lw_unbiased_rate_ne (π : ℝ) (hπ0 : 0 < π) (hπ1 : π < 1) (c : ℝ) (hc : c ≠ 0) :
    c ^ 2 / (π * (1 - π)) ≠ c ^ 2 := by
  have hpq : 0 < π * (1 - π) := mul_pos hπ0 (by linarith)
  have hle : π * (1 - π) < 1 := by nlinarith [sq_nonneg (π - 1 / 2)]
  have hc2 : 0 < c ^ 2 := by positivity
  intro h
  rw [div_eq_iff hpq.ne'] at h
  nlinarith

end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib

@[deprecated (since := "2026-12-13")] alias lw_lemma24 := E_sq_sum_nbrDev_mul_eq

end ExperimentLib
