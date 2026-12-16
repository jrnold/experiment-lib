module

public import ExperimentLib.Statistics.DesignBased.BalancedClusterDIM

/-!
# One-sided bipartite experiments: doses, exposures, and the folded graph

The setting of Brennan, Mirrokni, and Pouget-Abadie (2022) [brennan2022]: experimental units `ι`
are assigned `Z_i = ±1` and measured; interference units `σ` mediate interference through
nonnegative weights `w_is`. Each interference unit receives a dose, the weighted average of its
neighbours' assignments, and each experimental unit an exposure, the weighted average of its
neighbours' doses (Equation (2)). The exposure is linear in the assignment, `e = CZ`
(Lemma F.3), and the folded-graph objective `H(C)` sums `C_ij` over pairs in different clusters.

## Main definitions

* `dose w Z s`, `expo w Z i`: Equation (2).
* `cmat w i j`: the folded-graph weight `Σ_s (w_is / Σ_s w_is)(w_js / Σ_k w_ks)` (Lemma F.3).
* `hObj w clus`: the clustering objective `H(C) = Σ_i Σ_{j ∉ C(i)} C_ij` (Lemma 3.2).
* `linOutcome w α β γ`: the linear potential outcomes model of Equation (1).
* `genOutcome w g`: the outcome `Y_i = g_i(Z_i, e_i)` of Section 4 and Appendix F.
* `tauStar g`: `(1/N) Σ_i (g_i(1, 1) − g_i(−1, −1))`.

## Main results

* `expo_eq_cmat` (Lemma F.3), `expo_update_sub` (Equation (3)).
* `sum_cmat_eq_one`, `cmat_nonneg`, `expo_mem_Icc`: `C` is row-stochastic and `e_i ∈ [−1, 1]`.
* `linOutcome_eq`, `gate_genOutcome`: the bridges to the general `linExpOutcome` and `gate`.

## References

* [brennan2022]
-/

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased
open ExperimentLib.Statistics.DesignBased

namespace ExperimentLib.BrennanMirrokniPougetAbadie

variable {ι σ : Type*} [Fintype ι] [Fintype σ]

/-- The [dose of interference unit `s`](goal) under [weights `w`](hyp:w) and [an assignment
`Z`](hyp:Z): `d_s = Σ_i w_is Z_i / Σ_i w_is` (Equation (2); `0` for an isolated `s`). -/
noncomputable def dose (w : ι → σ → ℝ) (Z : ι → ℝ) (s : σ) : ℝ :=
  (∑ i, w i s * Z i) / ∑ i, w i s

/-- The [exposure of experimental unit `i`](goal) under [weights `w`](hyp:w) and [an assignment
`Z`](hyp:Z): `e_i = Σ_s w_is d_s / Σ_s w_is` (Equation (2)). -/
noncomputable def expo (w : ι → σ → ℝ) (Z : ι → ℝ) (i : ι) : ℝ :=
  (∑ s, w i s * dose w Z s) / ∑ s, w i s

/-- The [folded-graph weight](goal) `C_ij = Σ_s (w_is / Σ_s w_is)(w_js / Σ_k w_ks)` of
[weights `w`](hyp:w) (Lemma F.3). -/
noncomputable def cmat (w : ι → σ → ℝ) (i j : ι) : ℝ :=
  ∑ s, w i s / (∑ t, w i t) * (w j s / ∑ k, w k s)

/-- The [clustering objective](goal) `H(C) = Σ_i Σ_{j ∉ C(i)} C_ij` for [weights `w`](hyp:w)
and [a clustering](hyp:clus) (Lemma 3.2). -/
noncomputable def hObj {κ : Type*} [DecidableEq κ] (w : ι → σ → ℝ) (clus : ι → κ) : ℝ :=
  ∑ i, ∑ j, if clus i = clus j then 0 else cmat w i j

/-- The [linear potential outcomes model](goal) of Equation (1),
`Y_i(Z) = α_i + β_i Z_i + γ_i e_i`, with [unit coefficients](hyp:α,β,γ) and the exposure of
[weights `w`](hyp:w), on Boolean assignments read as `±1`. -/
noncomputable def linOutcome (w : ι → σ → ℝ) (α β γ : ι → ℝ) : ι → (ι → Bool) → ℝ :=
  fun i d => α i + β i * pm (d i) + γ i * expo w (fun j => pm (d j)) i

/-- The [potential outcome `Y_i = g_i(Z_i, e_i)`](goal) for [response functions `g`](hyp:g) and
the exposure of [weights `w`](hyp:w) (Section 4, Appendix F). -/
noncomputable def genOutcome (w : ι → σ → ℝ) (g : ι → ℝ → ℝ → ℝ) : ι → (ι → Bool) → ℝ :=
  fun i d => g i (pm (d i)) (expo w (fun j => pm (d j)) i)

/-- The [all-or-nothing contrast](goal) `τ* = (1/N) Σ_i (g_i(1, 1) − g_i(−1, −1))` of
[response functions `g`](hyp:g). -/
noncomputable def tauStar (g : ι → ℝ → ℝ → ℝ) : ℝ :=
  (1 / (Fintype.card ι : ℝ)) * ∑ i, (g i 1 1 - g i (-1) (-1))

/-- **Lemma F.3.** For [any weights and assignment](hyp:w,Z), [the exposure is linear in the
assignment, `e = CZ`](goal). -/
theorem expo_eq_cmat (w : ι → σ → ℝ) (Z : ι → ℝ) (i : ι) :
    expo w Z i = ∑ j, cmat w i j * Z j := by
  unfold expo dose cmat
  simp only [Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ => ?_
  by_cases hi : ∑ t, w i t = 0
  · simp [hi]
  by_cases hs : ∑ k, w k s = 0
  · simp [hs]
  field_simp

/-- **Equation (3).** Flipping [unit `j`'s assignment](hyp:j) from `−1` to `1` moves [unit `i`'s
exposure by `2 C_ij`](goal), for [any weights and assignment](hyp:w,Z). -/
theorem expo_update_sub [DecidableEq ι] (w : ι → σ → ℝ) (Z : ι → ℝ) (i j : ι) :
    expo w (Function.update Z j 1) i - expo w (Function.update Z j (-1)) i = 2 * cmat w i j := by
  rw [expo_eq_cmat, expo_eq_cmat, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single j (fun k _ hk => by simp [Function.update_of_ne hk])
    (by simp)]
  simp only [Function.update_self]
  ring

variable (w : ι → σ → ℝ)

/-- With [nonnegative weights](hyp:hw), [every folded-graph weight is nonnegative](goal). -/
theorem cmat_nonneg (hw : ∀ i s, 0 ≤ w i s) (i j : ι) : 0 ≤ cmat w i j :=
  Finset.sum_nonneg fun s _ => mul_nonneg
    (div_nonneg (hw i s) (Finset.sum_nonneg fun t _ => hw i t))
    (div_nonneg (hw j s) (Finset.sum_nonneg fun k _ => hw k s))

/-- With [nonnegative weights and unit `i` of positive degree](hyp:hw,hdeg), [row `i` of the
folded graph sums to one](goal). -/
theorem sum_cmat_eq_one (hw : ∀ i s, 0 ≤ w i s) (i : ι) (hdeg : 0 < ∑ s, w i s) :
    ∑ j, cmat w i j = 1 := by
  unfold cmat
  rw [Finset.sum_comm]
  have hterm : ∀ s, ∑ j, w i s / (∑ t, w i t) * (w j s / ∑ k, w k s)
      = w i s / ∑ t, w i t := fun s => by
    rw [← Finset.mul_sum, ← Finset.sum_div]
    by_cases hs : ∑ k, w k s = 0
    · have : w i s = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hw k s)).1 hs i (Finset.mem_univ _)
      simp [this]
    · rw [div_self hs, mul_one]
  simp only [hterm]
  rw [← Finset.sum_div, div_self hdeg.ne']

/-- With [nonnegative weights and unit `i` of positive degree](hyp:hw,hdeg), [the exposure of a
`±1` assignment lies in `[−1, 1]`](goal). -/
theorem expo_mem_Icc (hw : ∀ i s, 0 ≤ w i s) (i : ι) (hdeg : 0 < ∑ s, w i s) (d : ι → Bool) :
    expo w (fun j => pm (d j)) i ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [expo_eq_cmat]
  have hrow := sum_cmat_eq_one w hw i hdeg
  have hb : ∀ j, -cmat w i j ≤ cmat w i j * pm (d j) ∧ cmat w i j * pm (d j) ≤ cmat w i j :=
    fun j => by
      have := cmat_nonneg w hw i j
      cases d j <;> simp [pm] <;> linarith
  constructor
  · rw [← hrow, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun j _ => (hb j).1
  · rw [← hrow]
    exact Finset.sum_le_sum fun j _ => (hb j).2

/-- Equation (1) is the general linear exposure model with `C = cmat w`. -/
theorem linOutcome_eq (α β γ : ι → ℝ) :
    linOutcome w α β γ = linExpOutcome α β γ (cmat w) := by
  funext i d
  simp only [linOutcome, linExpOutcome, expo_eq_cmat]

/-- With [nonnegative weights and every unit of positive degree](hyp:hw,hdeg), [the average
total effect of `Y_i = g_i(Z_i, e_i)` is `τ*`](goal): `e_i(±1) = ±1`. -/
theorem gate_genOutcome (hw : ∀ i s, 0 ≤ w i s) (hdeg : ∀ i, 0 < ∑ s, w i s)
    (g : ι → ℝ → ℝ → ℝ) : gate (genOutcome w g) = tauStar g := by
  unfold gate tauStar genOutcome
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : expo w (fun _ => (1 : ℝ)) i = 1 := by
    rw [expo_eq_cmat]; simp [sum_cmat_eq_one w hw i (hdeg i)]
  have h0 : expo w (fun _ => (-1 : ℝ)) i = -1 := by
    rw [expo_eq_cmat]; simp [sum_cmat_eq_one w hw i (hdeg i)]
  simp only [pm, ite_true, Bool.false_eq_true, ite_false, h1, h0]

end ExperimentLib.BrennanMirrokniPougetAbadie
