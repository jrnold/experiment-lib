module

public import ExperimentLib.Statistics.DesignBased.CompleteRandomization
public import Causalean.Experimentation.DesignBased.TwoStage
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Moments of linear statistics under one and two complete randomizations

The SMRD of Masoero et al. (2025) draws a uniform set of `I_T` of the `I` buyers and,
independently, a uniform set of `J_T` of the `J` sellers. Every estimator of §4 is built from
linear statistics `∑ᵢ 1{wᵢ = s} cᵢ` of one side (`s = true` for the selected units, `false` for
the others) and from their two-way products. This file computes their first and second moments.

## Main definitions

* `bsel s b`: the indicator `1{b = s}`; `linStat s c z = ∑ᵢ 1{zᵢ = s} cᵢ`.
* `piSide N K s`, `kap N K`, `sgn s s'`: the inclusion probability `K/N` or `(N − K)/N`, the
  constant `K(N − K)/(N(N − 1))`, and the sign `±1` of the covariance between two sides.
* `smrd IT JT`: the product of `crdOn IT` on the buyers and `crdOn JT` on the sellers.
* `twoStat sb ss x w = ∑ᵢ ∑ⱼ 1{w^B_i = sb} 1{w^S_j = ss} x_ij`.
* `P0`, `PB`, `PS`, `PT`: the four sums `∑ x x'`, `∑ᵢ rᵢ r'ᵢ`, `∑ⱼ cⱼ c'ⱼ`, `T T'` (row sums `r`,
  column sums `c`, totals `T`) in which every second moment is expressed.

## Main results

* `E_linStat`, `E_linStat_mul`: `E[∑ 1{z=s} c] = π_s ∑ c` and
  `E[(∑ 1{z=s} c)(∑ 1{z=s'} d)] = ±κ (∑ cd − ∑c ∑d / N) + π_s π_{s'} ∑c ∑d`. The case `s = s'`
  is the polarized form of `Var_crdOn_linear'` (PaperLib's
  `variance_sampleTotal_uniformSubsetMeasure`).
* `E_smrd`: expectations under the SMRD are iterated expectations.
* `E_twoStat`, `E_twoStat_mul`, `Cov_twoStat`: the first two moments of two-way statistics.

## Implementation notes

These are general facts about two independent complete randomizations (two-way sampling without
replacement, [cochran1977]); they live in the paper folder because the task kept the change to
this folder, and are candidates for `Statistics/DesignBased/`.
-/

@[expose] public section

open scoped BigOperators
open Finset Causalean.Experimentation.DesignBased Causalean.Experimentation.TwoStageInterference
  ExperimentLib.Statistics.DesignBased

set_option linter.unusedSectionVars false

namespace ExperimentLib.MasoeroEtAl

/-! ### One side -/

/-- The [indicator `1{b = s}`](goal) that [a unit with selection `b` is on side `s`](hyp:s,b). -/
def bsel (s b : Bool) : ℝ := if b = s then 1 else 0

@[simp] lemma bsel_true_true : bsel true true = 1 := rfl
@[simp] lemma bsel_true_false : bsel true false = 0 := rfl
@[simp] lemma bsel_false_true : bsel false true = 0 := rfl
@[simp] lemma bsel_false_false : bsel false false = 1 := rfl

/-- [`1{b = false} = 1 − 1{b = true}`](goal) for [any `b`](hyp:b). -/
lemma bsel_false (b : Bool) : bsel false b = 1 - bsel true b := by cases b <;> simp

/-- [Indicators are idempotent](goal), for [any side and selection](hyp:s,b). -/
lemma bsel_sq (s b : Bool) : bsel s b * bsel s b = bsel s b := by
  cases s <;> cases b <;> simp

/-- [Indicators are nonnegative](goal), for [any side and selection](hyp:s,b). -/
lemma bsel_nonneg (s b : Bool) : 0 ≤ bsel s b := by cases s <;> cases b <;> simp

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The [linear statistic `∑ᵢ 1{zᵢ = s} cᵢ`](goal) of [side `s`, coefficients `c` and selection
`z`](hyp:s,c,z). -/
def linStat (s : Bool) (c : U → ℝ) (z : U → Bool) : ℝ := ∑ i, bsel s (z i) * c i

/-- The [inclusion probability of side `s`](goal): `K/N` for the selected units and `(N − K)/N`
for the others, for [population `N` and selected count `K`](hyp:N,K,s). -/
noncomputable def piSide (N K : ℕ) (s : Bool) : ℝ :=
  if s then (K : ℝ) / N else ((N : ℝ) - K) / N

/-- The [constant `K(N − K)/(N(N − 1))`](goal) of [population `N` and selected count
`K`](hyp:N,K). -/
noncomputable def kap (N K : ℕ) : ℝ := (K : ℝ) * ((N : ℝ) - K) / ((N : ℝ) * ((N : ℝ) - 1))

/-- The [sign `+1` for the same side and `−1` for opposite sides](goal), for [sides
`s`, `s'`](hyp:s,s'). -/
def sgn (s s' : Bool) : ℝ := if s = s' then 1 else -1

/-- The [number of units on side `s`](goal): `K` selected and `N − K` not, for [population `N`
and selected count `K`](hyp:N,K,s). -/
noncomputable def cnt (N K : ℕ) (s : Bool) : ℝ := if s then (K : ℝ) else (N : ℝ) - K

/-- [`π_s = n_s / N`](goal), for [population `N`, count `K`, side `s`](hyp:N,K,s). -/
lemma piSide_eq_cnt (N K : ℕ) (s : Bool) : piSide N K s = cnt N K s / N := by
  cases s <;> rfl

/-- [`κ = n_s(N − n_s)/(N(N − 1))` on either side](goal), for [population `N`, count `K`, side
`s`](hyp:N,K,s). -/
lemma kap_eq_cnt (N K : ℕ) (s : Bool) :
    kap N K = cnt N K s * ((N : ℝ) - cnt N K s) / ((N : ℝ) * ((N : ℝ) - 1)) := by
  cases s <;> simp [kap, cnt]; ring

/-- [`linStat true c z = ∑ⱼ cⱼ 1{zⱼ}`](goal), the form of `Var_crdOn_linear'`, for [any
`c`, `z`](hyp:c,z). -/
lemma linStat_true_eq (c : U → ℝ) (z : U → Bool) :
    linStat true c z = ∑ j, c j * (if z j = true then (1 : ℝ) else 0) := by
  unfold linStat
  refine sum_congr rfl fun j _ => ?_
  cases z j <;> simp

/-- [The non-selected side is the total minus the selected side](goal), for [any
`c`, `z`](hyp:c,z). -/
lemma linStat_false_eq (c : U → ℝ) (z : U → Bool) :
    linStat false c z = ∑ i, c i - linStat true c z := by
  unfold linStat
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [bsel_false]; ring

/-- [`linStat` is additive in the coefficients](goal), for [any `c`, `d`, `z`](hyp:c,d,z). -/
lemma linStat_add (s : Bool) (c d : U → ℝ) (z : U → Bool) :
    linStat s (fun i => c i + d i) z = linStat s c z + linStat s d z := by
  unfold linStat; rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring

variable (K : ℕ) (hK : K ≤ Fintype.card U)

/-- [Unit `i` is on side `s` with probability `π_s`](goal) under [`crdOn K`](hyp:K,hK). -/
lemma E_bsel (s : Bool) (i : U) :
    (crdOn K hK).E (fun z => bsel s (z i)) = piSide (Fintype.card U) K s := by
  have hT : (fun z : U → Bool => bsel true (z i)) = FiniteDesign.ind fun w => w i = true := by
    funext z; cases h : z i <;> simp [h, FiniteDesign.ind]
  have hN : (0 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩
  cases s
  · have hF : (fun z : U → Bool => bsel false (z i)) =
        fun z => 1 - FiniteDesign.ind (fun w => w i = true) z := by
      funext z; cases h : z i <;> simp [h, FiniteDesign.ind]
    rw [hF, FiniteDesign.E_sub, FiniteDesign.E_const, crdOn_mean, piSide]
    simp only [Bool.false_eq_true, ↓reduceIte]
    field_simp
  · rw [hT, crdOn_mean]; rfl

/-- **First moment.** [`E[∑ᵢ 1{zᵢ = s} cᵢ] = π_s ∑ᵢ cᵢ`](goal) under [`crdOn K`](hyp:K,hK). -/
theorem E_linStat (s : Bool) (c : U → ℝ) :
    (crdOn K hK).E (linStat s c) = piSide (Fintype.card U) K s * ∑ i, c i := by
  unfold linStat
  rw [FiniteDesign.E_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [FiniteDesign.E_mul_const, E_bsel]

/-- [The second moment of the selected-side statistic](goal):
`E[(∑ zᵢcᵢ)²] = (K/N)(1 − K/N)/(N − 1)·(N∑c² − (∑c)²) + (K/N ∑c)²`, under [`crdOn K` with
`N ≥ 2`](hyp:hK,hN). From `Var_crdOn_linear'`. -/
lemma E_linStat_true_sq (hN : 2 ≤ Fintype.card U) (c : U → ℝ) :
    (crdOn K hK).E (fun z => linStat true c z ^ 2) =
      (K : ℝ) / Fintype.card U * (1 - (K : ℝ) / Fintype.card U) / ((Fintype.card U : ℝ) - 1) *
        ((Fintype.card U : ℝ) * ∑ j, c j ^ 2 - (∑ j, c j) ^ 2) +
      ((K : ℝ) / Fintype.card U * ∑ j, c j) ^ 2 := by
  have hV := Var_crdOn_linear' K hK hN c
  rw [FiniteDesign.Var_eq] at hV
  have hfun : linStat true c = fun z => ∑ j, c j * (if z j = true then (1 : ℝ) else 0) :=
    funext (linStat_true_eq c)
  have hE := E_linStat K hK true c
  simp only [piSide, ite_true] at hE
  rw [hfun] at hE
  have hsq : (fun z => linStat true c z ^ 2) =
      fun z => (∑ j, c j * (if z j = true then (1 : ℝ) else 0)) ^ 2 := by
    funext z; rw [linStat_true_eq]
  rw [hsq]
  rw [hE] at hV
  linarith

/-- **Second moment, selected side.**
[`E[(∑ zᵢcᵢ)(∑ zᵢdᵢ)] = κ(∑cd − ∑c∑d/N) + (K/N)²∑c∑d`](goal) under [`crdOn K` with
`N ≥ 2`](hyp:hK,hN). -/
lemma E_linStat_true_mul (hN : 2 ≤ Fintype.card U) (c d : U → ℝ) :
    (crdOn K hK).E (fun z => linStat true c z * linStat true d z) =
      kap (Fintype.card U) K *
          (∑ i, c i * d i - (∑ i, c i) * (∑ i, d i) / Fintype.card U) +
        piSide (Fintype.card U) K true * piSide (Fintype.card U) K true *
          (∑ i, c i) * (∑ i, d i) := by
  have hpt : ∀ z, linStat true c z * linStat true d z =
      (linStat true (fun i => c i + d i) z ^ 2 - linStat true c z ^ 2 -
        linStat true d z ^ 2) / 2 := by
    intro z; rw [linStat_add]; ring
  rw [FiniteDesign.E_congr _ hpt]
  have hlin : (crdOn K hK).E (fun z => (linStat true (fun i => c i + d i) z ^ 2 -
        linStat true c z ^ 2 - linStat true d z ^ 2) / 2) =
      ((crdOn K hK).E (fun z => linStat true (fun i => c i + d i) z ^ 2) -
        (crdOn K hK).E (fun z => linStat true c z ^ 2) -
        (crdOn K hK).E (fun z => linStat true d z ^ 2)) / 2 := by
    simp only [div_eq_mul_inv]
    rw [FiniteDesign.E_mul_const, FiniteDesign.E_sub, FiniteDesign.E_sub]
  rw [hlin, E_linStat_true_sq K hK hN, E_linStat_true_sq K hK hN, E_linStat_true_sq K hK hN]
  have hN' : (2 : ℝ) ≤ Fintype.card U := by exact_mod_cast hN
  have h0 : (Fintype.card U : ℝ) ≠ 0 := by linarith
  have h1 : (Fintype.card U : ℝ) - 1 ≠ 0 := by linarith
  have hs1 : ∑ i, (c i + d i) ^ 2 = ∑ i, c i ^ 2 + 2 * ∑ i, c i * d i + ∑ i, d i ^ 2 := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have hs2 : ∑ i, (c i + d i) = ∑ i, c i + ∑ i, d i := sum_add_distrib
  rw [hs1, hs2]
  simp only [kap, piSide, ite_true]
  field_simp
  ring

/-- **Second moment, any sides.** For [sides `s`, `s'`](hyp:s,s'),
[`E[(∑ 1{zᵢ=s}cᵢ)(∑ 1{zᵢ=s'}dᵢ)] = ±κ(∑cd − ∑c∑d/N) + π_s π_{s'} ∑c ∑d`](goal), with `+` for
the same side and `−` for opposite sides, under [`crdOn K` with `N ≥ 2`](hyp:hK,hN). -/
theorem E_linStat_mul (hN : 2 ≤ Fintype.card U) (s s' : Bool) (c d : U → ℝ) :
    (crdOn K hK).E (fun z => linStat s c z * linStat s' d z) =
      sgn s s' * kap (Fintype.card U) K *
          (∑ i, c i * d i - (∑ i, c i) * (∑ i, d i) / Fintype.card U) +
        piSide (Fintype.card U) K s * piSide (Fintype.card U) K s' *
          (∑ i, c i) * (∑ i, d i) := by
  have hN' : (2 : ℝ) ≤ Fintype.card U := by exact_mod_cast hN
  have h0 : (Fintype.card U : ℝ) ≠ 0 := by linarith
  have hTT := E_linStat_true_mul K hK hN c d
  have hEc := E_linStat K hK true c
  have hEd := E_linStat K hK true d
  cases s <;> cases s'
  · -- false, false
    have hpt : ∀ z, linStat false c z * linStat false d z =
        (∑ i, c i) * (∑ i, d i) - (∑ i, c i) * linStat true d z -
          (∑ i, d i) * linStat true c z + linStat true c z * linStat true d z := by
      intro z; rw [linStat_false_eq, linStat_false_eq]; ring
    rw [FiniteDesign.E_congr _ hpt, FiniteDesign.E_add, FiniteDesign.E_sub, FiniteDesign.E_sub,
      FiniteDesign.E_const, FiniteDesign.E_const_mul, FiniteDesign.E_const_mul, hTT, hEc, hEd]
    simp only [sgn, piSide, ite_true, ite_false, Bool.false_eq_true]
    field_simp
    ring
  · -- false, true
    have hpt : ∀ z, linStat false c z * linStat true d z =
        (∑ i, c i) * linStat true d z - linStat true c z * linStat true d z := by
      intro z; rw [linStat_false_eq]; ring
    rw [FiniteDesign.E_congr _ hpt, FiniteDesign.E_sub, FiniteDesign.E_const_mul, hTT, hEd]
    simp only [sgn, piSide, ite_true, ite_false, Bool.false_eq_true]
    field_simp
    ring
  · -- true, false
    have hpt : ∀ z, linStat true c z * linStat false d z =
        (∑ i, d i) * linStat true c z - linStat true c z * linStat true d z := by
      intro z; rw [linStat_false_eq]; ring
    rw [FiniteDesign.E_congr _ hpt, FiniteDesign.E_sub, FiniteDesign.E_const_mul, hTT, hEc]
    simp only [sgn, piSide, ite_true, ite_false, Bool.false_eq_true, Bool.true_eq_false]
    field_simp
    ring
  · -- true, true
    rw [hTT]; simp [sgn]

/-- [On the support of `crdOn K`, side `s` has `n_s` units](goal): `∑ᵢ 1{zᵢ = s} = n_s`, for
[a selection of positive probability](hyp:hz). -/
lemma sum_bsel_of_supp (s : Bool) (z : U → Bool) (hz : (crdOn K hK).p z ≠ 0) :
    ∑ i, bsel s (z i) = cnt (Fintype.card U) K s := by
  have h := crdOn_supp K hK z hz
  have hT : ∑ i, bsel true (z i) = (K : ℝ) := by
    rw [← h]; exact sum_congr rfl fun i _ => by cases h' : z i <;> simp [h', FiniteDesign.ind]
  cases s
  · simp only [bsel_false, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, hT, cnt,
      Bool.false_eq_true, ite_false]
  · simpa [cnt] using hT

/-! ### Two sides: the SMRD -/

variable {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]

/-- The [simple multiple randomization design](goal) (Definition 3.4): a uniform set of
[`I_T` buyers and, independently, a uniform set of `J_T` sellers](hyp:IT,JT,hI,hJ). -/
noncomputable def smrd (IT JT : ℕ) (hI : IT ≤ Fintype.card B) (hJ : JT ≤ Fintype.card S) :
    FiniteDesign ((B → Bool) × (S → Bool)) :=
  compoundCore (crdOn IT hI) (fun _ => crdOn JT hJ)

/-- [Expectations under the SMRD are iterated expectations](goal), for [any statistic
`F`](hyp:F). -/
theorem E_smrd (IT JT : ℕ) (hI : IT ≤ Fintype.card B) (hJ : JT ≤ Fintype.card S)
    (F : (B → Bool) × (S → Bool) → ℝ) :
    (smrd IT JT hI hJ).E F =
      (crdOn IT hI).E (fun wb => (crdOn JT hJ).E (fun ws => F (wb, ws))) := by
  simp only [FiniteDesign.E, smrd, compoundCore]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun wb _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun ws _ => by ring

/-- [Statistics that agree on the support of the SMRD have the same expectation](goal), for
[statistics `F`, `G` agreeing wherever both buyer and seller draws have positive
probability](hyp:h). -/
theorem E_smrd_congr_supp (IT JT : ℕ) (hI : IT ≤ Fintype.card B) (hJ : JT ≤ Fintype.card S)
    {F G : (B → Bool) × (S → Bool) → ℝ}
    (h : ∀ wb ws, (crdOn IT hI).p wb ≠ 0 → (crdOn JT hJ).p ws ≠ 0 → F (wb, ws) = G (wb, ws)) :
    (smrd IT JT hI hJ).E F = (smrd IT JT hI hJ).E G := by
  simp only [FiniteDesign.E]
  refine sum_congr rfl fun w _ => ?_
  by_cases hp : (smrd IT JT hI hJ).p w = 0
  · rw [hp, zero_mul, zero_mul]
  · have hp' : (crdOn IT hI).p w.1 * (crdOn JT hJ).p w.2 ≠ 0 := hp
    rw [h w.1 w.2 (left_ne_zero_of_mul hp') (right_ne_zero_of_mul hp')]

/-- The [two-way statistic `∑ᵢ ∑ⱼ 1{w^B_i = sb} 1{w^S_j = ss} x_ij`](goal) of [sides `sb`, `ss`
and outcomes `x`](hyp:sb,ss,x). -/
def twoStat (sb ss : Bool) (x : B → S → ℝ) (w : (B → Bool) × (S → Bool)) : ℝ :=
  ∑ i, ∑ j, bsel sb (w.1 i) * bsel ss (w.2 j) * x i j

/-- [A two-way statistic is a seller-side linear statistic of buyer-side linear
statistics](goal), for [any sides, outcomes and selections](hyp:sb,ss,x). -/
lemma twoStat_eq_linStat (sb ss : Bool) (x : B → S → ℝ) (wb : B → Bool) (ws : S → Bool) :
    twoStat sb ss x (wb, ws) = linStat ss (fun j => linStat sb (fun i => x i j) wb) ws := by
  unfold twoStat linStat
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by ring

/-- [Summing buyer-side statistics over sellers gives the statistic of the row sums](goal), for
[any side, outcomes and selection](hyp:sb,x,wb). -/
lemma sum_linStat_cols (sb : Bool) (x : B → S → ℝ) (wb : B → Bool) :
    ∑ j, linStat sb (fun i => x i j) wb = linStat sb (fun i => ∑ j, x i j) wb := by
  unfold linStat
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by rw [mul_sum]

/-- The [sum `∑ᵢ∑ⱼ x_ij x'_ij`](goal) of [two outcome tables](hyp:x,x'). -/
def P0 (x x' : B → S → ℝ) : ℝ := ∑ i, ∑ j, x i j * x' i j
/-- The [sum of products of row sums `∑ᵢ rᵢ r'ᵢ`](goal) of [two outcome tables](hyp:x,x'). -/
def PB (x x' : B → S → ℝ) : ℝ := ∑ i, (∑ j, x i j) * (∑ j, x' i j)
/-- The [sum of products of column sums `∑ⱼ cⱼ c'ⱼ`](goal) of [two outcome tables](hyp:x,x'). -/
def PS (x x' : B → S → ℝ) : ℝ := ∑ j, (∑ i, x i j) * (∑ i, x' i j)
/-- The [product of totals `T T'`](goal) of [two outcome tables](hyp:x,x'). -/
def PT (x x' : B → S → ℝ) : ℝ := (∑ i, ∑ j, x i j) * (∑ i, ∑ j, x' i j)

variable (IT JT : ℕ) (hI : IT ≤ Fintype.card B) (hJ : JT ≤ Fintype.card S)

/-- **First moment of a two-way statistic.** [`E[∑∑ 1{sb}1{ss} x] = π_sb π_ss ∑∑ x`](goal) under
[the SMRD](hyp:hI,hJ). -/
theorem E_twoStat (sb ss : Bool) (x : B → S → ℝ) :
    (smrd IT JT hI hJ).E (twoStat sb ss x) =
      piSide (Fintype.card B) IT sb * piSide (Fintype.card S) JT ss * ∑ i, ∑ j, x i j := by
  rw [E_smrd]
  have hin : ∀ wb, (crdOn JT hJ).E (fun ws => twoStat sb ss x (wb, ws)) =
      piSide (Fintype.card S) JT ss * linStat sb (fun i => ∑ j, x i j) wb := by
    intro wb
    simp only [twoStat_eq_linStat]
    rw [E_linStat, sum_linStat_cols]
  rw [FiniteDesign.E_congr _ hin, FiniteDesign.E_const_mul, E_linStat]
  ring

/-- **Second moment of two-way statistics.** For [sides `(sb, ss)` and `(sb', ss')` and outcome
tables `x`, `x'`](hyp:sb,ss,sb',ss',x,x'), [`E[T T']` is the combination of `P0`, `PB`, `PS`,
`PT` below](goal), under [the SMRD with at least two buyers and two sellers](hyp:hI2,hJ2). -/
theorem E_twoStat_mul (hI2 : 2 ≤ Fintype.card B) (hJ2 : 2 ≤ Fintype.card S)
    (sb ss sb' ss' : Bool) (x x' : B → S → ℝ) :
    (smrd IT JT hI hJ).E (fun w => twoStat sb ss x w * twoStat sb' ss' x' w) =
      sgn ss ss' * kap (Fintype.card S) JT *
          (sgn sb sb' * kap (Fintype.card B) IT * (P0 x x' - PS x x' / Fintype.card B) +
              piSide (Fintype.card B) IT sb * piSide (Fintype.card B) IT sb' * PS x x' -
            (sgn sb sb' * kap (Fintype.card B) IT * (PB x x' - PT x x' / Fintype.card B) +
                piSide (Fintype.card B) IT sb * piSide (Fintype.card B) IT sb' * PT x x') /
              Fintype.card S) +
        piSide (Fintype.card S) JT ss * piSide (Fintype.card S) JT ss' *
          (sgn sb sb' * kap (Fintype.card B) IT * (PB x x' - PT x x' / Fintype.card B) +
            piSide (Fintype.card B) IT sb * piSide (Fintype.card B) IT sb' * PT x x') := by
  rw [E_smrd]
  set cB : ℝ := sgn sb sb' * kap (Fintype.card B) IT
  set pB : ℝ := piSide (Fintype.card B) IT sb * piSide (Fintype.card B) IT sb'
  -- column statistics as functions of the buyer draw
  let col : (B → Bool) → S → ℝ := fun wb j => linStat sb (fun i => x i j) wb
  let col' : (B → Bool) → S → ℝ := fun wb j => linStat sb' (fun i => x' i j) wb
  have hin : ∀ wb, (crdOn JT hJ).E (fun ws => twoStat sb ss x (wb, ws) *
      twoStat sb' ss' x' (wb, ws)) =
      sgn ss ss' * kap (Fintype.card S) JT *
          ((∑ j, col wb j * col' wb j) -
            linStat sb (fun i => ∑ j, x i j) wb * linStat sb' (fun i => ∑ j, x' i j) wb /
              Fintype.card S) +
        piSide (Fintype.card S) JT ss * piSide (Fintype.card S) JT ss' *
          (linStat sb (fun i => ∑ j, x i j) wb * linStat sb' (fun i => ∑ j, x' i j) wb) := by
    intro wb
    simp only [twoStat_eq_linStat]
    rw [E_linStat_mul JT hJ hJ2, sum_linStat_cols, sum_linStat_cols]
    ring
  rw [FiniteDesign.E_congr _ hin, FiniteDesign.E_add, FiniteDesign.E_const_mul,
    FiniteDesign.E_const_mul, FiniteDesign.E_sub, FiniteDesign.E_sum]
  simp only [div_eq_mul_inv]
  rw [FiniteDesign.E_mul_const]
  have hcol : ∀ j, (crdOn IT hI).E (fun wb => col wb j * col' wb j) =
      cB * (∑ i, x i j * x' i j - (∑ i, x i j) * (∑ i, x' i j) / Fintype.card B) +
        pB * ((∑ i, x i j) * (∑ i, x' i j)) := by
    intro j
    rw [E_linStat_mul IT hI hI2]
    ring
  have hrow : (crdOn IT hI).E (fun wb => linStat sb (fun i => ∑ j, x i j) wb *
      linStat sb' (fun i => ∑ j, x' i j) wb) =
      cB * (PB x x' - PT x x' / Fintype.card B) + pB * PT x x' := by
    rw [E_linStat_mul IT hI hI2]
    simp only [PB, PT]
    ring
  rw [sum_congr rfl fun j _ => hcol j, hrow]
  have hsum : ∑ j, (cB * (∑ i, x i j * x' i j - (∑ i, x i j) * (∑ i, x' i j) /
      Fintype.card B) + pB * ((∑ i, x i j) * (∑ i, x' i j))) =
      cB * (P0 x x' - PS x x' / Fintype.card B) + pB * PS x x' := by
    simp only [P0, PS]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib, ← sum_div]
    rw [sum_comm (f := fun j i => x i j * x' i j)]
  rw [hsum]
  simp only [div_eq_mul_inv]

end ExperimentLib.MasoeroEtAl
