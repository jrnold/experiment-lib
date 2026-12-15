/-
Outcomes on ordered pairs of units, each depending on the treatments of its two endpoints only
(paper-independent; used by M29, `docs/notes/dyadic-proof-check.md`).

**Setup.** `Y i j a b` is the interaction from `i` to `j` when `z_i = a` and `z_j = b` (`PairOut`).
Self-pairs are excluded: every sum runs over `i ≠ j`. `pairMean f = (1/n) ∑_{i ≠ j} f i j`.
* Effects of one pair: sender `sndEff` (`β`), receiver `rcvEff` (`γ`), interaction `inter` (`ζ`),
  total `pairTau` (`β + γ + ζ`).
* Estimands: `tauP` (`τ`, the GATE of what units receive, `tauP_eq_gate`, and of what they send,
  `tauP_eq_gate_sent`) and `interP` (`I`).
* Unit aggregates: `recv`, `sent`. Estimators: `recvHT`, `sentHT`, `sumHT`, contrasts of the
  aggregates with weights `1/a_i` on treated and `−1/b_i` on control units; the pair estimator
  `pairHT`; the interaction estimator `interHT`.

**Expectations.** For any design, `E_two` writes the expectation of a function of two units'
treatments through the four cell probabilities `cell`.
* Bernoulli(`p_i`): `E_recvHT` (`(1/n) ∑ (γ_ij + p_i ζ_ij)`), `E_sentHT`, `E_sumHT`
  (`τ + (1/n) ∑ (p_i + p_j − 1) ζ_ij`). At a common `p`: `E_recvHT_common`, `E_sentHT_common`,
  `E_sumHT_common` (`τ + (2p − 1) I`), `sumHT_unbiased_half`.
* Through M22 (Hu, Li & Wager): on the received metric the received contrast targets the ADE and
  the sent contrast the AIE (`E_recvHT_eq_ade`, `E_sentHT_eq_aie`), and `f(t) = E_t[mean received]`
  is quadratic in `t` (`bernPoly_mean_recv`), so the sum targets `f′(p) = τ + (2p − 1) I`
  (`deriv_bernPoly_mean_recv`, `E_sumHT_eq_deriv`).
* `E_pairHT`: the pair estimator is unbiased for `τ` in any design whose pairs have both endpoints
  treated, and both in control, with positive probability; `E_pairHT_bernoulli`; `E_interHT`;
  `E_contrast_own` for outcomes that depend on one unit's own treatment.

**Identity on every assignment.** `sumHT_sub_interHT_eq_pairHT` (any `p_i`, with the correction
`p_i + p_j − 1` pair by pair) and `sumHT_sub_interHT_common`: the received contrast plus the sent
contrast minus `(2p − 1) Î` is the pair estimator.

**Partial enrollment.** `enrollCoins V π`: units are enrolled by any design `V`, enrolled units are
treated by independent `π` coins, everyone else is control. `E_enrollRecv`, `E_enrollSent`: the
interaction of `(i, j)` gets the weight `π P(V_i = V_j = 1)/P(V_j = 1)` (or `/P(V_i = 1)`);
`E_enrollSum` at a common enrollment rate. `E_pairEnroll`: the pair estimator on enrolled pairs is
unbiased for the whole population's `τ` under any enrollment design.
-/
module

public import ExperimentLib.Core.Model.DirectIndirectBernoulli
public import Causalean.Experimentation.DesignBased.Designs.BernoulliMoments
public import Causalean.Experimentation.DesignBased.TwoStage
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib
namespace Dyadic

/-! ### Pair outcomes, estimands and estimators -/

/-- [Potential pair outcomes](goal): `Y i j a b` is the interaction from `i` to `j` when `z_i = a`
and `z_j = b`. The diagonal `i = j` is never used. -/
abbrev PairOut (U : Type*) := U → U → Bool → Bool → ℝ

section Defs

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The [sender effect of a pair](goal) `β_ij = Y_ij(1,0) − Y_ij(0,0)`. -/
def sndEff (Y : PairOut U) (i j : U) : ℝ := Y i j true false - Y i j false false

/-- The [receiver effect of a pair](goal) `γ_ij = Y_ij(0,1) − Y_ij(0,0)`. -/
def rcvEff (Y : PairOut U) (i j : U) : ℝ := Y i j false true - Y i j false false

/-- The [sender-by-receiver interaction of a pair](goal)
`ζ_ij = Y_ij(1,1) − Y_ij(1,0) − Y_ij(0,1) + Y_ij(0,0)`. -/
def inter (Y : PairOut U) (i j : U) : ℝ :=
  Y i j true true - Y i j true false - Y i j false true + Y i j false false

/-- The [total effect of a pair](goal) `τ_ij = Y_ij(1,1) − Y_ij(0,0)`. -/
def pairTau (Y : PairOut U) (i j : U) : ℝ := Y i j true true - Y i j false false

omit [Fintype U] [DecidableEq U] in
/-- `τ_ij = β_ij + γ_ij + ζ_ij`. -/
lemma pairTau_eq (Y : PairOut U) (i j : U) :
    pairTau Y i j = sndEff Y i j + rcvEff Y i j + inter Y i j := by
  unfold pairTau sndEff rcvEff inter; ring

/-- The [sum over ordered pairs of distinct units, per unit](goal): `(1/n) ∑_{i ≠ j} f i j`. -/
noncomputable def pairMean (f : U → U → ℝ) : ℝ :=
  (1 / (Fintype.card U : ℝ)) * ∑ i, ∑ j ∈ univ.erase i, f i j

/-- The [global average treatment effect](goal) `τ = (1/n) ∑_{i ≠ j} (Y_ij(1,1) − Y_ij(0,0))`. -/
noncomputable def tauP (Y : PairOut U) : ℝ := pairMean (pairTau Y)

/-- The [interaction per unit](goal) `I = (1/n) ∑_{i ≠ j} ζ_ij`. -/
noncomputable def interP (Y : PairOut U) : ℝ := pairMean (inter Y)

/-- What [unit `j`](hyp:j) [receives](goal) under [an assignment](hyp:z): `∑_{i ≠ j} Y_ij`. -/
def recv (Y : PairOut U) (j : U) (z : U → Bool) : ℝ := ∑ i ∈ univ.erase j, Y i j (z i) (z j)

/-- What [unit `i`](hyp:i) [sends](goal) under [an assignment](hyp:z): `∑_{j ≠ i} Y_ij`. -/
def sent (Y : PairOut U) (i : U) (z : U → Bool) : ℝ := ∑ j ∈ univ.erase i, Y i j (z i) (z j)

/-- The [weight of unit `i` at treatment `s`](goal): `1/a_i` if treated and `−1/b_i` in control. -/
noncomputable def wt (a b : U → ℝ) (i : U) (s : Bool) : ℝ := if s then 1 / a i else -(1 / b i)

/-- The [weighted contrast of a unit outcome](goal) `(1/n) ∑ᵢ (zᵢ/aᵢ − (1 − zᵢ)/bᵢ) vᵢ`, for
[treated and control weights](hyp:a,b). With `a = p` and `b = 1 − p` it is Horvitz–Thompson. -/
noncomputable def contrast (a b : U → ℝ) (v : U → (U → Bool) → ℝ) (z : U → Bool) : ℝ :=
  (1 / (Fintype.card U : ℝ)) * ∑ i, wt a b i (z i) * v i z

/-- The [received contrast](goal): the unit contrast on what units receive. -/
noncomputable def recvHT (a b : U → ℝ) (Y : PairOut U) : (U → Bool) → ℝ := contrast a b (recv Y)

/-- The [sent contrast](goal): the unit contrast on what units send. -/
noncomputable def sentHT (a b : U → ℝ) (Y : PairOut U) : (U → Bool) → ℝ := contrast a b (sent Y)

/-- The [sum estimator](goal): received contrast plus sent contrast. It is the unit contrast on
`received + sent` (`sumHT_eq_contrast`). -/
noncomputable def sumHT (a b : U → ℝ) (Y : PairOut U) (z : U → Bool) : ℝ :=
  recvHT a b Y z + sentHT a b Y z

/-- [Both endpoints treated](goal). -/
def bothT (i j : U) (z : U → Bool) : ℝ := treatInd i z * treatInd j z

/-- [Both endpoints in control](goal). -/
def bothC (i j : U) (z : U → Bool) : ℝ := (1 - treatInd i z) * (1 - treatInd j z)

/-- The [pair estimator](goal)
`(1/n) ∑_{i ≠ j} (z_i z_j/P₁₁(i,j) − (1 − z_i)(1 − z_j)/P₀₀(i,j)) Y_ij`, for [pair inclusion
probabilities](hyp:P11,P00) (eq. (4) of arXiv:2505.20780). -/
noncomputable def pairHT (P11 P00 : U → U → ℝ) (Y : PairOut U) (z : U → Bool) : ℝ :=
  pairMean fun i j => (bothT i j z / P11 i j - bothC i j z / P00 i j) * Y i j (z i) (z j)

/-- The [pair estimator under independent assignment](goal): `P₁₁ = p_i p_j`,
`P₀₀ = (1 − p_i)(1 − p_j)`. -/
noncomputable def pairHTb (p : U → ℝ) (Y : PairOut U) : (U → Bool) → ℝ :=
  pairHT (fun i j => p i * p j) (fun i j => (1 - p i) * (1 - p j)) Y

/-- The [signed inverse-probability weight of cell `(s, t)`](goal): `+1/P` on `(1,1)` and `(0,0)`,
`−1/P` on the mixed cells, with `P` the cell's probability under independent assignment. -/
noncomputable def cellWt (p : U → ℝ) (i j : U) (s t : Bool) : ℝ :=
  (if s = t then 1 else -1) / (coinW (p i) s * coinW (p j) t)

/-- The [Horvitz–Thompson estimator of the interaction](goal), with [pair coefficients](hyp:c):
`(1/n) ∑_{i ≠ j} c_ij (C₁₁/(p_i p_j) − C₁₀/(p_i q_j) − C₀₁/(q_i p_j) + C₀₀/(q_i q_j))` with `C_st`
the interaction of `(i, j)` if it is observed in cell `(s, t)`. `c = 1` estimates `I`. -/
noncomputable def interHT (p : U → ℝ) (c : U → U → ℝ) (Y : PairOut U) (z : U → Bool) : ℝ :=
  pairMean fun i j => c i j * (cellWt p i j (z i) (z j) * Y i j (z i) (z j))

end Defs

variable {U : Type*} [Fintype U] [DecidableEq U]

/-! ### Sums over pairs -/

lemma pairMean_congr {f g : U → U → ℝ} (h : ∀ i j, i ≠ j → f i j = g i j) :
    pairMean f = pairMean g := by
  unfold pairMean
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj =>
    h i j (Finset.ne_of_mem_erase hj).symm

lemma pairMean_add (f g : U → U → ℝ) :
    pairMean (fun i j => f i j + g i j) = pairMean f + pairMean g := by
  unfold pairMean; simp only [Finset.sum_add_distrib]; ring

lemma pairMean_sub (f g : U → U → ℝ) :
    pairMean (fun i j => f i j - g i j) = pairMean f - pairMean g := by
  unfold pairMean; simp only [Finset.sum_sub_distrib]; ring

lemma pairMean_const_mul (c : ℝ) (f : U → U → ℝ) :
    pairMean (fun i j => c * f i j) = c * pairMean f := by
  unfold pairMean; simp only [← Finset.mul_sum]; ring

/-- Swapping the two roles in a sum over ordered pairs. -/
lemma pairMean_swap (f : U → U → ℝ) : pairMean (fun i j => f j i) = pairMean f := by
  unfold pairMean
  rw [sum_sum_erase_swap f]

/-- A sum over the other units, as a sum over all units. -/
lemma sum_erase_ite {M : Type*} [AddCommMonoid M] (i : U) (f : U → M) :
    ∑ j ∈ univ.erase i, f j = ∑ j, if j = i then 0 else f j := by
  rw [← Finset.filter_ne' univ i, Finset.sum_filter]
  exact Finset.sum_congr rfl fun j _ => by by_cases h : j = i <;> simp [h]

/-- The same value on every ordered pair: `(1/n) ∑_{i ≠ j} c = (n − 1) c`. -/
lemma pairMean_const [Nonempty U] (c : ℝ) :
    pairMean (fun _ _ : U => c) = ((Fintype.card U : ℝ) - 1) * c := by
  have hn : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h1 : 1 ≤ Fintype.card U := Fintype.card_pos
  unfold pairMean
  simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    nsmul_eq_mul]
  push_cast [h1]
  field_simp

/-- The expectation goes through a sum over pairs. -/
lemma E_pairMean {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω) (F : Ω → U → U → ℝ) :
    D.E (fun ω => pairMean (F ω)) = pairMean fun i j => D.E fun ω => F ω i j := by
  unfold pairMean
  rw [FiniteDesign.E_const_mul, FiniteDesign.E_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => FiniteDesign.E_sum _ _ _

lemma recvHT_eq (a b : U → ℝ) (Y : PairOut U) (z : U → Bool) :
    recvHT a b Y z = pairMean fun i j => wt a b j (z j) * Y i j (z i) (z j) := by
  rw [← pairMean_swap]
  unfold recvHT contrast recv pairMean
  simp only [Finset.mul_sum]

lemma sentHT_eq (a b : U → ℝ) (Y : PairOut U) (z : U → Bool) :
    sentHT a b Y z = pairMean fun i j => wt a b i (z i) * Y i j (z i) (z j) := by
  unfold sentHT contrast sent pairMean
  simp only [Finset.mul_sum]

/-- Each pair enters the sum estimator with the sum of its endpoints' weights. -/
lemma sumHT_eq (a b : U → ℝ) (Y : PairOut U) (z : U → Bool) :
    sumHT a b Y z
      = pairMean fun i j => (wt a b i (z i) + wt a b j (z j)) * Y i j (z i) (z j) := by
  rw [sumHT, recvHT_eq, sentHT_eq, ← pairMean_add]
  exact pairMean_congr fun i j _ => by ring

omit [DecidableEq U] in
/-- The sum estimator is the unit contrast on `received + sent` (`τ̃(Y)` of arXiv:2505.20780). -/
lemma sumHT_eq_contrast [DecidableEq U] (a b : U → ℝ) (Y : PairOut U) (z : U → Bool) :
    sumHT a b Y z = contrast a b (fun i z => recv Y i z + sent Y i z) z := by
  unfold sumHT recvHT sentHT contrast
  simp only [mul_add, Finset.sum_add_distrib]

/-- `τ` is the library's GATE of the received metric. -/
theorem tauP_eq_gate (Y : PairOut U) : tauP Y = gate (recv Y) := by
  rw [tauP, ← pairMean_swap]
  unfold pairMean gate recv pairTau
  simp only [Finset.sum_sub_distrib]

/-- `τ` is the library's GATE of the sent metric: in a closed system the two totals agree. -/
theorem tauP_eq_gate_sent (Y : PairOut U) : tauP Y = gate (sent Y) := by
  unfold tauP pairMean gate sent pairTau
  simp only [Finset.sum_sub_distrib]

/-! ### Expectations of functions of two treatments -/

/-- The [probability that `z_i = s` and `z_j = t`](goal) under [a design](hyp:D). -/
noncomputable def cell (D : FiniteDesign (U → Bool)) (i j : U) (s t : Bool) : ℝ :=
  D.E fun z => if z i = s ∧ z j = t then 1 else 0

/-- For any design, the expectation of a function of two units' treatments is the sum over the four
cells. -/
theorem E_two (D : FiniteDesign (U → Bool)) (i j : U) (h : Bool → Bool → ℝ) :
    D.E (fun z => h (z i) (z j)) = ∑ s, ∑ t, cell D i j s t * h s t := by
  have hpt : ∀ z : U → Bool, h (z i) (z j)
      = ∑ s, ∑ t, (if z i = s ∧ z j = t then 1 else 0) * h s t := by
    intro z
    cases hi : z i <;> cases hj : z j <;> simp
  rw [FiniteDesign.E_congr _ hpt, FiniteDesign.E_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [FiniteDesign.E_sum]
  exact Finset.sum_congr rfl fun t _ => FiniteDesign.E_mul_const _ _ _

lemma cell_nonneg (D : FiniteDesign (U → Bool)) (i j : U) (s t : Bool) : 0 ≤ cell D i j s t :=
  FiniteDesign.E_nonneg _ fun z => by split_ifs <;> norm_num

lemma cell_symm (D : FiniteDesign (U → Bool)) (i j : U) (s t : Bool) :
    cell D i j s t = cell D j i t s :=
  FiniteDesign.E_congr _ fun z => by simp only [and_comm]

/-- The four cells sum to one. -/
lemma cell_sum (D : FiniteDesign (U → Bool)) (i j : U) :
    cell D i j true true + cell D i j true false + cell D i j false true
      + cell D i j false false = 1 := by
  have h := E_two D i j fun _ _ => 1
  rw [FiniteDesign.E_const] at h
  simp only [Fintype.sum_bool, mul_one] at h
  linarith

/-- The [treatment probability of unit `i`](goal) under [a design](hyp:D). -/
noncomputable def marg (D : FiniteDesign (U → Bool)) (i : U) : ℝ := D.E (treatInd i)

lemma marg_eq_cell (D : FiniteDesign (U → Bool)) (i j : U) :
    marg D i = cell D i j true true + cell D i j true false := by
  have h := E_two D i j fun s _ => if s then 1 else 0
  simp only [Fintype.sum_bool, if_true, mul_one, Bool.false_eq_true, if_false, mul_zero,
    add_zero] at h
  exact h

lemma marg_eq_cell' (D : FiniteDesign (U → Bool)) (i j : U) :
    marg D j = cell D i j true true + cell D i j false true := by
  rw [marg_eq_cell D j i, cell_symm D j i, cell_symm D j i]

/-- Under independent assignment the cells factor. -/
theorem cell_bernoulli (p : U → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) {i j : U}
    (hij : i ≠ j) (s t : Bool) :
    cell (bernoulliDesign p hp0 hp1) i j s t = coinW (p i) s * coinW (p j) t := by
  have h := FiniteDesign.E_prod_apply₂ (fun i => coinDesign (p i) (hp0 i) (hp1 i)) hij
    (fun x => if x = s then (1 : ℝ) else 0) (fun x => if x = t then (1 : ℝ) else 0)
  rw [coinDesign_E, coinDesign_E] at h
  have hc : cell (bernoulliDesign p hp0 hp1) i j s t
      = (bernoulliDesign p hp0 hp1).E
        (fun z => (if z i = s then (1 : ℝ) else 0) * (if z j = t then 1 else 0)) :=
    FiniteDesign.E_congr _ fun z => by
      by_cases h1 : z i = s <;> by_cases h2 : z j = t <;> simp [h1, h2]
  rw [hc]
  refine h.trans ?_
  cases s <;> cases t <;> simp [coinW]

lemma marg_bernoulli (p : U → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (i : U) :
    marg (bernoulliDesign p hp0 hp1) i = p i := bernoulliDesign_E_treat p hp0 hp1 i

/-- The two-unit expectation under independent assignment. -/
theorem E_two_bernoulli (p : U → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) {i j : U}
    (hij : i ≠ j) (h : Bool → Bool → ℝ) :
    (bernoulliDesign p hp0 hp1).E (fun z => h (z i) (z j))
      = p i * p j * h true true + p i * (1 - p j) * h true false
        + (1 - p i) * p j * h false true + (1 - p i) * (1 - p j) * h false false := by
  rw [E_two]
  simp only [cell_bernoulli p hp0 hp1 hij, Fintype.sum_bool, coinW, if_true, Bool.false_eq_true,
    if_false]
  ring

/-! ### The received, sent and summed contrasts -/

section Bernoulli

variable (p : U → ℝ) (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i < 1) (Y : PairOut U)

/-- The [design](goal) with independent treatments of [probabilities `p_i ∈ (0, 1)`](hyp:hp0,hp1).
-/
noncomputable abbrev bd (p : U → ℝ) (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i < 1) :
    FiniteDesign (U → Bool) := bernoulliDesign p (fun i => (hp0 i).le) (fun i => (hp1 i).le)

/-- **Received contrast, heterogeneous probabilities.**
[`E = (1/n) ∑_{i ≠ j} (γ_ij + p_i ζ_ij)`](goal): the receiver's direct effect, with the sender
treated with probability `p_i`. -/
theorem E_recvHT :
    (bd p hp0 hp1).E (recvHT p (fun i => 1 - p i) Y)
      = pairMean fun i j => rcvEff Y i j + p i * inter Y i j := by
  rw [FiniteDesign.E_congr _ (recvHT_eq _ _ Y), E_pairMean]
  refine pairMean_congr fun i j hij => ?_
  rw [E_two_bernoulli p _ _ hij fun s t => wt p (fun i => 1 - p i) j t * Y i j s t]
  have h1 := (hp0 j).ne'
  have h2 : 1 - p j ≠ 0 := by linarith [hp1 j]
  simp only [wt, if_true, Bool.false_eq_true, if_false, rcvEff, inter]
  field_simp
  ring

/-- **Sent contrast, heterogeneous probabilities.** [`E = (1/n) ∑_{i ≠ j} (β_ij + p_j ζ_ij)`](goal).
-/
theorem E_sentHT :
    (bd p hp0 hp1).E (sentHT p (fun i => 1 - p i) Y)
      = pairMean fun i j => sndEff Y i j + p j * inter Y i j := by
  rw [FiniteDesign.E_congr _ (sentHT_eq _ _ Y), E_pairMean]
  refine pairMean_congr fun i j hij => ?_
  rw [E_two_bernoulli p _ _ hij fun s t => wt p (fun i => 1 - p i) i s * Y i j s t]
  have h1 := (hp0 i).ne'
  have h2 : 1 - p i ≠ 0 := by linarith [hp1 i]
  simp only [wt, if_true, Bool.false_eq_true, if_false, sndEff, inter]
  field_simp
  ring

/-- **Sum estimator, heterogeneous probabilities.**
[`E = τ + (1/n) ∑_{i ≠ j} (p_i + p_j − 1) ζ_ij`](goal). -/
theorem E_sumHT :
    (bd p hp0 hp1).E (sumHT p (fun i => 1 - p i) Y)
      = tauP Y + pairMean fun i j => (p i + p j - 1) * inter Y i j := by
  have h : (bd p hp0 hp1).E (sumHT p (fun i => 1 - p i) Y)
      = (bd p hp0 hp1).E (recvHT p (fun i => 1 - p i) Y)
        + (bd p hp0 hp1).E (sentHT p (fun i => 1 - p i) Y) := FiniteDesign.E_add _ _ _
  rw [h, E_recvHT, E_sentHT, tauP, ← pairMean_add, ← pairMean_add]
  exact pairMean_congr fun i j _ => by rw [pairTau_eq]; ring

end Bernoulli

section Common

variable (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (Y : PairOut U)

/-- The [design](goal) that treats every unit independently with [probability
`p ∈ (0, 1)`](hyp:hp0,hp1). -/
noncomputable abbrev bdc (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) : FiniteDesign (U → Bool) :=
  bd (fun _ => p) (fun _ => hp0) (fun _ => hp1)

/-- **Received contrast at a common `p`**, in the four potential outcomes:
[`E = (1/n) ∑_{i ≠ j} [p (Y_ij(1,1) − Y_ij(1,0)) + (1 − p)(Y_ij(0,1) − Y_ij(0,0))]`](goal). -/
theorem E_recvHT_common :
    (bdc p hp0 hp1).E (recvHT (fun _ => p) (fun _ => 1 - p) Y)
      = pairMean fun i j => p * (Y i j true true - Y i j true false)
          + (1 - p) * (Y i j false true - Y i j false false) := by
  rw [E_recvHT (fun _ => p) (fun _ => hp0) (fun _ => hp1)]
  exact pairMean_congr fun i j _ => by unfold rcvEff inter; ring

/-- **Sent contrast at a common `p`**, in the four potential outcomes:
[`E = (1/n) ∑_{i ≠ j} [p (Y_ij(1,1) − Y_ij(0,1)) + (1 − p)(Y_ij(1,0) − Y_ij(0,0))]`](goal). -/
theorem E_sentHT_common :
    (bdc p hp0 hp1).E (sentHT (fun _ => p) (fun _ => 1 - p) Y)
      = pairMean fun i j => p * (Y i j true true - Y i j false true)
          + (1 - p) * (Y i j true false - Y i j false false) := by
  rw [E_sentHT (fun _ => p) (fun _ => hp0) (fun _ => hp1)]
  exact pairMean_congr fun i j _ => by unfold sndEff inter; ring

/-- **The sum estimator at a common `p`**: [`E = τ + (2p − 1) I`](goal). -/
theorem E_sumHT_common :
    (bdc p hp0 hp1).E (sumHT (fun _ => p) (fun _ => 1 - p) Y)
      = tauP Y + (2 * p - 1) * interP Y := by
  rw [E_sumHT (fun _ => p) (fun _ => hp0) (fun _ => hp1), interP, ← pairMean_const_mul]
  congr 1
  exact pairMean_congr fun i j _ => by ring

/-- **Unbiased at `p = 1/2`**, for every pair outcome. -/
theorem sumHT_unbiased_half :
    (bdc (1 / 2) (by norm_num) (by norm_num)).E (sumHT (fun _ => 1 / 2) (fun _ => 1 / 2) Y)
      = tauP Y := by
  have h := E_sumHT_common (1 / 2) (by norm_num) (by norm_num) Y
  have e : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  rw [e] at h
  rw [h]; norm_num

end Common

/-! ### The route through the average direct and indirect effects (M22) -/

section M22

variable (Y : PairOut U)

omit [Fintype U] in
/-- One pair's outcome, as the outcome of every unit. -/
def pairAsUnit (Y : PairOut U) (i j : U) : U → (U → Bool) → ℝ := fun _ z => Y i j (z i) (z j)

/-- Unit `i` moves what `j ≠ i` receives only through the pair `(i, j)`. -/
lemma pairEffect_recv {i j : U} (hij : i ≠ j) (z : U → Bool) :
    pairEffect (recv Y) i j z = pairEffect (pairAsUnit Y i j) i j z := by
  unfold pairEffect recv pairAsUnit
  rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)]
  intro k hk hki
  simp [Function.update_of_ne hki, Function.update_of_ne hij.symm]

variable (p : U → ℝ) (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i < 1)

/-- **The received contrast targets the ADE** of the received metric (Hu, Li & Wager's HT estimator
of the ADE, `hlw_ht_ade_unbiased`). -/
theorem E_recvHT_eq_ade :
    (bd p hp0 hp1).E (recvHT p (fun i => 1 - p i) Y) = ade (bd p hp0 hp1) (recv Y) := by
  rw [← hlw_ht_ade_unbiased (recv Y) p _ _ (fun i => (hp0 i).ne')
    (fun i => by linarith [hp1 i])]
  refine FiniteDesign.E_congr _ fun z => ?_
  unfold recvHT contrast Causalean.Experimentation.UnknownInterference.htEst
    Causalean.Experimentation.UnknownInterference.htSummand
  rw [one_div, div_eq_inv_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  cases z i <;> simp [wt] <;> ring

/-- **The sent contrast targets the AIE** of the received metric. Unit `i`'s term of the sent
contrast is the HT term (`htPair`) for `i`'s effect on the part of `j`'s receipts that comes from
`i`; the rest of `j`'s receipts does not depend on `z_i`. -/
theorem E_sentHT_eq_aie :
    (bd p hp0 hp1).E (sentHT p (fun i => 1 - p i) Y) = aie (bd p hp0 hp1) (recv Y) := by
  have hpt : ∀ z, sentHT p (fun i => 1 - p i) Y z
      = pairMean fun i j => htPair p (pairAsUnit Y i j) i j z := by
    intro z
    rw [sentHT_eq]
    refine pairMean_congr fun i j _ => ?_
    unfold wt htPair pairAsUnit
    cases z i <;> simp <;> ring
  rw [FiniteDesign.E_congr _ hpt, E_pairMean]
  unfold aie
  refine (pairMean_congr fun i j hij => ?_).trans rfl
  rw [E_htPair (pairAsUnit Y i j) p _ _ (fun i => (hp0 i).ne') (fun i => by linarith [hp1 i]) i j]
  exact FiniteDesign.E_congr _ fun z => (pairEffect_recv Y hij z).symm

/-- The **average overall effect of the received metric** is what the sum estimator targets:
[`ADE + AIE = τ + (1/n) ∑ (p_i + p_j − 1) ζ_ij`](goal). -/
theorem aoe_recv :
    aoe (bd p hp0 hp1) (recv Y)
      = tauP Y + pairMean fun i j => (p i + p j - 1) * inter Y i j := by
  rw [aoe_eq_ade_add_aie, ← E_recvHT_eq_ade Y p hp0 hp1, ← E_sentHT_eq_aie Y p hp0 hp1,
    ← E_sumHT p hp0 hp1 Y]
  exact (FiniteDesign.E_add _ _ _).symm

omit [DecidableEq U] in
/-- The coin weights sum to one, for every real probability vector. -/
lemma bernPoly_one [DecidableEq U] (π : U → ℝ) (c : ℝ) : bernPoly π (fun _ => c) = c := by
  unfold bernPoly
  rw [← Finset.sum_mul]
  have h : ∑ z : U → Bool, ∏ i, coinW (π i) (z i) = ∏ i, ∑ b, coinW (π i) b :=
    (Fintype.prod_sum fun i b => coinW (π i) b).symm
  rw [h]
  simp [coinW]

/-- `bernPoly` of a function of two units' treatments, at every real `π`. -/
lemma bernPoly_two (π : U → ℝ) {i j : U} (hij : i ≠ j) (h : Bool → Bool → ℝ) :
    bernPoly π (fun z => h (z i) (z j))
      = π i * (π j * h true true + (1 - π j) * h true false)
        + (1 - π i) * (π j * h false true + (1 - π j) * h false false) := by
  have key : ∀ g : Bool → ℝ,
      bernPoly π (fun z => g (z j)) = π j * g true + (1 - π j) * g false := by
    intro g
    have h1 := bernPoly_update π j (π j) fun z => g (z j)
    rw [Function.update_eq_self] at h1
    rw [h1]
    simp only [Function.update_self, bernPoly_one]
  have h2 := bernPoly_update π i (π i) fun z => h (z i) (z j)
  rw [Function.update_eq_self] at h2
  rw [h2]
  simp only [Function.update_self, Function.update_of_ne hij.symm]
  rw [key (h true), key (h false)]

/-- **The mean received metric is quadratic in `p`**: at every real `t`,
[`f(t) = f(0) + t (B + G) + t² I`](goal), with `B` and `G` the sender and receiver effects per unit.
-/
theorem bernPoly_mean_recv (t : ℝ) :
    bernPoly (fun _ : U => t) (meanOutcome (recv Y))
      = pairMean (fun i j => Y i j false false)
        + t * (pairMean (sndEff Y) + pairMean (rcvEff Y)) + t ^ 2 * interP Y := by
  have hpt : meanOutcome (recv Y) = fun z => pairMean fun i j => Y i j (z i) (z j) := by
    funext z
    rw [← pairMean_swap]
    rfl
  have hlin : bernPoly (fun _ : U => t) (fun z => pairMean fun i j => Y i j (z i) (z j))
      = pairMean fun i j => bernPoly (fun _ : U => t) fun z => Y i j (z i) (z j) := by
    unfold bernPoly pairMean
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun z _ => by ring
  rw [hpt, hlin, interP, ← pairMean_add, ← pairMean_const_mul, ← pairMean_const_mul, ← pairMean_add,
    ← pairMean_add]
  refine pairMean_congr fun i j hij => ?_
  rw [bernPoly_two _ hij]
  unfold sndEff rcvEff inter
  ring

/-- [`f′(p) = τ + (2p − 1) I`](goal) at every real `p`: the slope of a quadratic. At `p = 1/2` it is
the slope of the secant over `[0, 1]`, `f(1) − f(0) = τ`. -/
theorem deriv_bernPoly_mean_recv (t : ℝ) :
    deriv (fun s => bernPoly (fun _ : U => s) (meanOutcome (recv Y))) t
      = tauP Y + (2 * t - 1) * interP Y := by
  set c := pairMean (fun i j => Y i j false false)
  set b := pairMean (sndEff Y) + pairMean (rcvEff Y) with hb
  have hf : (fun s => bernPoly (fun _ : U => s) (meanOutcome (recv Y)))
      = fun s => c + s * b + s ^ 2 * interP Y := funext fun s => bernPoly_mean_recv Y s
  have hd : HasDerivAt (fun s : ℝ => c + s * b + s ^ 2 * interP Y)
      (1 * b + (2 * t) * interP Y) t := by
    have h1 := ((hasDerivAt_id' t).mul_const b).const_add c
    have h2 := ((hasDerivAt_pow 2 t).mul_const (interP Y))
    have h3 : HasDerivAt (fun s : ℝ => c + s * b + s ^ 2 * interP Y) _ t := h1.add h2
    exact h3.congr_deriv (by norm_num)
  rw [hf, hd.deriv]
  have hτ : tauP Y = b + interP Y := by
    rw [hb, tauP, interP, ← pairMean_add, ← pairMean_add]
    exact pairMean_congr fun i j _ => pairTau_eq Y i j
  rw [hτ]; ring

/-- **The sum estimator targets `f′(p)`** (from M22's Theorem 1, `deriv_bernPoly_const_eq_aoe`). -/
theorem E_sumHT_eq_deriv (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    (bdc q hq0 hq1).E (sumHT (fun _ => q) (fun _ => 1 - q) Y)
      = deriv (fun s => bernPoly (fun _ : U => s) (meanOutcome (recv Y))) q := by
  rw [deriv_bernPoly_const_eq_aoe (recv Y) q hq0.le hq1.le, aoe_eq_ade_add_aie]
  have h1 := E_recvHT_eq_ade Y (fun _ => q) (fun _ => hq0) (fun _ => hq1)
  have h2 := E_sentHT_eq_aie Y (fun _ => q) (fun _ => hq0) (fun _ => hq1)
  rw [← h1, ← h2]
  exact FiniteDesign.E_add _ _ _

end M22

/-! ### The pair estimator -/

omit [Fintype U] [DecidableEq U] in
lemma bothT_eq (i j : U) (z : U → Bool) :
    bothT i j z = if z i = true ∧ z j = true then 1 else 0 := by
  unfold bothT treatInd; cases z i <;> cases z j <;> simp

omit [Fintype U] [DecidableEq U] in
lemma bothC_eq (i j : U) (z : U → Bool) :
    bothC i j z = if z i = false ∧ z j = false then 1 else 0 := by
  unfold bothC treatInd; cases z i <;> cases z j <;> simp

/-- **The pair estimator is unbiased in any design** in which every pair has [both endpoints treated
with probability `P₁₁ ≠ 0`](hyp:h11,hn1) and [both in control with probability
`P₀₀ ≠ 0`](hyp:h00,hn0). -/
theorem E_pairHT (D : FiniteDesign (U → Bool)) (P11 P00 : U → U → ℝ)
    (h11 : ∀ i j, i ≠ j → cell D i j true true = P11 i j)
    (h00 : ∀ i j, i ≠ j → cell D i j false false = P00 i j)
    (hn1 : ∀ i j, i ≠ j → P11 i j ≠ 0) (hn0 : ∀ i j, i ≠ j → P00 i j ≠ 0) (Y : PairOut U) :
    D.E (pairHT P11 P00 Y) = tauP Y := by
  have h : D.E (pairHT P11 P00 Y) = _ := E_pairMean D fun z i j =>
    (bothT i j z / P11 i j - bothC i j z / P00 i j) * Y i j (z i) (z j)
  rw [h, tauP]
  refine pairMean_congr fun i j hij => ?_
  simp only [bothT_eq, bothC_eq]
  rw [E_two D i j fun s t => ((if s = true ∧ t = true then (1 : ℝ) else 0) / P11 i j
    - (if s = false ∧ t = false then 1 else 0) / P00 i j) * Y i j s t]
  simp only [Fintype.sum_bool, h11 i j hij, h00 i j hij, pairTau]
  have e1 := hn1 i j hij
  have e0 := hn0 i j hij
  simp
  field_simp
  ring

section PairBernoulli

variable (p : U → ℝ) (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i < 1) (Y : PairOut U)

/-- **The pair estimator is unbiased under independent assignment** with [any probabilities in
`(0, 1)`](hyp:hp0,hp1). -/
theorem E_pairHT_bernoulli : (bd p hp0 hp1).E (pairHTb p Y) = tauP Y := by
  have hq : ∀ i, (1 : ℝ) - p i ≠ 0 := fun i => by linarith [hp1 i]
  refine E_pairHT _ _ _ ?_ ?_ (fun i j _ => mul_ne_zero (hp0 i).ne' (hp0 j).ne')
    (fun i j _ => mul_ne_zero (hq i) (hq j)) Y
  · intro i j hij; rw [cell_bernoulli p _ _ hij]; simp [coinW]
  · intro i j hij; rw [cell_bernoulli p _ _ hij]; simp [coinW]

/-- **The interaction estimator is unbiased**: [`E = (1/n) ∑_{i ≠ j} c_ij ζ_ij`](goal). -/
theorem E_interHT (c : U → U → ℝ) :
    (bd p hp0 hp1).E (interHT p c Y) = pairMean fun i j => c i j * inter Y i j := by
  have h : (bd p hp0 hp1).E (interHT p c Y) = _ := E_pairMean (bd p hp0 hp1) fun z i j =>
    c i j * (cellWt p i j (z i) (z j) * Y i j (z i) (z j))
  rw [h]
  refine pairMean_congr fun i j hij => ?_
  rw [E_two_bernoulli p _ _ hij fun s t => c i j * (cellWt p i j s t * Y i j s t)]
  have h1 := (hp0 i).ne'
  have h2 := (hp0 j).ne'
  have h3 : 1 - p i ≠ 0 := by linarith [hp1 i]
  have h4 : 1 - p j ≠ 0 := by linarith [hp1 j]
  simp only [cellWt, coinW, if_true, Bool.false_eq_true, if_false, inter, reduceCtorEq]
  field_simp
  ring

/-- [`E[Î] = I`](goal). -/
theorem E_interHT_one : (bd p hp0 hp1).E (interHT p (fun _ _ => 1) Y) = interP Y := by
  rw [E_interHT, interP]
  exact pairMean_congr fun i j _ => one_mul _

/-- The Horvitz–Thompson contrast of [outcomes that depend on the unit's own treatment only](hyp:s)
is unbiased for [their average effect](goal). -/
theorem E_contrast_own (s : U → Bool → ℝ) :
    (bd p hp0 hp1).E (contrast p (fun i => 1 - p i) fun i z => s i (z i))
      = (1 / (Fintype.card U : ℝ)) * ∑ i, (s i true - s i false) := by
  unfold contrast
  rw [FiniteDesign.E_const_mul, FiniteDesign.E_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [bernoulliDesign_E_treatInd p _ _ i fun b => wt p (fun i => 1 - p i) i b * s i b]
  have h1 := (hp0 i).ne'
  have h2 : 1 - p i ≠ 0 := by linarith [hp1 i]
  simp only [wt, if_true, Bool.false_eq_true, if_false]
  field_simp
  ring

/-! ### The identity on every assignment -/

include hp0 hp1 in
/-- **The corrected sum is the pair estimator, on every assignment.** With [probabilities in
`(0, 1)`](hyp:hp0,hp1), subtracting the interaction estimator with coefficients `p_i + p_j − 1` from
the sum estimator [leaves the pair estimator](goal): treated–treated and control–control pairs only.
-/
theorem sumHT_sub_interHT_eq_pairHT (z : U → Bool) :
    sumHT p (fun i => 1 - p i) Y z - interHT p (fun i j => p i + p j - 1) Y z = pairHTb p Y z := by
  rw [sumHT_eq, interHT, ← pairMean_sub]
  unfold pairHTb pairHT
  refine pairMean_congr fun i j _ => ?_
  have h1 := (hp0 i).ne'
  have h2 := (hp0 j).ne'
  have h3 : 1 - p i ≠ 0 := by linarith [hp1 i]
  have h4 : 1 - p j ≠ 0 := by linarith [hp1 j]
  unfold bothT bothC treatInd wt cellWt coinW
  cases z i <;> cases z j <;> simp <;> field_simp <;> ring

end PairBernoulli

/-- **The identity at a common `p`**: on every assignment,
[`received + sent − (2p − 1) Î = (T→T/p² − C→C/(1 − p)²)/n`](goal), with `T→T` the total interaction
between treated units and `C→C` the total between control units. -/
theorem sumHT_sub_interHT_common (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (Y : PairOut U)
    (z : U → Bool) :
    recvHT (fun _ => p) (fun _ => 1 - p) Y z + sentHT (fun _ => p) (fun _ => 1 - p) Y z
        - (2 * p - 1) * interHT (fun _ => p) (fun _ _ => 1) Y z
      = (1 / (Fintype.card U : ℝ))
        * ((∑ i, ∑ j ∈ univ.erase i, bothT i j z * Y i j true true) / p ^ 2
          - (∑ i, ∑ j ∈ univ.erase i, bothC i j z * Y i j false false) / (1 - p) ^ 2) := by
  have h := sumHT_sub_interHT_eq_pairHT (fun _ => p) (fun _ => hp0) (fun _ => hp1) Y z
  have hc : interHT (fun _ => p) (fun _ _ => p + p - 1) Y z
      = (2 * p - 1) * interHT (fun _ => p) (fun _ _ => 1) Y z := by
    unfold interHT
    rw [← pairMean_const_mul]
    exact pairMean_congr fun i j _ => by ring
  rw [hc] at h
  refine h.trans ?_
  unfold pairHTb pairHT pairMean
  congr 1
  simp only [Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have e1 := hp0.ne'
  have e2 : 1 - p ≠ 0 := by linarith
  unfold bothT bothC treatInd
  cases z i <;> cases z j <;> simp <;> field_simp

/-! ### Partial enrollment -/

/-- The [enrollment design](goal): [units are enrolled by any design `V`](hyp:V), and independently
every unit has a treatment coin of [probability `π`](hyp:π,h0,h1). An outcome is the pair (who is
enrolled, the coins). -/
noncomputable def enrollCoins (V : FiniteDesign (U → Bool)) (π : ℝ) (h0 : 0 < π) (h1 : π < 1) :
    FiniteDesign ((U → Bool) × (U → Bool)) := compoundCore V fun _ => bdc π h0 h1

/-- The [treatments](goal): an enrolled unit follows its coin, everyone else is control. -/
def treatedE (ω : (U → Bool) × (U → Bool)) : U → Bool := fun i => ω.1 i && ω.2 i

/-- The [enrollment weight of unit `i`](goal), `V_i W_i/(e_i π) − V_i (1 − W_i)/(e_i (1 − π))`, with
`V_i` enrollment and `W_i` treatment, for [enrollment rates](hyp:e) and [the treated share of
enrolled units](hyp:π). -/
noncomputable def wtE (e : U → ℝ) (π : ℝ) (i : U) (ω : (U → Bool) × (U → Bool)) : ℝ :=
  treatInd i ω.1 * treatInd i (treatedE ω) / (e i * π)
    - treatInd i ω.1 * (1 - treatInd i (treatedE ω)) / (e i * (1 - π))

/-- The [received contrast among enrolled units](goal) (eq. (14) of arXiv:2402.12653). -/
noncomputable def enrollRecv (e : U → ℝ) (π : ℝ) (Y : PairOut U)
    (ω : (U → Bool) × (U → Bool)) : ℝ :=
  (1 / (Fintype.card U : ℝ)) * ∑ i, wtE e π i ω * recv Y i (treatedE ω)

/-- The [sent contrast among enrolled units](goal) (eq. (15) of arXiv:2402.12653). -/
noncomputable def enrollSent (e : U → ℝ) (π : ℝ) (Y : PairOut U)
    (ω : (U → Bool) × (U → Bool)) : ℝ :=
  (1 / (Fintype.card U : ℝ)) * ∑ i, wtE e π i ω * sent Y i (treatedE ω)

/-- The [sum estimator among enrolled units](goal). -/
noncomputable def enrollSum (e : U → ℝ) (π : ℝ) (Y : PairOut U)
    (ω : (U → Bool) × (U → Bool)) : ℝ := enrollRecv e π Y ω + enrollSent e π Y ω

section Enroll

variable (V : FiniteDesign (U → Bool)) (π : ℝ) (h0 : 0 < π) (h1 : π < 1) (e : U → ℝ)
  (he : ∀ i, marg V i = e i) (hne : ∀ i, e i ≠ 0) (Y : PairOut U)

/-- Expectation over enrollment and coins of a function of two units. -/
lemma E_enroll_two {i j : U} (hij : i ≠ j) (h : Bool → Bool → Bool → Bool → ℝ) :
    (enrollCoins V π h0 h1).E (fun ω => h (ω.1 i) (ω.1 j) (ω.2 i) (ω.2 j))
      = ∑ s, ∑ t, cell V i j s t * (π * π * h s t true true + π * (1 - π) * h s t true false
          + (1 - π) * π * h s t false true + (1 - π) * (1 - π) * h s t false false) := by
  have hc : (enrollCoins V π h0 h1).E (fun ω => h (ω.1 i) (ω.1 j) (ω.2 i) (ω.2 j))
      = V.E fun v => (bdc π h0 h1).E fun c => h (v i) (v j) (c i) (c j) := by
    simp only [FiniteDesign.E, enrollCoins, compoundCore, Fintype.sum_prod_type, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun w _ => by ring
  rw [hc]
  have hb : ∀ v : U → Bool, (bdc π h0 h1).E (fun c => h (v i) (v j) (c i) (c j)) = _ := fun v =>
    E_two_bernoulli (fun _ => π) (fun _ => h0.le) (fun _ => h1.le) hij (h (v i) (v j))
  rw [FiniteDesign.E_congr _ hb, E_two V i j fun s t => π * π * h s t true true
    + π * (1 - π) * h s t true false + (1 - π) * π * h s t false true
    + (1 - π) * (1 - π) * h s t false false]

include he hne in
/-- **Received contrast under any enrollment design.** With [enrollment rates `e_i ≠ 0`](hyp:he,hne)
and treated share `π ∈ (0, 1)` of enrolled units, [the interaction of the pair `(i, j)` enters with
weight `π P(V_i = V_j = 1)/e_j`, the probability that the sender is treated given that the receiver
is enrolled](goal). -/
theorem E_enrollRecv :
    (enrollCoins V π h0 h1).E (enrollRecv e π Y)
      = pairMean fun i j => rcvEff Y i j + π * cell V i j true true / e j * inter Y i j := by
  have hpt : ∀ ω, enrollRecv e π Y ω
      = pairMean fun i j => wtE e π j ω * Y i j (treatedE ω i) (treatedE ω j) := by
    intro ω
    rw [← pairMean_swap]
    unfold enrollRecv recv pairMean
    simp only [Finset.mul_sum]
  rw [FiniteDesign.E_congr _ hpt, E_pairMean]
  refine pairMean_congr fun i j hij => ?_
  have hE := E_enroll_two V π h0 h1 hij fun vi vj ci cj =>
    ((if vj then 1 else 0) * (if vj && cj then 1 else 0) / (e j * π)
      - (if vj then 1 else 0) * (1 - (if vj && cj then 1 else 0)) / (e j * (1 - π)))
      * Y i j (vi && ci) (vj && cj)
  refine Eq.trans (FiniteDesign.E_congr _ fun ω => rfl) (hE.trans ?_)
  have hm : cell V i j false true = e j - cell V i j true true := by
    have := marg_eq_cell' V i j
    rw [he j] at this
    linarith
  have e1 := h0.ne'
  have e2 : 1 - π ≠ 0 := by linarith
  have e3 := hne j
  simp only [Fintype.sum_bool, hm, rcvEff, inter]
  simp
  field_simp
  ring

include he hne in
/-- **Sent contrast under any enrollment design**: [the interaction of `(i, j)` enters with weight
`π P(V_i = V_j = 1)/e_i`](goal). -/
theorem E_enrollSent :
    (enrollCoins V π h0 h1).E (enrollSent e π Y)
      = pairMean fun i j => sndEff Y i j + π * cell V i j true true / e i * inter Y i j := by
  have hpt : ∀ ω, enrollSent e π Y ω
      = pairMean fun i j => wtE e π i ω * Y i j (treatedE ω i) (treatedE ω j) := by
    intro ω
    unfold enrollSent sent pairMean
    simp only [Finset.mul_sum]
  rw [FiniteDesign.E_congr _ hpt, E_pairMean]
  refine pairMean_congr fun i j hij => ?_
  have hE := E_enroll_two V π h0 h1 hij fun vi vj ci cj =>
    ((if vi then 1 else 0) * (if vi && ci then 1 else 0) / (e i * π)
      - (if vi then 1 else 0) * (1 - (if vi && ci then 1 else 0)) / (e i * (1 - π)))
      * Y i j (vi && ci) (vj && cj)
  refine Eq.trans (FiniteDesign.E_congr _ fun ω => rfl) (hE.trans ?_)
  have hm : cell V i j true false = e i - cell V i j true true := by
    have := marg_eq_cell V i j
    rw [he i] at this
    linarith
  have e1 := h0.ne'
  have e2 : 1 - π ≠ 0 := by linarith
  have e3 := hne i
  simp only [Fintype.sum_bool, hm, sndEff, inter]
  simp
  field_simp
  ring

end Enroll

/-- **The sum estimator under any enrollment design with a common enrollment rate `e`**: [the bias
is `−(1/n) ∑_{i ≠ j} (1 − 2π P(V_i = V_j = 1)/e) ζ_ij`](goal). The design enters only through the
pair enrollment probabilities. -/
theorem E_enrollSum (V : FiniteDesign (U → Bool)) (π : ℝ) (h0 : 0 < π) (h1 : π < 1) (e : ℝ)
    (he : ∀ i, marg V i = e) (hne : e ≠ 0) (Y : PairOut U) :
    (enrollCoins V π h0 h1).E (enrollSum (fun _ => e) π Y)
      = tauP Y - pairMean fun i j => (1 - 2 * π * (cell V i j true true / e)) * inter Y i j := by
  have h : (enrollCoins V π h0 h1).E (enrollSum (fun _ => e) π Y)
      = (enrollCoins V π h0 h1).E (enrollRecv (fun _ => e) π Y)
        + (enrollCoins V π h0 h1).E (enrollSent (fun _ => e) π Y) := FiniteDesign.E_add _ _ _
  rw [h, E_enrollRecv V π h0 h1 (fun _ => e) he (fun _ => hne),
    E_enrollSent V π h0 h1 (fun _ => e) he (fun _ => hne), tauP, ← pairMean_add, ← pairMean_sub]
  exact pairMean_congr fun i j _ => by rw [pairTau_eq]; ring

/-- The [pair estimator among enrolled units](goal): pairs with both endpoints enrolled and treated
are weighted by `1/(P_ij π²)`, pairs with both endpoints enrolled and in control by
`−1/(P_ij (1 − π)²)`, for [pair enrollment probabilities `P_ij`](hyp:P). -/
noncomputable def pairEnroll (P : U → U → ℝ) (π : ℝ) (Y : PairOut U)
    (ω : (U → Bool) × (U → Bool)) : ℝ :=
  pairMean fun i j => bothT i j ω.1
    * (bothT i j (treatedE ω) / (P i j * π ^ 2) - bothC i j (treatedE ω) / (P i j * (1 - π) ^ 2))
    * Y i j (treatedE ω i) (treatedE ω j)

/-- **The pair estimator has no enrollment bias.** Under any enrollment design in which [every pair
is enrolled together with probability `P_ij ≠ 0`](hyp:hP,hP0), the enrolled pairs alone [give an
unbiased estimate of the whole population's `τ`](goal), for every treated share `π ∈ (0, 1)`. -/
theorem E_pairEnroll (V : FiniteDesign (U → Bool)) (π : ℝ) (h0 : 0 < π) (h1 : π < 1)
    (P : U → U → ℝ) (hP : ∀ i j, i ≠ j → cell V i j true true = P i j)
    (hP0 : ∀ i j, i ≠ j → P i j ≠ 0) (Y : PairOut U) :
    (enrollCoins V π h0 h1).E (pairEnroll P π Y) = tauP Y := by
  have h : (enrollCoins V π h0 h1).E (pairEnroll P π Y) = _ :=
    E_pairMean (enrollCoins V π h0 h1) fun ω i j => bothT i j ω.1
      * (bothT i j (treatedE ω) / (P i j * π ^ 2)
        - bothC i j (treatedE ω) / (P i j * (1 - π) ^ 2))
      * Y i j (treatedE ω i) (treatedE ω j)
  rw [h, tauP]
  refine pairMean_congr fun i j hij => ?_
  have hE := E_enroll_two V π h0 h1 hij fun vi vj ci cj =>
    ((if vi then 1 else 0) * (if vj then 1 else 0))
      * ((if vi && ci then 1 else 0) * (if vj && cj then 1 else 0) / (P i j * π ^ 2)
        - (1 - (if vi && ci then 1 else 0)) * (1 - (if vj && cj then 1 else 0))
          / (P i j * (1 - π) ^ 2))
      * Y i j (vi && ci) (vj && cj)
  refine Eq.trans (FiniteDesign.E_congr _ fun ω => rfl) (hE.trans ?_)
  have e1 := h0.ne'
  have e2 : 1 - π ≠ 0 := by linarith
  have e3 := hP0 i j hij
  simp only [Fintype.sum_bool, hP i j hij, pairTau]
  simp
  field_simp
  ring

end Dyadic
end ExperimentLib
