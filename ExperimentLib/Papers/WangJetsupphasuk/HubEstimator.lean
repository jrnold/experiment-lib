/-
Wang & Jetsupphasuk (arXiv:2106.15074v5): the WLS and HAC estimators under the hub design of
`HubExample.lean`, for a fixed number of pairs. See `docs/notes/wang-jetsupphasuk-proof-check.md`.

The saturated regressors are `m(a) = (1, a₁, a₂, a₁a₂)` and `Ω_j(0) = {j}`. Write `R` for the fitted
AMR of `(1, 1)`, `m(1, 1)'β̂`; the target is `1/2`.

* `hub_good_prob`: outside an event of probability `10000/n`, the Gram matrix is invertible, and
  `R ≤ 3/8` when the hub's first treatment is 1 and `R ≥ 5/8` when it is 0.
* `hub_var_ge`: so `Var R ≥ 1/256` once `n ≥ 20000`.
* `hub_quad_hac_le`: with `K = K⁺` the uniform kernel, the HAC estimate for `R` is at most `10368`
  on the same event, for every bandwidth below `N`.
-/
module

public import ExperimentLib.Papers.WangJetsupphasuk.HubExample
public import ExperimentLib.Statistics.DesignBased.DependencyVariance
public import Causalean.Stat.FiniteDesign.Chebyshev
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

@[expose] public section

open scoped BigOperators Classical Matrix
open Finset
open Causalean.Experimentation.DesignBased
open ExperimentLib.Statistics.DesignBased

namespace ExperimentLib
namespace WangJetsupphasuk

variable {n : ℕ}

/-- The union bound for two events. -/
lemma Pr_or_le {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω) (A B : Ω → Prop) [DecidablePred A]
    [DecidablePred B] [DecidablePred fun ω => A ω ∨ B ω] :
    D.Pr (fun ω => A ω ∨ B ω) ≤ D.Pr A + D.Pr B := by
  unfold FiniteDesign.Pr
  rw [← FiniteDesign.E_add]
  refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (D.p_nonneg ω)
  by_cases hA : A ω <;> by_cases hB : B ω <;> simp [FiniteDesign.ind, hA, hB]

/-- The complement rule. -/
lemma Pr_not {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω) (A : Ω → Prop) [DecidablePred A]
    [DecidablePred fun ω => ¬ A ω] : D.Pr A = 1 - D.Pr (fun ω => ¬ A ω) := by
  have : D.E (fun ω => FiniteDesign.ind A ω + FiniteDesign.ind (fun ω => ¬ A ω) ω) = 1 := by
    rw [← FiniteDesign.E_const D 1]
    exact FiniteDesign.E_congr _ fun ω => by by_cases h : A ω <;> simp [FiniteDesign.ind, h]
  rw [FiniteDesign.E_add] at this
  unfold FiniteDesign.Pr
  linarith

/-! ### Concentration of pair averages given the hub's first treatment -/

/-- A Boolean as a real number. -/
def bv (x : Bool) : ℝ := if x then 1 else 0

/-- Conditioning on one coin. -/
lemma condHub_E_split (b : Bool) (j : HubUnit n) (t : Fin 2) (g : Bool → HubHist n → ℝ)
    (hg : ∀ u, ∀ ω ω' : HubHist n, (∀ k s, (k, s) ≠ (j, t) → ω k s = ω' k s) → g u ω = g u ω') :
    (condHub n b).E (fun ω => g (ω j t) ω)
      = hubProb b (j, t) * (condHub n b).E (g true)
        + (1 - hubProb b (j, t)) * (condHub n b).E (g false) := by
  have hsplit : ∀ ω : HubHist n, g (ω j t) ω
      = g true ω * pInd (ω j t = true) + g false ω * pInd (ω j t = false) := by
    intro ω; cases ω j t <;> simp [pInd]
  rw [FiniteDesign.E_congr _ hsplit, FiniteDesign.E_add,
    condHub_E_mul b j t (g true) (fun c => pInd (c = true)) (hg true),
    condHub_E_mul b j t (g false) (fun c => pInd (c = false)) (hg false), hubCoin_ind, hubCoin_ind]
  simp; ring

/-- The expectation of a function of a pair's four treatments. -/
lemma condHub_E_quad (b : Bool) (r : Fin n) (f : Bool → Bool → Bool → Bool → ℝ) :
    (condHub n b).E (fun ω => f (ω (some (r, true)) 0) (ω (some (r, true)) 1)
        (ω (some (r, false)) 0) (ω (some (r, false)) 1))
      = ∑ x0 : Bool, ∑ x1 : Bool, ∑ y0 : Bool, ∑ y1 : Bool,
        (1 / 4) * (if x1 = b then 3 / 4 else 1 / 4) * (if y1 = b then 3 / 4 else 1 / 4)
          * f x0 x1 y0 y1 := by
  rw [condHub_E_split b (some (r, true)) 0 (fun u ω => f u (ω (some (r, true)) 1)
    (ω (some (r, false)) 0) (ω (some (r, false)) 1))
    (fun u ω ω' h => by rw [h _ _ (by simp), h _ _ (by simp), h _ _ (by simp)])]
  have s1 : ∀ x0, (condHub n b).E (fun ω => f x0 (ω (some (r, true)) 1)
      (ω (some (r, false)) 0) (ω (some (r, false)) 1)) = _ := fun x0 =>
    condHub_E_split b (some (r, true)) 1 (fun u ω => f x0 u
      (ω (some (r, false)) 0) (ω (some (r, false)) 1))
      (fun u ω ω' h => by rw [h _ _ (by simp), h _ _ (by simp)])
  have s2 : ∀ x0 x1, (condHub n b).E (fun ω => f x0 x1
      (ω (some (r, false)) 0) (ω (some (r, false)) 1)) = _ := fun x0 x1 =>
    condHub_E_split b (some (r, false)) 0 (fun u ω => f x0 x1 u (ω (some (r, false)) 1))
      (fun u ω ω' h => by rw [h _ _ (by simp)])
  have s3 : ∀ x0 x1 y0, (condHub n b).E (fun ω => f x0 x1 y0 (ω (some (r, false)) 1)) = _ :=
    fun x0 x1 y0 => condHub_E_split b (some (r, false)) 1 (fun u _ => f x0 x1 y0 u)
      (fun u ω ω' h => rfl)
  simp only [s1, s2, s3, FiniteDesign.E_const, Fintype.sum_bool]
  cases b <;> simp [hubProb] <;> ring

/-- The [sum over pairs](goal) of [a function of the pair's four treatments](hyp:f). -/
def pairSum (f : Bool → Bool → Bool → Bool → ℝ) (ω : HubHist n) : ℝ :=
  ∑ r : Fin n, f (ω (some (r, true)) 0) (ω (some (r, true)) 1)
    (ω (some (r, false)) 0) (ω (some (r, false)) 1)

/-- **Concentration.** For [a bounded pair function](hyp:hB) with [mean `μ > 0` given the hub's
first treatment](hyp:hμ,hpos), [the sum over pairs is at most `nμ/2` with probability at most
`4B²/(nμ²)`](goal). -/
lemma pairSum_small_prob (hn : 0 < n) (b : Bool) (f : Bool → Bool → Bool → Bool → ℝ) (B μ : ℝ)
    (hB : ∀ x y z w, |f x y z w| ≤ B)
    (hμ : ∑ x0 : Bool, ∑ x1 : Bool, ∑ y0 : Bool, ∑ y1 : Bool,
        (1 / 4) * (if x1 = b then 3 / 4 else 1 / 4) * (if y1 = b then 3 / 4 else 1 / 4)
          * f x0 x1 y0 y1 = μ) (hpos : 0 < μ) :
    (condHub n b).Pr (fun ω => pairSum f ω ≤ n * μ / 2) ≤ 4 * B ^ 2 / (n * μ ^ 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set D := condHub n b
  set X : Fin n → HubHist n → ℝ := fun r ω => f (ω (some (r, true)) 0) (ω (some (r, true)) 1)
    (ω (some (r, false)) 0) (ω (some (r, false)) 1) with hX
  have hE : D.E (pairSum f) = n * μ := by
    have : D.E (pairSum f) = ∑ r : Fin n, D.E (X r) := FiniteDesign.E_sum _ _ _
    rw [this]
    simp only [hX, D, condHub_E_quad, hμ, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hcov : ∀ r r', r' ∉ ({r} : Finset (Fin n)) → D.Cov (X r) (X r') = 0 := by
    intro r r' hr
    have hne : r' ≠ r := by simpa using hr
    rw [FiniteDesign.Cov_eq]
    simp only [D, condHub_E]
    rw [FiniteDesign.E_prod_block_mul (fun x : HubUnit n × Fin 2 => hubCoin b x)
      (univ.filter fun x => x.1 = some (r, true) ∨ x.1 = some (r, false))
      (fun z => X r fun k t => z (k, t)) (fun z => X r' fun k t => z (k, t)), sub_self]
    · intro w w' h
      simp only [hX]
      rw [h _ (by simp), h _ (by simp), h _ (by simp), h _ (by simp)]
    · intro w w' h
      simp only [hX]
      rw [h _ (by simp [hne]), h _ (by simp [hne]), h _ (by simp [hne]), h _ (by simp [hne])]
  have hVar : D.Var (pairSum f) ≤ B ^ 2 * n := by
    have : D.Var (pairSum f) ≤ B ^ 2 * ∑ r : Fin n, ((({r} : Finset (Fin n)).card : ℕ) : ℝ) :=
      Var_sum_le_sq_mul_sum_card D X (fun r => {r}) hcov (b := B) (fun r ω => hB _ _ _ _)
    simpa [Finset.card_univ, Fintype.card_fin] using this
  have hε : (0 : ℝ) < n * μ / 2 := by positivity
  calc D.Pr (fun ω => pairSum f ω ≤ n * μ / 2)
      ≤ D.Pr (fun ω => n * μ / 2 ≤ |pairSum f ω - D.E (pairSum f)|) := by
        refine D.Pr_mono _ _ fun ω hω => ?_
        rw [hE, abs_sub_comm]
        exact le_trans (by linarith) (le_abs_self _)
    _ ≤ D.Var (pairSum f) / (n * μ / 2) ^ 2 := D.chebyshev _ hε
    _ ≤ B ^ 2 * n / (n * μ / 2) ^ 2 := by gcongr
    _ = 4 * B ^ 2 / (n * μ ^ 2) := by field_simp; ring

/-! ### The estimator -/

/-- The [saturated regressors](goal) `m(a) = (1, a₁, a₂, a₁a₂)` of [a history](hyp:a). -/
def msm (a : Fin 2 → Bool) : Fin 4 → ℝ := ![1, bv (a 0), bv (a 1), bv (a 0) * bv (a 1)]

/-- The [proximity sets `Ω_j(0) = {j}`](goal). -/
def ownSet (n : ℕ) (j : HubUnit n) : Finset (HubUnit n) := {j}

/-- The [stabilized weights](goal) in the hub design. -/
noncomputable def hubW (ω : HubHist n) (j : HubUnit n) : ℝ := stabW (hubDesign n) hubL j ω

/-- The [regressors](goal) in the hub design. -/
def hubM (ω : HubHist n) (j : HubUnit n) : Fin 4 → ℝ := msm (ω j)

/-- The [estimator `β̂(0)` of eq. (8)](goal) in the hub design. -/
noncomputable def hubBeta (ω : HubHist n) : Fin 4 → ℝ :=
  betaHat (hubW ω) (hubM ω) (fun j => transOutcome (ownSet n) hubY j ω)

/-- The [contrast `m(1, 1)`](goal), which selects the AMR of always being treated. -/
def cOne : Fin 4 → ℝ := msm fun _ => true

/-- The [fitted AMR of `(1, 1)`](goal), `m(1, 1)'β̂(0)`. -/
noncomputable def hubR (ω : HubHist n) : ℝ := cOne ⬝ᵥ hubBeta ω

lemma transOutcome_ownSet (y : HubUnit n → HubHist n → ℝ) (j : HubUnit n) (ω : HubHist n) :
    transOutcome (ownSet n) y j ω = y j ω := by
  simp [transOutcome, proxAvg, ownSet]

lemma condP_nonneg {Ω ζ ν : Type*} [Fintype Ω] (D : FiniteDesign Ω) (Z : Ω → ζ) (z : ζ)
    (V : Ω → ν) (ω : Ω) : 0 ≤ condP D Z z V ω :=
  div_nonneg (FiniteDesign.Pr_nonneg _ _) (FiniteDesign.Pr_nonneg _ _)

lemma hubW_nonneg (ω : HubHist n) (j : HubUnit n) : 0 ≤ hubW ω j :=
  div_nonneg (Finset.prod_nonneg fun _ _ => condP_nonneg _ _ _ _ _)
    (Finset.prod_nonneg fun _ _ => condP_nonneg _ _ _ _ _)

lemma hubY_mem (j : HubUnit n) (ω : HubHist n) : 0 ≤ hubY j ω ∧ hubY j ω ≤ 1 := by
  obtain _ | ⟨r, s⟩ := j
  · norm_num [hubY]
  · simp only [hubY]; split_ifs <;> norm_num

/-- The indicator of the history `(1, 1)`. -/
def isOne (ω : HubHist n) (j : HubUnit n) : ℝ := bv (ω j 0) * bv (ω j 1)

lemma isOne_eq (ω : HubHist n) (j : HubUnit n) :
    isOne ω j = 0 ∨ (isOne ω j = 1 ∧ hubM ω j = cOne) := by
  unfold isOne hubM cOne msm bv
  cases ω j 0 <;> cases ω j 1 <;> simp

/-- The weighted count of the cell `(1, 1)`. -/
noncomputable def cellS (ω : HubHist n) : ℝ := ∑ j, hubW ω j * isOne ω j

/-- The weighted outcome total of the cell `(1, 1)`. -/
noncomputable def cellT (ω : HubHist n) : ℝ := ∑ j, hubW ω j * isOne ω j * hubY j ω

lemma cellT_mem (ω : HubHist n) : 0 ≤ cellT ω ∧ cellT ω ≤ cellS ω := by
  have h0 : ∀ j, 0 ≤ hubW ω j * isOne ω j := fun j => by
    rcases isOne_eq ω j with h | ⟨h, -⟩ <;> rw [h]
    · simp
    · simpa using hubW_nonneg ω j
  refine ⟨Finset.sum_nonneg fun j _ => mul_nonneg (h0 j) (hubY_mem j ω).1,
    Finset.sum_le_sum fun j _ => ?_⟩
  exact mul_le_of_le_one_right (h0 j) (hubY_mem j ω).2

/-- The dual vector of the cell `(1, 1)`: `v'm(a) = a₁a₂`. -/
def vOne : Fin 4 → ℝ := ![0, 0, 0, 1]

lemma vOne_dot (ω : HubHist n) (j : HubUnit n) : vOne ⬝ᵥ hubM ω j = isOne ω j := by
  simp [vOne, hubM, msm, isOne, dotProduct, Fin.sum_univ_four]

lemma gram_mulVec {U κ : Type*} [Fintype U] [Fintype κ] (w : U → ℝ) (m : U → κ → ℝ) (x : κ → ℝ) :
    (gram w m).mulVec x = fun k => ∑ j, w j * m j k * (m j ⬝ᵥ x) := by
  funext k
  simp only [gram, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

lemma gram_symm {U κ : Type*} [Fintype U] [Fintype κ] (w : U → ℝ) (m : U → κ → ℝ) :
    (gram w m).transpose = gram w m := by
  ext k l
  simp only [gram, Matrix.transpose_apply, Matrix.of_apply]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- `M'WM v = s · m(1, 1)` for the dual vector `v`. -/
lemma gram_vOne (ω : HubHist n) : (gram (hubW ω) (hubM ω)).mulVec vOne = cellS ω • cOne := by
  rw [gram_mulVec]
  funext k
  simp only [Pi.smul_apply, smul_eq_mul, cellS, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dotProduct_comm, vOne_dot]
  rcases isOne_eq ω j with h | ⟨h, hm⟩
  · rw [h]; ring
  · rw [h, hm]; ring

/-- The normal equation of the cell `(1, 1)`: if [the Gram matrix is invertible](hyp:h), then
[`s · m(1, 1)'β̂` is the weighted outcome total of the cell](goal). -/
lemma cellS_mul_hubR (ω : HubHist n) (h : IsUnit (gram (hubW ω) (hubM ω)).det) :
    cellS ω * hubR ω = cellT ω := by
  have h1 : (gram (hubW ω) (hubM ω)).mulVec (hubBeta ω)
      = fun k => ∑ j, hubW ω j * hubM ω j k * hubY j ω := by
    unfold hubBeta betaHat
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ h, Matrix.one_mulVec]
    simp only [transOutcome_ownSet]
  have h2 : vOne ⬝ᵥ (gram (hubW ω) (hubM ω)).mulVec (hubBeta ω) = cellS ω * hubR ω := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, gram_symm, gram_vOne,
      smul_dotProduct, smul_eq_mul, hubR]
  rw [← h2, h1]
  simp only [dotProduct, Finset.mul_sum, cellT]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← vOne_dot ω j]
  simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

lemma cellS_ne_zero (ω : HubHist n) (h : IsUnit (gram (hubW ω) (hubM ω)).det) : cellS ω ≠ 0 := by
  intro h0
  have h1 := gram_vOne ω
  rw [h0, zero_smul] at h1
  have h2 : vOne = 0 := by
    have := congrArg (gram (hubW ω) (hubM ω))⁻¹.mulVec h1
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ h, Matrix.one_mulVec,
      Matrix.mulVec_zero] at this
  have := congrFun h2 3
  simp [vOne] at this

lemma cellS_nonneg (ω : HubHist n) : 0 ≤ cellS ω := (cellT_mem ω).1.trans (cellT_mem ω).2

/-- [The fitted value lies in `[0, 1]`](goal) (it is `0` when the Gram matrix is singular). -/
lemma hubR_mem (ω : HubHist n) : 0 ≤ hubR ω ∧ hubR ω ≤ 1 := by
  by_cases h : IsUnit (gram (hubW ω) (hubM ω)).det
  · have hs := lt_of_le_of_ne (cellS_nonneg ω) (Ne.symm (cellS_ne_zero ω h))
    have hR := cellS_mul_hubR ω h
    have hT := cellT_mem ω
    constructor
    · by_contra hlt
      push Not at hlt
      nlinarith [mul_neg_of_pos_of_neg hs hlt]
    · by_contra hlt
      push Not at hlt
      nlinarith [mul_lt_mul_of_pos_left hlt hs]
  · have : hubR ω = 0 := by
      unfold hubR hubBeta betaHat
      rw [Matrix.nonsing_inv_apply_not_isUnit _ h]; simp
    rw [this]; norm_num

/-! ### The good event -/

/-- The number of members of a pair with a given history. -/
def cellF (a0 a1 : Bool) (x0 x1 y0 y1 : Bool) : ℝ :=
  bv (x0 == a0 && x1 == a1) + bv (y0 == a0 && y1 == a1)

/-- The outcome total of a pair's members in the cell `(1, 1)`. -/
def outF (x0 x1 y0 y1 : Bool) : ℝ :=
  bv x0 * bv x1 * (1 - bv y1) + bv y0 * bv y1 * (1 - bv x1)

/-- The pair statistic that decides on which side of `1/2` the estimate falls. -/
noncomputable def sigF (b : Bool) (x0 x1 y0 y1 : Bool) : ℝ :=
  if b then 2 * cellF true true x0 x1 y0 y1 - 16 / 3 * outF x0 x1 y0 y1
  else 16 * outF x0 x1 y0 y1 - 10 * cellF true true x0 x1 y0 y1

/-- The [good event](goal) given the hub's first treatment `b`. -/
def Good (b : Bool) (ω : HubHist n) : Prop :=
  (n : ℝ) / 4 < pairSum (sigF b) ω ∧ ∀ a0 a1, 0 < pairSum (cellF a0 a1) ω

/-- [The good event fails with probability at most `10000/n`](goal). -/
theorem good_prob (hn : 0 < n) (b : Bool) :
    (condHub n b).Pr (fun ω => ¬ Good b ω) ≤ 10000 / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (condHub n b).Pr (fun ω => pairSum (sigF b) ω ≤ n * (1 / 2) / 2)
      ≤ 4 * 20 ^ 2 / (n * (1 / 2) ^ 2) := by
    refine pairSum_small_prob hn b _ _ _ (fun x y z w => ?_) ?_ (by norm_num)
    · cases b <;> cases x <;> cases y <;> cases z <;> cases w <;>
        norm_num [sigF, cellF, outF, bv, abs_le]
    · cases b <;> norm_num [sigF, cellF, outF, bv]
  have h2 : ∀ a0 a1, (condHub n b).Pr (fun ω => pairSum (cellF a0 a1) ω
      ≤ n * (if a1 = b then 3 / 4 else 1 / 4) / 2)
      ≤ 4 * 2 ^ 2 / (n * (if a1 = b then 3 / 4 else 1 / 4) ^ 2) := by
    intro a0 a1
    refine pairSum_small_prob hn b _ _ _ (fun x y z w => ?_) ?_ (by split_ifs <;> norm_num)
    · cases a0 <;> cases a1 <;> cases x <;> cases y <;> cases z <;> cases w <;>
        norm_num [cellF, bv, abs_le]
    · cases b <;> cases a0 <;> cases a1 <;> norm_num [cellF, bv]
  have h3 : ∀ a0 a1, (condHub n b).Pr (fun ω => pairSum (cellF a0 a1) ω ≤ 0) ≤ 256 / n := by
    intro a0 a1
    refine ((condHub n b).Pr_mono _ _ fun ω hω => ?_).trans ((h2 a0 a1).trans ?_)
    · refine hω.trans ?_
      split_ifs <;> positivity
    · rw [div_le_div_iff₀ (by split_ifs <;> positivity) hn']
      split_ifs <;> nlinarith
  have hmono : (condHub n b).Pr (fun ω => ¬ Good b ω) ≤ (condHub n b).Pr (fun ω =>
      pairSum (sigF b) ω ≤ n * (1 / 2) / 2 ∨ ((pairSum (cellF true true) ω ≤ 0 ∨
        pairSum (cellF true false) ω ≤ 0) ∨ (pairSum (cellF false true) ω ≤ 0 ∨
        pairSum (cellF false false) ω ≤ 0))) := by
    refine (condHub n b).Pr_mono _ _ fun ω hω => ?_
    by_contra hcon
    push Not at hcon
    obtain ⟨c1, ⟨c2, c3⟩, c4, c5⟩ := hcon
    refine hω ⟨by linarith, fun a0 a1 => ?_⟩
    cases a0 <;> cases a1 <;> assumption
  refine hmono.trans ((Pr_or_le _ _ _).trans ?_)
  have h4 := (Pr_or_le (condHub n b)
      (fun ω => pairSum (cellF true true) ω ≤ 0 ∨ pairSum (cellF true false) ω ≤ 0)
    (fun ω => pairSum (cellF false true) ω ≤ 0 ∨ pairSum (cellF false false) ω ≤ 0)).trans
    (add_le_add (Pr_or_le _ _ _) (Pr_or_le _ _ _))
  have e : (10000 : ℝ) / n = 4 * 20 ^ 2 / (n * (1 / 2) ^ 2) + (256 / n + 256 / n
      + (256 / n + 256 / n)) + 2576 / n := by field_simp; norm_num
  have h5 : (0 : ℝ) ≤ 2576 / n := by positivity
  rw [e]
  linarith [h1, h3 true true, h3 true false, h3 false true, h3 false false]

lemma sum_hubUnit (f : HubUnit n → ℝ) :
    ∑ j, f j = f none + ∑ r : Fin n, (f (some (r, true)) + f (some (r, false))) := by
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp [Fintype.sum_bool]

/-- The common weight of a pair member treated in period 2. -/
noncomputable def wOne (b : Bool) : ℝ := if b then 2 / 3 else 2

lemma hubW_isOne {ω : HubHist n} (hp : (hubDesign n).p ω ≠ 0) (p : Fin n × Bool) :
    hubW ω (some p) * isOne ω (some p) = wOne (ω none 0) * isOne ω (some p) := by
  unfold hubW
  rw [hub_stabW_some p hp]
  unfold isOne wOne bv
  cases ω (some p) 1 <;> cases ω none 0 <;> simp

lemma hubW_none {ω : HubHist n} (hp : (hubDesign n).p ω ≠ 0) : hubW ω none = 1 :=
  hub_stabW_none hp

lemma cellS_eq {ω : HubHist n} (hp : (hubDesign n).p ω ≠ 0) :
    cellS ω = isOne ω none + wOne (ω none 0) * pairSum (cellF true true) ω := by
  unfold cellS pairSum
  rw [sum_hubUnit, hubW_none hp, one_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hubW_isOne hp, hubW_isOne hp, ← mul_add]
  congr 1
  unfold isOne cellF bv
  cases ω (some (r, true)) 0 <;> cases ω (some (r, true)) 1 <;>
    cases ω (some (r, false)) 0 <;> cases ω (some (r, false)) 1 <;> simp

lemma cellT_eq {ω : HubHist n} (hp : (hubDesign n).p ω ≠ 0) :
    cellT ω = isOne ω none / 2 + wOne (ω none 0) * pairSum outF ω := by
  unfold cellT pairSum
  rw [sum_hubUnit, hubW_none hp, one_mul, Finset.mul_sum]
  have h0 : hubY none ω = 1 / 2 := rfl
  rw [h0]
  congr 1
  · ring
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hubW_isOne hp, hubW_isOne hp]
  have h1 : hubY (some (r, true)) ω
      = if ω (some (r, true)) 1 = ω (some (r, false)) 1 then 0 else 1 := rfl
  have h2 : hubY (some (r, false)) ω
      = if ω (some (r, false)) 1 = ω (some (r, true)) 1 then 0 else 1 := rfl
  rw [h1, h2]
  unfold isOne outF bv
  cases ω (some (r, true)) 0 <;> cases ω (some (r, true)) 1 <;>
    cases ω (some (r, false)) 0 <;> cases ω (some (r, false)) 1 <;> simp

lemma isOne_none_mem (ω : HubHist n) (j : HubUnit n) : 0 ≤ isOne ω j ∧ isOne ω j ≤ 1 := by
  rcases isOne_eq ω j with h | ⟨h, -⟩ <;> rw [h] <;> norm_num

lemma pairSum_sigF (b : Bool) (ω : HubHist n) : pairSum (sigF b) ω
    = if b then 2 * pairSum (cellF true true) ω - 16 / 3 * pairSum outF ω
      else 16 * pairSum outF ω - 10 * pairSum (cellF true true) ω := by
  unfold pairSum sigF
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true, Finset.mul_sum,
    Finset.sum_sub_distrib]

lemma outF_le (ω : HubHist n) :
    0 ≤ pairSum outF ω ∧ pairSum outF ω ≤ pairSum (cellF true true) ω := by
  constructor
  · refine Finset.sum_nonneg fun r _ => ?_
    unfold outF bv; split_ifs <;> norm_num
  · refine Finset.sum_le_sum fun r _ => ?_
    unfold outF cellF bv
    cases ω (some (r, true)) 0 <;> cases ω (some (r, true)) 1 <;>
      cases ω (some (r, false)) 0 <;> cases ω (some (r, false)) 1 <;> norm_num

/-- On the good event the weighted cell count is at least `n/12`, and the cell mean is on the side
of `1/2` that the hub's first treatment decides. -/
lemma good_cell (hn : 4 ≤ n) {ω : HubHist n} (hp : (hubDesign n).p ω ≠ 0)
    (hg : Good (ω none 0) ω) :
    (n : ℝ) / 12 ≤ cellS ω ∧ (ω none 0 = true → cellT ω ≤ 3 / 8 * cellS ω)
      ∧ (ω none 0 = false → 5 / 8 * cellS ω ≤ cellT ω) := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 := hg.1
  rw [pairSum_sigF] at h1
  rw [cellS_eq hp, cellT_eq hp]
  have hh := isOne_none_mem ω none
  have ho := outF_le ω
  cases hb : ω none 0
  · simp only [hb, wOne, Bool.false_eq_true, if_false] at h1 ⊢
    exact ⟨by linarith, fun h => h.elim, fun _ => by linarith⟩
  · simp only [hb, wOne, if_true] at h1 ⊢
    exact ⟨by linarith, fun _ => by linarith, fun h => by simp at h⟩

/-- On the good event [the Gram matrix is invertible](goal): every cell is occupied. -/
lemma good_det {ω : HubHist n} (hp : (hubDesign n).p ω ≠ 0) (hg : Good (ω none 0) ω) :
    IsUnit (gram (hubW ω) (hubM ω)).det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have hq : ∑ j, hubW ω j * (hubM ω j ⬝ᵥ x) ^ 2 = 0 := by
    have h1 : x ⬝ᵥ (gram (hubW ω) (hubM ω)).mulVec x = 0 := by rw [hx]; simp
    rw [gram_mulVec] at h1
    rw [← h1]
    simp only [dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_nonneg (hubW_nonneg ω j) (sq_nonneg _))).1 hq
  have hcell : ∀ a0 a1, msm ![a0, a1] ⬝ᵥ x = 0 := by
    intro a0 a1
    obtain ⟨r, -, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hg.2 a0 a1).ne'
    have hj : ∃ p : Fin n × Bool, ω (some p) 0 = a0 ∧ ω (some p) 1 = a1 := by
      by_contra hcon
      push Not at hcon
      have c1 := hcon (r, true)
      have c2 := hcon (r, false)
      apply hr
      unfold cellF bv
      have d1 : (ω (some (r, true)) 0 == a0 && ω (some (r, true)) 1 == a1) = false := by
        by_contra h; simp at h; exact c1 h.1 h.2
      have d2 : (ω (some (r, false)) 0 == a0 && ω (some (r, false)) 1 == a1) = false := by
        by_contra h; simp at h; exact c2 h.1 h.2
      rw [d1, d2]; simp
    obtain ⟨p, h0, h1⟩ := hj
    have hw : hubW ω (some p) ≠ 0 := by
      unfold hubW; rw [hub_stabW_some p hp]; split_ifs <;> norm_num
    have := (mul_eq_zero.1 (hterm (some p) (Finset.mem_univ _))).resolve_left hw
    have hm : hubM ω (some p) = msm ![a0, a1] := by
      simp [hubM, msm, h0, h1]
    rw [← hm]
    exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  apply hx0
  have e1 := hcell false false
  have e2 := hcell true false
  have e3 := hcell false true
  have e4 := hcell true true
  simp [msm, bv, dotProduct, Fin.sum_univ_four] at e1 e2 e3 e4
  funext k
  fin_cases k <;> simp <;> linarith

/-- On the good event [the estimate is at most `3/8` or at least `5/8`](goal), as the hub's first
treatment is 1 or 0. -/
theorem good_hubR (hn : 4 ≤ n) {ω : HubHist n} (hp : (hubDesign n).p ω ≠ 0)
    (hg : Good (ω none 0) ω) :
    (ω none 0 = true → hubR ω ≤ 3 / 8) ∧ (ω none 0 = false → 5 / 8 ≤ hubR ω) := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨hs, ht, hf⟩ := good_cell hn hp hg
  have hR := cellS_mul_hubR ω (good_det hp hg)
  have hpos : 0 < cellS ω := by linarith
  constructor
  · intro hb
    have := ht hb
    rw [← hR] at this
    exact le_of_mul_le_mul_left (by linarith) hpos
  · intro hb
    have := hf hb
    rw [← hR] at this
    exact le_of_mul_le_mul_left (by linarith) hpos

/-! ### Probabilities under the mixture -/

lemma condHub_support (b : Bool) {ω : HubHist n} (h : (condHub n b).p ω ≠ 0) : ω none 0 = b := by
  by_contra hω
  have h0 : (condHub n b).E (fun ω => 1 - pInd (ω none 0 = b)) = 0 := by
    rw [condHub_E_apply b none 0 (fun c => 1 - pInd (c = b)), FiniteDesign.E_sub, hubCoin_ind,
      FiniteDesign.E_const]
    cases b <;> simp [hubProb]
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => mul_nonneg
    ((condHub n b).p_nonneg w) (by unfold pInd; split_ifs <;> norm_num))).1 h0 ω
      (Finset.mem_univ ω)
  rw [pInd_not hω, sub_zero, mul_one] at h1
  exact h h1

lemma hubDesign_p_ne_zero (b : Bool) {ω : HubHist n} (h : (condHub n b).p ω ≠ 0) :
    (hubDesign n).p ω ≠ 0 := by
  have h1 := (condHub n true).p_nonneg ω
  have h2 := (condHub n false).p_nonneg ω
  change ((condHub n true).p ω + (condHub n false).p ω) / 2 ≠ 0
  cases b
  · have := lt_of_le_of_ne h2 (Ne.symm h)
    positivity
  · have := lt_of_le_of_ne h1 (Ne.symm h)
    positivity

/-- Monotonicity of probability on the support, given the hub's first treatment. -/
lemma condHub_Pr_mono (b : Bool) (A B : HubHist n → Prop) [DecidablePred A] [DecidablePred B]
    (h : ∀ ω, (hubDesign n).p ω ≠ 0 → ω none 0 = b → A ω → B ω) :
    (condHub n b).Pr A ≤ (condHub n b).Pr B := by
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases hp : (condHub n b).p ω = 0
  · simp [hp]
  · refine mul_le_mul_of_nonneg_left ?_ ((condHub n b).p_nonneg ω)
    have := h ω (hubDesign_p_ne_zero b hp) (condHub_support b hp)
    by_cases hA : A ω
    · simp [FiniteDesign.ind, hA, this hA]
    · simp only [FiniteDesign.ind, hA, if_false]; split_ifs <;> norm_num

lemma hubDesign_Pr (A : HubHist n → Prop) [DecidablePred A] :
    (hubDesign n).Pr A = ((condHub n true).Pr A + (condHub n false).Pr A) / 2 := hubDesign_E _

/-- The [good event of the hub design](goal): the good event for the hub's realized first
treatment, on the support. -/
def HubGood (ω : HubHist n) : Prop := (hubDesign n).p ω ≠ 0 ∧ Good (ω none 0) ω

/-- [The good event fails with probability at most `10000/n`](goal) under the hub design. -/
theorem hub_good_prob (hn : 0 < n) :
    (hubDesign n).Pr (fun ω => ¬ HubGood ω) ≤ 10000 / n := by
  have h : ∀ b, (condHub n b).Pr (fun ω => ¬ HubGood ω) ≤ 10000 / n := fun b =>
    (condHub_Pr_mono b (fun ω => ¬ HubGood ω) (fun ω => ¬ Good b ω)
      fun ω hp hb hω hg => hω ⟨hp, by rw [hb]; exact hg⟩).trans
      (good_prob hn b)
  rw [hubDesign_Pr]
  linarith [h true, h false]

/-- **The variance does not vanish**: [`Var(m(1, 1)'β̂) ≥ 1/256`](goal) once
[`n ≥ 20000`](hyp:hn). -/
theorem hub_var_ge (hn : 20000 ≤ n) : 1 / 256 ≤ (hubDesign n).Var hubR := by
  have hn0 : 0 < n := by omega
  have hn' : (20000 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (10000 : ℝ) / n ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hside : ∀ b, 1 / 2 ≤ (condHub n b).Pr
      (fun ω => if b then hubR ω ≤ 3 / 8 else 5 / 8 ≤ hubR ω) := by
    intro b
    have h1 := good_prob hn0 b
    rw [Pr_not (condHub n b) (fun ω => if b then hubR ω ≤ 3 / 8 else 5 / 8 ≤ hubR ω)]
    have h3 : (condHub n b).Pr (fun ω => ¬ (if b then hubR ω ≤ 3 / 8 else 5 / 8 ≤ hubR ω))
        ≤ (condHub n b).Pr (fun ω => ¬ Good b ω) := by
      refine condHub_Pr_mono b _ _ fun ω hp hb hω hg => hω ?_
      have := good_hubR (by omega) hp (by rw [hb]; exact hg)
      cases b
      · simpa using this.2 hb
      · simpa using this.1 hb
    linarith
  set m := (hubDesign n).E hubR with hm
  have hlow : ∀ (b : Bool) (A : HubHist n → Prop), (∀ ω, A ω → 1 / 64 ≤ (hubR ω - m) ^ 2) →
      1 / 2 ≤ (condHub n b).Pr A → 1 / 128 ≤ (condHub n b).E (fun ω => (hubR ω - m) ^ 2) := by
    intro b A hA hP
    have : (condHub n b).E (fun ω => 1 / 64 * FiniteDesign.ind A ω)
        ≤ (condHub n b).E (fun ω => (hubR ω - m) ^ 2) := by
      refine Finset.sum_le_sum fun ω _ =>
        mul_le_mul_of_nonneg_left ?_ ((condHub n b).p_nonneg ω)
      by_cases h : A ω
      · simpa [FiniteDesign.ind, h] using hA ω h
      · simpa [FiniteDesign.ind, h] using sq_nonneg (hubR ω - m)
    rw [FiniteDesign.E_const_mul, FiniteDesign.E_ind] at this
    linarith
  have hnn : ∀ b, 0 ≤ (condHub n b).E (fun ω => (hubR ω - m) ^ 2) := fun b =>
    FiniteDesign.E_nonneg _ fun ω => sq_nonneg _
  unfold FiniteDesign.Var
  rw [← hm, hubDesign_E]
  rcases le_total (1 / 2) m with h | h
  · have := hlow true _ (fun ω (hω : if true then hubR ω ≤ 3 / 8 else 5 / 8 ≤ hubR ω) => by
      have h' : hubR ω ≤ 3 / 8 := by simpa using hω
      nlinarith) (hside true)
    linarith [hnn false]
  · have := hlow false _ (fun ω (hω : if false then hubR ω ≤ 3 / 8 else 5 / 8 ≤ hubR ω) => by
      have h' : 5 / 8 ≤ hubR ω := by simpa using hω
      nlinarith) (hside false)
    linarith [hnn true]

lemma hub_var_le : (hubDesign n).Var hubR ≤ 1 := by
  have := Var_le_sq_of_abs_le (hubDesign n) hubR 1 fun ω => by
    rw [abs_le]; constructor <;> linarith [(hubR_mem ω).1, (hubR_mem ω).2]
  simpa using this

/-! ### The HAC estimator -/

lemma residY_ownSet (w : HubUnit n → ℝ) (m : HubUnit n → Fin 4 → ℝ) (Y : HubUnit n → ℝ)
    (β : Fin 4 → ℝ) (i : HubUnit n) (l : Fin 4) :
    residY (ownSet n) w m Y β i l = w i * m i l * (Y i - m i ⬝ᵥ β) := by
  have hf : univ.filter (fun k : HubUnit n => i ∈ ownSet n k) = {i} := by
    ext k; simp [ownSet, eq_comm]
  unfold residY
  rw [hf]
  simp [ownSet]
  ring

/-- The [HAC estimator](goal) in the hub design, for [a kernel matrix](hyp:K). -/
noncomputable def hubHac (K : Matrix (HubUnit n) (HubUnit n) ℝ) (ω : HubHist n) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  hacCov K (ownSet n) (hubW ω) (hubM ω) (fun i => hubY i ω) (hubBeta ω)

/-- The HAC estimate for the contrast `m(1, 1)`. -/
lemma quad_hubHac (K : Matrix (HubUnit n) (HubUnit n) ℝ) (ω : HubHist n)
    (h : IsUnit (gram (hubW ω) (hubM ω)).det) :
    cOne ⬝ᵥ (hubHac K ω).mulVec cOne = (Fintype.card (HubUnit n) : ℝ) / cellS ω ^ 2
      * ∑ i, ∑ j, K i j * (hubW ω i * isOne ω i * (hubY i ω - hubR ω))
        * (hubW ω j * isOne ω j * (hubY j ω - hubR ω)) := by
  have hs := cellS_ne_zero ω h
  set G := gram (hubW ω) (hubM ω) with hG
  set E : Matrix (HubUnit n) (Fin 4) ℝ :=
    Matrix.of (residY (ownSet n) (hubW ω) (hubM ω) (fun i => hubY i ω) (hubBeta ω)) with hE
  have hGc : G⁻¹.mulVec cOne = (cellS ω)⁻¹ • vOne := by
    have h1 : cOne = (cellS ω)⁻¹ • G.mulVec vOne := by
      rw [gram_vOne, smul_smul, inv_mul_cancel₀ hs, one_smul]
    rw [h1, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ h,
      Matrix.one_mulVec]
  have hGt : G⁻¹.transpose = G⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, gram_symm]
  have hEv : E.mulVec vOne = fun i => hubW ω i * isOne ω i * (hubY i ω - hubR ω) := by
    funext i
    have h3 : E.mulVec vOne i = hubW ω i * hubM ω i 3 * (hubY i ω - hubM ω i ⬝ᵥ hubBeta ω) := by
      simp [Matrix.mulVec, dotProduct, vOne, Fin.sum_univ_four, hE, residY_ownSet]
    have h4 : hubM ω i 3 = isOne ω i := by simp [hubM, msm, isOne]
    rw [h3, h4]
    rcases isOne_eq ω i with h0 | ⟨h0, hm⟩
    · rw [h0]; ring
    · rw [hm, hubR]
  have hmain : cOne ⬝ᵥ (G⁻¹ * (E.transpose * K * E) * G⁻¹).mulVec cOne
      = (cellS ω)⁻¹ ^ 2 * (E.mulVec vOne ⬝ᵥ K.mulVec (E.mulVec vOne)) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hGc, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hGt, hGc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  unfold hubHac hacCov
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hmain, hEv]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  field_simp

/-- Fewer than `N` apart means the same pair: [at most two units](goal) lie within [a
bandwidth](hyp:hd) of any unit. -/
lemma hub_ball_card (i : HubUnit n) {d : ℕ} (hd : d ≤ 2 * n) :
    (univ.filter fun j => hubDist n i j ≤ d).card ≤ 2 := by
  have hsub : (univ.filter fun j => hubDist n i j ≤ d)
      ⊆ univ.filter fun j : HubUnit n => i.map Prod.fst = j.map Prod.fst := by
    intro j hj
    have hj' := (Finset.mem_filter.1 hj).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    unfold hubDist at hj'
    split_ifs at hj' with h1 h2
    · rw [h1]
    · exact h2
    · omega
  refine (Finset.card_le_card hsub).trans ?_
  obtain _ | ⟨r, s⟩ := i
  · have : (univ.filter fun j : HubUnit n => (none : HubUnit n).map Prod.fst = j.map Prod.fst)
        ⊆ {none} := by
      intro j hj
      obtain _ | p := j
      · simp
      · simp at hj
    exact (Finset.card_le_card this).trans (by simp)
  · have : (univ.filter fun j : HubUnit n =>
        (some (r, s) : HubUnit n).map Prod.fst = j.map Prod.fst)
        ⊆ {some (r, true), some (r, false)} := by
      intro j hj
      obtain _ | ⟨r', s'⟩ := j
      · simp at hj
      · have hr : r = r' := by
          have := (Finset.mem_filter.1 hj).2
          simpa only [Option.map_some, Option.some.injEq] using this
        subst hr
        rcases s' with _ | _ <;> simp
    exact (Finset.card_le_card this).trans Finset.card_le_two

/-- **The HAC estimate stays bounded**: on the good event, [the uniform-kernel HAC estimate for
`m(1, 1)'β̂` is at most `10368`](goal), whatever [the bandwidth `d̄ < N`](hyp:hd). -/
theorem hub_quad_hac_le (hn : 4 ≤ n) {ω : HubHist n} (hg : HubGood ω) {d : ℕ} (hd : d ≤ 2 * n) :
    cOne ⬝ᵥ (hubHac (unifKernel (hubDist n) d) ω).mulVec cOne ≤ 10368 := by
  obtain ⟨hp, hg⟩ := hg
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hs := (good_cell hn hp hg).1
  have hs0 : 0 < cellS ω := by linarith
  rw [quad_hubHac _ _ (good_det hp hg)]
  set g : HubUnit n → ℝ := fun i => hubW ω i * isOne ω i * (hubY i ω - hubR ω) with hgdef
  have hgb : ∀ i, |g i| ≤ 2 := by
    intro i
    have hw : |hubW ω i * isOne ω i| ≤ 2 := by
      have h1 : hubW ω i ≤ 2 := by
        obtain _ | p := i
        · rw [hubW_none hp]; norm_num
        · unfold hubW; rw [hub_stabW_some p hp]; split_ifs <;> norm_num
      have h2 := isOne_none_mem ω i
      have h3 := hubW_nonneg ω i
      rw [abs_of_nonneg (mul_nonneg h3 h2.1)]
      nlinarith
    have hy : |hubY i ω - hubR ω| ≤ 1 := by
      have h1 := hubY_mem i ω
      have h2 := hubR_mem ω
      rw [abs_le]; constructor <;> linarith
    calc |g i| = |hubW ω i * isOne ω i| * |hubY i ω - hubR ω| := abs_mul _ _
      _ ≤ 2 * 1 := mul_le_mul hw hy (abs_nonneg _) (by norm_num)
      _ = 2 := by norm_num
  have hcard : (Fintype.card (HubUnit n) : ℝ) = 2 * n + 1 := by
    simp [Fintype.card_option, Fintype.card_prod]; ring
  have hsum : ∑ i, ∑ j, unifKernel (hubDist n) d i j * g i * g j ≤ 8 * (2 * n + 1) := by
    calc ∑ i, ∑ j, unifKernel (hubDist n) d i j * g i * g j
        ≤ ∑ i : HubUnit n, ∑ j, (if hubDist n i j ≤ d then (4 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          unfold unifKernel
          simp only [Matrix.of_apply]
          split_ifs
          · rw [one_mul]
            calc g i * g j ≤ |g i * g j| := le_abs_self _
              _ = |g i| * |g j| := abs_mul _ _
              _ ≤ 2 * 2 := mul_le_mul (hgb i) (hgb j) (abs_nonneg _) (by norm_num)
              _ = 4 := by norm_num
          · simp
      _ ≤ ∑ _i : HubUnit n, (8 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have : ((univ.filter fun j => hubDist n i j ≤ d).card : ℝ) ≤ 2 := by
            exact_mod_cast hub_ball_card i hd
          linarith
      _ = 8 * (2 * n + 1) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]; ring
  rw [hcard]
  calc (2 * (n : ℝ) + 1) / cellS ω ^ 2 * ∑ i, ∑ j, unifKernel (hubDist n) d i j * g i * g j
      ≤ (2 * (n : ℝ) + 1) / cellS ω ^ 2 * (8 * (2 * n + 1)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 8 * (2 * (n : ℝ) + 1) ^ 2 / cellS ω ^ 2 := by ring
    _ ≤ 8 * (2 * (n : ℝ) + 1) ^ 2 / ((n : ℝ) / 12) ^ 2 := by gcongr
    _ ≤ 10368 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith

end WangJetsupphasuk
end ExperimentLib
