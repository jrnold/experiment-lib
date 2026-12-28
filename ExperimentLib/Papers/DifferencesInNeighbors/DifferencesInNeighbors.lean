/-
M36: Peng, Ye & Zheng, "Differences-in-Neighbors for Network Interference in Experiments"
(arXiv:2503.02271). See `docs/notes/differences-in-neighbors-proof-check.md`.

Setting: `Graph U` (symmetric, irreflexive neighborhoods `N i`), Bernoulli(`p`) designs with a
common `p ∈ (0, 1)`, potential outcomes `y i z` indexed by the full assignment, and the ATE
`gate y = (1/N) ∑ᵢ (yᵢ(1) − yᵢ(0))`.

* Weights: `eta p b = b/p − (1 − b)/(1 − p)` and `xi p b = b(1 − p)/p + (1 − b)p/(1 − p)`, with
  the paper's eq. (basic-property) moments (`coin_eta`, `coin_abs_eta`, `coin_xi`,
  `coin_eta_sq`, `coin_xi_sq`).
* The estimator `dn` in the credit-assignment form (eq. DN-assignment-view) and `dnNbr` in the
  neighbor form (eq. DN-p-probability); `dn_eq_dnNbr` is the credit-assignment identity. At
  `p = 1/2` it is Causalean's HT direct estimator plus Hu–Li–Wager's `htAIE`
  (`dn_half_eq_ht_add_htAIE`), so `E[DN] = AOE` there (`dn_half_unbiased_aoe`).
* `E_dn`: `E[DN]` is the first-order expansion of the ATE, for every outcome schedule (no
  interference assumption): `(1/N) ∑ᵢ (E f¹ᵢ − E f⁰ᵢ + ∑_{j ∈ Nᵢ} ((1 − p) E ∂ⱼf¹ᵢ + p E ∂ⱼf⁰ᵢ))`.
* Theorem 1, sharpened (`dn_bias_le`): under neighborhood interference and per-unit
  `εᵢ`-smoothness on neighbor pairs, `|ATE − E[DN]| ≤ (1/N) ∑ᵢ ((1 − p)² + p²) C(dᵢ, 2) εᵢ`;
  the paper's `d²ε` follows (`dn_bias_le_d_sq`). The constant is attained for every graph
  (`dn_bias_tight`), so on `d`-regular graphs with `d ≥ 2` the worst-case bias over
  `ε`-smooth outcomes is of order `d²ε`; the paper proves only the upper bound. `Smooth.lean`
  derives `ε = L δ²` from Assumption 2 and states the bounds in terms of `L` and `δ`.
* The cluster block lemma (`abs_blockDiff_le`, the appendix lemma with weights) and the cluster
  DN bias bound (`dnCluster_bias_le`, Theorem `thm:dn-cluster-bias`) with the appendix's
  definition of `N_i^C`, which excludes `i`'s own cluster. The main-text definition (all clusters
  containing a neighbor) is biased even without interference (`dnCluster_mainText_bias`).
* Horvitz–Thompson: the printed estimator (product over `N_i` only) has expectation `0` for the
  outcome `yᵢ = zᵢ` on every graph, while the ATE is `1` (`htPrinted_counterexample`); with the
  product over `N_i ∪ {i}` it is unbiased (`htClosed_unbiased`).
* Multiplicative model: the exact second difference (`sdiff_multModel`) and the smoothness
  constant `ε ≤ |c₀| (δc/d)² e^{δc}` when `aₗ = δcₗ/d` (`multModel_eps_le`), so `d² ε = O(δ²)`.
-/
module

public import ExperimentLib.Statistics.DesignBased.Variance
public import ExperimentLib.Statistics.DesignBased.Designs
public import ExperimentLib.Core.Model.DirectIndirectBernoulli
public import Mathlib.Analysis.Complex.Exponential

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib
namespace DiffNbrs

/-! ### Weights and their moments -/

/-- The [signed inverse-propensity weight](goal) `η = b/p − (1 − b)/(1 − p)` of [an
assignment](hyp:b) under [treatment probability `p`](hyp:p). -/
noncomputable def eta (p : ℝ) (b : Bool) : ℝ := if b then 1 / p else -(1 / (1 - p))

/-- The [propensity correction](goal) `ξ = b(1 − p)/p + (1 − b)p/(1 − p)` of [an
assignment](hyp:b) under [treatment probability `p`](hyp:p). -/
noncomputable def xi (p : ℝ) (b : Bool) : ℝ := if b then (1 - p) / p else p / (1 - p)

/-- The [Bernoulli(`p`) mean of a function of one coin](goal) `p h(1) + (1 − p) h(0)`. -/
def coinMean (p : ℝ) (h : Bool → ℝ) : ℝ := p * h true + (1 - p) * h false

section Moments

variable {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
include hp0 hp1

/-- `E[η] = 0` (eq. basic-property). -/
lemma coin_eta : coinMean p (eta p) = 0 := by
  have : (1 - p) ≠ 0 := by linarith
  simp [coinMean, eta]; field_simp; ring

/-- `E[|η|] = 2`. -/
lemma coin_abs_eta : coinMean p (fun b => |eta p b|) = 2 := by
  have h1 : (0 : ℝ) < 1 - p := by linarith
  simp only [coinMean, eta, if_true, Bool.false_eq_true, if_false, abs_neg,
    abs_of_pos (one_div_pos.mpr hp0), abs_of_pos (one_div_pos.mpr h1)]
  field_simp; ring

/-- `E[ξ] = 1`. -/
lemma coin_xi : coinMean p (xi p) = 1 := by
  have : (1 - p) ≠ 0 := by linarith
  simp [coinMean, xi]; field_simp; ring

/-- `E[η²] = 1/(p(1 − p))`. -/
lemma coin_eta_sq : coinMean p (fun b => eta p b ^ 2) = 1 / (p * (1 - p)) := by
  have : (1 - p) ≠ 0 := by linarith
  have : p ≠ 0 := hp0.ne'
  simp [coinMean, eta]; field_simp; ring

/-- `E[ξ²] = (3p² − 3p + 1)/(p(1 − p))`. -/
lemma coin_xi_sq : coinMean p (fun b => xi p b ^ 2) = (3 * p ^ 2 - 3 * p + 1) / (p * (1 - p)) := by
  have : (1 - p) ≠ 0 := by linarith
  have : p ≠ 0 := hp0.ne'
  simp [coinMean, xi]; field_simp; ring

/-- `ξ = p(1 − p) η²`. -/
lemma xi_eq (b : Bool) : xi p b = p * (1 - p) * eta p b ^ 2 := by
  have : (1 - p) ≠ 0 := by linarith
  have : p ≠ 0 := hp0.ne'
  cases b <;> simp [xi, eta] <;> field_simp

end Moments

/-- At `p = 1/2`, `ξ = 1`. -/
lemma xi_half (b : Bool) : xi (1 / 2) b = 1 := by cases b <;> norm_num [xi]

/-! ### Finite differences and block assignments -/

section Generic

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- [Setting every coordinate in a block to one value](goal): [the block](hyp:S) gets [the
value](hyp:b), the other coordinates keep [the assignment](hyp:z). -/
def setOn (S : Finset V) (b : Bool) (z : V → Bool) : V → Bool := fun u => if u ∈ S then b else z u

/-- The [first finite difference](goal) of [a function of the assignment](hyp:g) in [coordinate
`j`](hyp:j): `g(z^{j=1}) − g(z^{j=0})`. -/
def fd (g : (V → Bool) → ℝ) (j : V) (z : V → Bool) : ℝ :=
  g (Function.update z j true) - g (Function.update z j false)

omit [Fintype V] in
lemma fd_def (g : (V → Bool) → ℝ) (j : V) :
    fd g j = fun z => g (Function.update z j true) - g (Function.update z j false) := rfl

/-- The paper's [second finite difference](goal) `Δⱼₖ g(z)` of [a function of the
assignment](hyp:g) in [coordinates `j`](hyp:j) and [`k`](hyp:k):
`g(z^{j=1,k=1}) − g(z^{j=0,k=1}) − g(z^{j=1,k=0}) + g(z^{j=0,k=0})`. -/
def sdiff (g : (V → Bool) → ℝ) (j k : V) (z : V → Bool) : ℝ := fd (fd g j) k z

omit [Fintype V] in
lemma sdiff_eq (g : (V → Bool) → ℝ) (j k : V) (z : V → Bool) :
    sdiff g j k z
      = g (Function.update (Function.update z k true) j true)
        - g (Function.update (Function.update z k true) j false)
        - g (Function.update (Function.update z k false) j true)
        + g (Function.update (Function.update z k false) j false) := by
  simp only [sdiff, fd]; ring

omit [Fintype V] in
/-- Finite differences commute with fixing another coordinate. -/
lemma fd_comp_update (h : (V → Bool) → ℝ) {k l : V} (hlk : l ≠ k) (b : Bool) :
    fd (fun z => h (Function.update z k b)) l = fun z => fd h l (Function.update z k b) := by
  funext z
  simp only [fd, Function.update_comm hlk]

omit [Fintype V] in
/-- `Δⱼₖ` is symmetric. -/
lemma sdiff_comm (g : (V → Bool) → ℝ) (j k : V) (z : V → Bool) : sdiff g j k z = sdiff g k j z := by
  by_cases hjk : j = k
  · subst hjk; rfl
  rw [sdiff_eq, sdiff_eq, Function.update_comm hjk, Function.update_comm hjk,
    Function.update_comm hjk, Function.update_comm hjk]
  ring

omit [Fintype V] in
lemma setOn_empty (b : Bool) (z : V → Bool) : setOn ∅ b z = z := by
  funext u; simp [setOn]

omit [Fintype V] in
lemma setOn_insert (k : V) (S : Finset V) (b : Bool) (z : V → Bool) :
    setOn (insert k S) b z = setOn S b (Function.update z k b) := by
  funext u
  by_cases hu : u = k
  · subst hu; simp [setOn]
  · simp [setOn, hu]

omit [Fintype V] in
lemma setOn_update (S : Finset V) (k : V) (b : Bool) (z : V → Bool) :
    setOn S b (Function.update z k b) = Function.update (setOn S b z) k b := by
  funext u
  by_cases hu : u = k
  · subst hu; simp [setOn]
  · simp [setOn, hu]

omit [Fintype V] in
lemma setOn_singleton (k : V) (b : Bool) (z : V → Bool) :
    setOn {k} b z = Function.update z k b := by
  rw [← insert_empty, setOn_insert, setOn_empty]

/-! ### Bernoulli(`p`) facts -/

/-- The [Bernoulli(`p`) design](goal) on [a finite set of coordinates](hyp:V) with [a common
treatment probability](hyp:p). -/
noncomputable abbrev bern (V : Type*) [Fintype V] [DecidableEq V] (p : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) : FiniteDesign (V → Bool) :=
  Statistics.DesignBased.bernUniform V p hp0 hp1

variable {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)

/-- The [shift](goal) `b − p` of [a target coordinate value](hyp:b) from [the treatment
probability](hyp:p): `1 − p` for global treatment, `−p` for global control. -/
def shift (p : ℝ) (b : Bool) : ℝ := (if b then 1 else 0) - p

/-- `E g = p E[g(z^{k=1})] + (1 − p) E[g(z^{k=0})]`. -/
lemma E_split (g : (V → Bool) → ℝ) (k : V) :
    (bern V p hp0 hp1).E g
      = p * (bern V p hp0 hp1).E (fun z => g (Function.update z k true))
        + (1 - p) * (bern V p hp0 hp1).E (fun z => g (Function.update z k false)) := by
  have h := bernPoly_update (fun _ : V => p) k p g
  have hπ : Function.update (fun _ : V => p) k p = fun _ => p := by
    funext i; by_cases hi : i = k
    · subst hi; simp
    · simp [hi]
  rw [hπ] at h
  simp only [bern, Statistics.DesignBased.bernUniform,
    ← bernPoly_eq_E (fun _ : V => p) (fun _ => hp0) (fun _ => hp1)]
  exact h

/-- **One-coordinate expansion.** `E[g(z^{k=b})] = E g + (b − p) E[∂ₖ g]`. -/
lemma E_update (g : (V → Bool) → ℝ) (k : V) (b : Bool) :
    (bern V p hp0 hp1).E (fun z => g (Function.update z k b))
      = (bern V p hp0 hp1).E g + shift p b * (bern V p hp0 hp1).E (fd g k) := by
  rw [E_split hp0 hp1 g k, fd_def, FiniteDesign.E_sub]
  cases b <;> simp [shift] <;> ring

/-- `E[(if zₒ then a else c) X] = p a E[X(z^{o=1})] + (1 − p) c E[X(z^{o=0})]`. -/
lemma E_bool_mul (o : V) (a c : ℝ) (X : (V → Bool) → ℝ) :
    (bern V p hp0 hp1).E (fun z => (if z o then a else c) * X z)
      = p * a * (bern V p hp0 hp1).E (fun z => X (Function.update z o true))
        + (1 - p) * c * (bern V p hp0 hp1).E (fun z => X (Function.update z o false)) := by
  have h1 := E_ind_mul_bernoulli (fun _ : V => p) (fun _ => hp0) (fun _ => hp1) o true X
  have h0 := E_ind_mul_bernoulli (fun _ : V => p) (fun _ => hp0) (fun _ => hp1) o false X
  have hpt : ∀ z, (if z o then a else c) * X z
      = a * ((if z o = true then (1 : ℝ) else 0) * X z)
        + c * ((if z o = false then (1 : ℝ) else 0) * X z) := by
    intro z; cases z o <;> simp
  rw [FiniteDesign.E_congr _ hpt, FiniteDesign.E_add, FiniteDesign.E_const_mul,
    FiniteDesign.E_const_mul, h1, h0]
  simp [coinW]; ring

variable (hp0' : 0 < p) (hp1' : p < 1)
include hp0' hp1'

/-- `E[η(zₒ) Y] = E[Y(z^{o=1})] − E[Y(z^{o=0})]`. -/
lemma E_eta_mul (o : V) (Y : (V → Bool) → ℝ) :
    (bern V p hp0 hp1).E (fun z => eta p (z o) * Y z)
      = (bern V p hp0 hp1).E (fd Y o) := by
  have h := E_bool_mul hp0 hp1 o (1 / p) (-(1 / (1 - p))) Y
  have hq : (1 - p) ≠ 0 := by linarith
  have hp : p ≠ 0 := hp0'.ne'
  simp only [eta]
  rw [h, fd_def, FiniteDesign.E_sub]
  field_simp; ring

/-- The [DN weight of an own coordinate and a neighbor block](goal):
`η(zₒ) + ξ(zₒ) ∑_{v ∈ S} η(z_v)` for [the own coordinate](hyp:o), [the block](hyp:S) and
[treatment probability](hyp:p). -/
noncomputable def dnWeight (p : ℝ) (o : V) (S : Finset V) (z : V → Bool) : ℝ :=
  eta p (z o) + xi p (z o) * ∑ v ∈ S, eta p (z v)

/-- **`E[DN]` for one unit.** For [an own coordinate](hyp:o) outside [the block](hyp:S),
`E[w(z) Y(z)] = E f¹ − E f⁰ + ∑_{v ∈ S} ((1 − p) E ∂ᵥ f¹ + p E ∂ᵥ f⁰)`, with
`f^b = Y(z^{o=b})`. No assumption on `Y`. -/
theorem E_dnWeight_mul (o : V) (S : Finset V) (ho : o ∉ S) (Y : (V → Bool) → ℝ) :
    (bern V p hp0 hp1).E (fun z => dnWeight p o S z * Y z)
      = (bern V p hp0 hp1).E (fun z => Y (Function.update z o true))
        - (bern V p hp0 hp1).E (fun z => Y (Function.update z o false))
        + ∑ v ∈ S, ((1 - p) * (bern V p hp0 hp1).E (fd (fun z => Y (Function.update z o true)) v)
          + p * (bern V p hp0 hp1).E (fd (fun z => Y (Function.update z o false)) v)) := by
  have hpt : ∀ z, dnWeight p o S z * Y z
      = eta p (z o) * Y z + ∑ v ∈ S, (if z o then (1 - p) / p else p / (1 - p))
          * (eta p (z v) * Y z) := by
    intro z
    simp only [dnWeight, xi, add_mul, Finset.sum_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    ring
  rw [FiniteDesign.E_congr _ hpt, FiniteDesign.E_add, FiniteDesign.E_sum,
    E_eta_mul hp0 hp1 hp0' hp1', fd_def, FiniteDesign.E_sub]
  congr 1
  refine Finset.sum_congr rfl fun v hv => ?_
  have hvo : v ≠ o := fun h => ho (h ▸ hv)
  rw [E_bool_mul hp0 hp1]
  have hb : ∀ b : Bool, (fun z => eta p ((Function.update z o b) v) * Y (Function.update z o b))
      = fun z => eta p (z v) * Y (Function.update z o b) := by
    intro b; funext z; rw [Function.update_of_ne hvo]
  rw [hb true, hb false, E_eta_mul hp0 hp1 hp0' hp1', E_eta_mul hp0 hp1 hp0' hp1']
  have hq : (1 - p) ≠ 0 := by linarith
  have hp : p ≠ 0 := hp0'.ne'
  field_simp

end Generic

/-! ### The second-order remainder of the first-order expansion -/

section Taylor

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The [sum of pair weights over unordered pairs of a block](goal):
`(1/2) ∑_{j ∈ S} ∑_{l ∈ S, l ≠ j} w j l` for [pair weights](hyp:w) and [a block](hyp:S). -/
noncomputable def pairBound (w : V → V → ℝ) (S : Finset V) : ℝ :=
  (∑ j ∈ S, ∑ l ∈ S.erase j, w j l) / 2

omit [Fintype V] in
lemma pairBound_empty (w : V → V → ℝ) : pairBound w ∅ = 0 := by simp [pairBound]

omit [Fintype V] in
lemma pairBound_insert (w : V → V → ℝ) (hw : ∀ j l, w j l = w l j) (k : V) (S : Finset V)
    (hk : k ∉ S) : pairBound w (insert k S) = pairBound w S + ∑ j ∈ S, w j k := by
  unfold pairBound
  rw [Finset.sum_insert hk, Finset.erase_insert hk]
  have h : ∀ j ∈ S, ∑ l ∈ (insert k S).erase j, w j l = w j k + ∑ l ∈ S.erase j, w j l := by
    intro j hj
    have hjk : k ≠ j := fun h => hk (h ▸ hj)
    rw [Finset.erase_insert_of_ne hjk, Finset.sum_insert (fun h => hk (Finset.mem_of_mem_erase h))]
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib]
  have hs : ∑ l ∈ S, w k l = ∑ j ∈ S, w j k := Finset.sum_congr rfl fun j _ => hw k j
  rw [hs]; ring

omit [Fintype V] in
/-- With a constant weight, `pairBound` is `C(|S|, 2) ε`. -/
lemma pairBound_const (ε : ℝ) (S : Finset V) :
    pairBound (fun _ _ => ε) S = (S.card : ℝ) * ((S.card : ℝ) - 1) / 2 * ε := by
  unfold pairBound
  rw [Finset.sum_congr rfl fun j hj => by
    rw [Finset.sum_const, Finset.card_erase_of_mem hj, nsmul_eq_mul]]
  rw [Finset.sum_const, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos S.card with h | h
  · simp [h]
  · rw [Nat.cast_sub h]; push_cast; ring

omit [Fintype V] in
/-- With product weights `m j m l ε`, `pairBound ≤ (∑ m)² ε/2`. -/
lemma pairBound_prod_le (m : V → ℝ) (hm : ∀ j, 0 ≤ m j) (ε : ℝ) (hε : 0 ≤ ε) (S : Finset V) :
    pairBound (fun j l => m j * m l * ε) S ≤ (∑ j ∈ S, m j) ^ 2 * ε / 2 := by
  unfold pairBound
  have h : ∑ j ∈ S, ∑ l ∈ S.erase j, m j * m l * ε ≤ ∑ j ∈ S, ∑ l ∈ S, m j * m l * ε :=
    Finset.sum_le_sum fun j _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      fun l _ _ => mul_nonneg (mul_nonneg (hm j) (hm l)) hε
  have h2 : ∑ j ∈ S, ∑ l ∈ S, m j * m l * ε = (∑ j ∈ S, m j) ^ 2 * ε := by
    rw [sq, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
  linarith

variable {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)

/-- The [remainder of the first-order expansion](goal) of `E[g(z^{S=b})]` around
`E[g]`: `E[g(z^{S=b})] − E g − (b − p) ∑_{j ∈ S} E[∂ⱼ g]`, for [a target value](hyp:b), [a
block](hyp:S) and [a function of the assignment](hyp:g). -/
noncomputable def taylorRem (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) (S : Finset V)
    (g : (V → Bool) → ℝ) : ℝ :=
  (bern V p hp0 hp1).E (fun z => g (setOn S b z)) - (bern V p hp0 hp1).E g
    - shift p b * ∑ j ∈ S, (bern V p hp0 hp1).E (fd g j)

/-- **One step of the expansion.** Adding a coordinate `k ∉ S` to the block adds
`(b − p)² ∑_{j ∈ S} E[Δⱼₖ g]` to the remainder of `g(z^{k=b})`. -/
lemma taylorRem_insert (b : Bool) (k : V) (S : Finset V) (hk : k ∉ S) (g : (V → Bool) → ℝ) :
    taylorRem p hp0 hp1 b (insert k S) g
      = taylorRem p hp0 hp1 b S (fun z => g (Function.update z k b))
        + shift p b ^ 2 * ∑ j ∈ S, (bern V p hp0 hp1).E (sdiff g j k) := by
  have hfd : ∀ j ∈ S, (bern V p hp0 hp1).E (fd (fun z => g (Function.update z k b)) j)
      = (bern V p hp0 hp1).E (fd g j) + shift p b * (bern V p hp0 hp1).E (sdiff g j k) := by
    intro j hj
    have hjk : j ≠ k := fun h => hk (h ▸ hj)
    rw [fd_comp_update g hjk b, E_update hp0 hp1 (fd g j) k b]
    rfl
  have hk' := E_update hp0 hp1 g k b
  unfold taylorRem
  simp only [setOn_insert, setOn_update]
  rw [Finset.sum_insert hk, Finset.sum_congr rfl hfd, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hk']
  ring

/-- **Exact remainder for constant second differences.** If `Δⱼₖ g ≡ w j k` on distinct pairs of
the block, the remainder is exactly `(b − p)² ∑_{pairs} w`. -/
theorem taylorRem_eq_of_sdiff_const (b : Bool) (w : V → V → ℝ) (hw : ∀ j l, w j l = w l j) :
    ∀ (S : Finset V) (g : (V → Bool) → ℝ),
      (∀ j ∈ S, ∀ l ∈ S, j ≠ l → ∀ z, sdiff g j l z = w j l) →
      taylorRem p hp0 hp1 b S g = shift p b ^ 2 * pairBound w S := by
  intro S
  induction S using Finset.induction_on with
  | empty => intro g _; simp [taylorRem, setOn_empty, pairBound_empty]
  | insert k S hk ih =>
    intro g hg
    rw [taylorRem_insert hp0 hp1 b k S hk g, pairBound_insert w hw k S hk]
    have hgk : ∀ j ∈ S, ∀ l ∈ S, j ≠ l → ∀ z,
        sdiff (fun z => g (Function.update z k b)) j l z = w j l := by
      intro j hj l hl hjl z
      have hjk : j ≠ k := fun h => hk (h ▸ hj)
      have hlk : l ≠ k := fun h => hk (h ▸ hl)
      simp only [sdiff]
      rw [fd_comp_update g hjk b, fd_comp_update (fd g j) hlk b]
      exact hg j (Finset.mem_insert_of_mem hj) l (Finset.mem_insert_of_mem hl) hjl _
    rw [ih _ hgk]
    have : ∀ j ∈ S, (bern V p hp0 hp1).E (sdiff g j k) = w j k := by
      intro j hj
      have hjk : j ≠ k := fun h => hk (h ▸ hj)
      rw [FiniteDesign.E_congr _ (hg j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_self k S)
        hjk), FiniteDesign.E_const]
    rw [Finset.sum_congr rfl this]
    ring

/-- **The remainder bound.** If `|Δⱼₖ g| ≤ w j k` on distinct pairs of the block (symmetric
`w`), then `|remainder| ≤ (b − p)² ∑_{pairs} w`. -/
theorem abs_taylorRem_le (b : Bool) (w : V → V → ℝ) (hw : ∀ j l, w j l = w l j) :
    ∀ (S : Finset V) (g : (V → Bool) → ℝ),
      (∀ j ∈ S, ∀ l ∈ S, j ≠ l → ∀ z, |sdiff g j l z| ≤ w j l) →
      |taylorRem p hp0 hp1 b S g| ≤ shift p b ^ 2 * pairBound w S := by
  intro S
  induction S using Finset.induction_on with
  | empty => intro g _; simp [taylorRem, setOn_empty, pairBound_empty]
  | insert k S hk ih =>
    intro g hg
    rw [taylorRem_insert hp0 hp1 b k S hk g, pairBound_insert w hw k S hk]
    have hgk : ∀ j ∈ S, ∀ l ∈ S, j ≠ l → ∀ z,
        |sdiff (fun z => g (Function.update z k b)) j l z| ≤ w j l := by
      intro j hj l hl hjl z
      have hjk : j ≠ k := fun h => hk (h ▸ hj)
      have hlk : l ≠ k := fun h => hk (h ▸ hl)
      simp only [sdiff]
      rw [fd_comp_update g hjk b, fd_comp_update (fd g j) hlk b]
      exact hg j (Finset.mem_insert_of_mem hj) l (Finset.mem_insert_of_mem hl) hjl _
    have h1 := ih _ hgk
    have h2 : |∑ j ∈ S, (bern V p hp0 hp1).E (sdiff g j k)| ≤ ∑ j ∈ S, w j k := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
      have hjk : j ≠ k := fun h => hk (h ▸ hj)
      exact FiniteDesign.abs_E_le _ fun z =>
        hg j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_self k S) hjk z
    have hs : 0 ≤ shift p b ^ 2 := sq_nonneg _
    calc |taylorRem p hp0 hp1 b S (fun z => g (Function.update z k b))
            + shift p b ^ 2 * ∑ j ∈ S, (bern V p hp0 hp1).E (sdiff g j k)|
        ≤ |taylorRem p hp0 hp1 b S (fun z => g (Function.update z k b))|
            + shift p b ^ 2 * |∑ j ∈ S, (bern V p hp0 hp1).E (sdiff g j k)| := by
          refine (abs_add_le _ _).trans (le_of_eq ?_)
          rw [abs_mul, abs_of_nonneg hs]
      _ ≤ shift p b ^ 2 * pairBound w S + shift p b ^ 2 * ∑ j ∈ S, w j k := by
          gcongr
      _ = shift p b ^ 2 * (pairBound w S + ∑ j ∈ S, w j k) := by ring

end Taylor

/-! ### The unit-level DN estimator -/

section Unit

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- [Neighborhood interference](goal) (Assumption 1) for [a graph](hyp:G) and [potential
outcomes](hyp:y): unit `i`'s outcome depends only on the assignments of `i` and its neighbors. -/
def NbrInterference (G : Graph U) (y : U → (U → Bool) → ℝ) : Prop :=
  ∀ i (z z' : U → Bool), (∀ j, (j = i ∨ j ∈ G.N i) → z j = z' j) → y i z = y i z'

/-- The paper's [conditional outcome `fᵢᵇ`](goal): unit `i`'s outcome with its own treatment set
to [`b`](hyp:b), for [potential outcomes](hyp:y), as a function of the full assignment. -/
def condOut (y : U → (U → Bool) → ℝ) (i : U) (b : Bool) (z : U → Bool) : ℝ :=
  y i (Function.update z i b)

/-- The [Differences-in-Neighbors estimator](goal) in its credit-assignment form
(eq. DN-assignment-view) for [a graph](hyp:G), [treatment probability](hyp:p), [potential
outcomes](hyp:y) and [an assignment](hyp:z):
`(1/N) ∑ᵢ (ηᵢ + ξᵢ ∑_{j ∈ Nᵢ} ηⱼ) Yᵢ`. -/
noncomputable def dn (G : Graph U) (p : ℝ) (y : U → (U → Bool) → ℝ) (z : U → Bool) : ℝ :=
  (1 / (Fintype.card U : ℝ)) * ∑ i, dnWeight p i (G.N i) z * y i z

/-- The [DN estimator in its neighbor form](goal) (eq. DN-p-probability) for [a graph](hyp:G),
[treatment probability](hyp:p), [potential outcomes](hyp:y) and [an assignment](hyp:z):
`(1/N) ∑ᵢ ηᵢ (∑_{j ∈ Nᵢ} Yⱼ ξⱼ + Yᵢ)`. -/
noncomputable def dnNbr (G : Graph U) (p : ℝ) (y : U → (U → Bool) → ℝ) (z : U → Bool) : ℝ :=
  (1 / (Fintype.card U : ℝ)) * ∑ i, eta p (z i) * (∑ j ∈ G.N i, y j z * xi p (z j) + y i z)

/-- Summing over ordered neighbor pairs is symmetric. -/
lemma sum_nbr_swap (G : Graph U) (F : U → U → ℝ) :
    ∑ i, ∑ j ∈ G.N i, F i j = ∑ i, ∑ j ∈ G.N i, F j i := by
  rw [Finset.sum_comm' (t' := univ) (s' := fun j => G.N j)]
  intro i j
  simp only [Finset.mem_univ, true_and, and_true]
  exact G.symm i j

/-- **Credit-assignment identity.** The two forms of DN agree for every assignment. -/
theorem dn_eq_dnNbr (G : Graph U) (p : ℝ) (y : U → (U → Bool) → ℝ) (z : U → Bool) :
    dn G p y z = dnNbr G p y z := by
  unfold dn dnNbr dnWeight
  congr 1
  have h1 : ∑ i, (eta p (z i) + xi p (z i) * ∑ v ∈ G.N i, eta p (z v)) * y i z
      = ∑ i, eta p (z i) * y i z + ∑ i, ∑ j ∈ G.N i, xi p (z i) * eta p (z j) * y i z := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, add_mul, Finset.sum_mul]
  have h2 : ∑ i, eta p (z i) * (∑ j ∈ G.N i, y j z * xi p (z j) + y i z)
      = ∑ i, eta p (z i) * y i z + ∑ i, ∑ j ∈ G.N i, xi p (z j) * eta p (z i) * y j z := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_add, Finset.mul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h1, h2, sum_nbr_swap G (fun i j => xi p (z i) * eta p (z j) * y i z)]

/-- **`p = 1/2`.** DN is Causalean's HT estimator of the direct effect plus Hu, Li & Wager's
HT estimator of the AIE on the graph (eq. DN-equal-probability). -/
theorem dn_half_eq_ht_add_htAIE (G : Graph U) (y : U → (U → Bool) → ℝ) (z : U → Bool) :
    dn G (1 / 2) y z
      = Causalean.Experimentation.UnknownInterference.htEst (fun _ => 1 / 2) y z
        + htAIE (fun _ => 1 / 2) (fun i j => j ∈ G.N i) y z := by
  have hfil : ∀ i, (univ.erase i).filter (fun j => j ∈ G.N i) = G.N i := by
    intro i; ext j
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨fun hji => G.irrefl i (hji ▸ h), h⟩
  have hpair : ∀ i j, htPair (fun _ => (1 : ℝ) / 2) y i j z = eta (1 / 2) (z i) * y j z := by
    intro i j; unfold htPair eta; cases z i <;> simp <;> ring
  have hsum : ∀ i, Causalean.Experimentation.UnknownInterference.htSummand (fun _ => 1 / 2) y i z
      = eta (1 / 2) (z i) * y i z := by
    intro i
    unfold Causalean.Experimentation.UnknownInterference.htSummand eta
    cases z i <;> simp <;> ring
  unfold dn htAIE Causalean.Experimentation.UnknownInterference.htEst
  simp only [hfil, hpair, hsum, dnWeight, xi_half, one_mul]
  have h : ∑ i, (eta (1 / 2) (z i) + ∑ v ∈ G.N i, eta (1 / 2) (z v)) * y i z
      = ∑ i, eta (1 / 2) (z i) * y i z + ∑ i, ∑ j ∈ G.N i, eta (1 / 2) (z i) * y j z := by
    rw [sum_nbr_swap G (fun i j => eta (1 / 2) (z i) * y j z), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_mul, Finset.sum_mul]
  rw [h]; ring

omit [Fintype U] in
/-- Neighborhood interference implies Hu–Li–Wager's network condition (A.2) on the graph. -/
lemma respectsGraph_of_nbr (G : Graph U) (y : U → (U → Bool) → ℝ) (h : NbrInterference G y) :
    RespectsGraph (fun i j => j ∈ G.N i) y := by
  intro i j hij hE z
  unfold pairEffect
  rw [sub_eq_zero]
  refine h j _ _ fun u hu => ?_
  have hui : u ≠ i := by
    rintro rfl
    rcases hu with hu | hu
    · exact hij hu
    · exact hE ((G.symm _ _).mpr hu)
  rw [Function.update_of_ne hui, Function.update_of_ne hui]

/-- **DN at `p = 1/2` is unbiased for Hu–Li–Wager's average overall effect** (`τ_AOE = τ_INF`),
under neighborhood interference. -/
theorem dn_half_unbiased_aoe (G : Graph U) (y : U → (U → Bool) → ℝ) (h : NbrInterference G y) :
    (bern U (1 / 2) (by norm_num) (by norm_num)).E (dn G (1 / 2) y)
      = aoe (bern U (1 / 2) (by norm_num) (by norm_num)) y := by
  rw [FiniteDesign.E_congr _ (dn_half_eq_ht_add_htAIE G y), FiniteDesign.E_add, aoe_eq_ade_add_aie]
  have hp0' : ∀ _ : U, (1 / 2 : ℝ) ≠ 0 := fun _ => by norm_num
  have hp1' : ∀ _ : U, (1 : ℝ) - 1 / 2 ≠ 0 := fun _ => by norm_num
  rw [hlw_ht_ade_unbiased y _ _ _ hp0' hp1',
    E_htAIE_eq_aie_of_respectsGraph y _ _ _ hp0' hp1' _ (respectsGraph_of_nbr G y h)]

omit [DecidableEq U] in
/-- An average of terms each at most `K ≥ 0` is at most `K`. -/
lemma avg_le (t : U → ℝ) (K : ℝ) (hK : 0 ≤ K) (ht : ∀ i, t i ≤ K) :
    (1 / (Fintype.card U : ℝ)) * ∑ i, t i ≤ K := by
  rcases Nat.eq_zero_or_pos (Fintype.card U) with h0 | hpos
  · simp [h0, hK]
  · have hc : (0 : ℝ) < Fintype.card U := by exact_mod_cast hpos
    calc (1 / (Fintype.card U : ℝ)) * ∑ i, t i ≤ (1 / (Fintype.card U : ℝ)) * ∑ _i : U, K := by
          gcongr with i; exact ht i
      _ = K := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp

/-! #### The extremal outcome -/

/-- The [number of treated units in a block](goal) of [an assignment](hyp:z): `∑_{l ∈ S} zₗ`. -/
def cnt {V : Type*} (S : Finset V) (z : V → Bool) : ℝ := ∑ l ∈ S, if z l then (1 : ℝ) else 0

omit [Fintype U] in
lemma cnt_update2 (S : Finset U) {j k : U} (hj : j ∈ S) (hk : k ∈ S) (hjk : j ≠ k) (z : U → Bool)
    (x y : Bool) :
    cnt S (Function.update (Function.update z k y) j x)
      = (if x then 1 else 0) + (if y then 1 else 0) + cnt ((S.erase j).erase k) z := by
  unfold cnt
  rw [← Finset.add_sum_erase S _ hj, ← Finset.add_sum_erase (S.erase j) _
    (Finset.mem_erase.mpr ⟨hjk.symm, hk⟩)]
  have hrest : ∑ l ∈ (S.erase j).erase k,
      (if Function.update (Function.update z k y) j x l then (1 : ℝ) else 0)
      = ∑ l ∈ (S.erase j).erase k, if z l then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun l hl => ?_
    have hlk : l ≠ k := Finset.ne_of_mem_erase hl
    have hlj : l ≠ j := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)
    rw [Function.update_of_ne hlj, Function.update_of_ne hlk]
  rw [hrest, Function.update_self, Function.update_of_ne hjk.symm, Function.update_self]
  ring

/-- The [number of treated pairs among unit `i`'s neighbors](goal), `C(Tᵢ, 2)` with `Tᵢ` the
number of treated neighbors, for [a graph](hyp:G) and [an assignment](hyp:z). -/
noncomputable def pairCount (G : Graph U) (i : U) (z : U → Bool) : ℝ :=
  cnt (G.N i) z * (cnt (G.N i) z - 1) / 2

/-- The [extremal outcome](goal) `fᵢ¹ = ε C(Tᵢ, 2)`, `fᵢ⁰ = −ε C(Tᵢ, 2)` for [a graph](hyp:G)
and [a smoothness level](hyp:ε) (the Python mirror's `test_bias_bound_tight`, on any graph). -/
noncomputable def tightOutcome (G : Graph U) (ε : ℝ) (i : U) (z : U → Bool) : ℝ :=
  (if z i then ε else -ε) * pairCount G i z

omit [Fintype U] in
lemma tightOutcome_nbr (G : Graph U) (ε : ℝ) : NbrInterference G (tightOutcome G ε) := by
  intro i z z' hzz
  have hc : cnt (G.N i) z = cnt (G.N i) z' :=
    Finset.sum_congr rfl fun l hl => by rw [hzz l (Or.inr hl)]
  simp only [tightOutcome, pairCount, hc, hzz i (Or.inl rfl)]

omit [Fintype U] in
lemma sdiff_const_mul {V : Type*} [DecidableEq V] (c : ℝ) (g : (V → Bool) → ℝ) (j k : V)
    (z : V → Bool) : sdiff (fun w => c * g w) j k z = c * sdiff g j k z := by
  simp only [sdiff, fd]; ring

omit [Fintype U] in
lemma sdiff_tight (G : Graph U) (ε : ℝ) (i : U) (b : Bool) {j k : U} (hj : j ∈ G.N i)
    (hk : k ∈ G.N i) (hjk : j ≠ k) (z : U → Bool) :
    sdiff (condOut (tightOutcome G ε) i b) j k z = if b then ε else -ε := by
  have hfun : condOut (tightOutcome G ε) i b = fun w =>
    (if b then ε else -ε) * pairCount G i w := by
    funext w
    have hc : cnt (G.N i) (Function.update w i b) = cnt (G.N i) w :=
      Finset.sum_congr rfl fun l hl => by
        rw [Function.update_of_ne (show l ≠ i from fun e => G.irrefl i (e ▸ hl))]
    simp only [condOut, tightOutcome, pairCount, Function.update_self, hc]
  rw [hfun, sdiff_const_mul, sdiff_eq]
  simp only [pairCount, cnt_update2 (G.N i) hj hk hjk]
  simp
  ring

variable {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp0' : 0 < p) (hp1' : p < 1)
include hp0' hp1'

/-- **`E[DN]` is the first-order expansion of the ATE** (§3.3), for every outcome schedule:
`(1/N) ∑ᵢ (E f¹ᵢ − E f⁰ᵢ + ∑_{j ∈ Nᵢ} ((1 − p) E ∂ⱼf¹ᵢ + p E ∂ⱼf⁰ᵢ))`. -/
theorem E_dn (G : Graph U) (y : U → (U → Bool) → ℝ) :
    (bern U p hp0 hp1).E (dn G p y)
      = (1 / (Fintype.card U : ℝ)) * ∑ i, ((bern U p hp0 hp1).E (condOut y i true)
          - (bern U p hp0 hp1).E (condOut y i false)
          + ∑ j ∈ G.N i, ((1 - p) * (bern U p hp0 hp1).E (fd (condOut y i true) j)
            + p * (bern U p hp0 hp1).E (fd (condOut y i false) j))) := by
  unfold dn
  rw [FiniteDesign.E_const_mul, FiniteDesign.E_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  exact E_dnWeight_mul hp0 hp1 hp0' hp1' i (G.N i) (G.irrefl i) (y i)

omit hp0' hp1' in
/-- `E[∂ⱼ g] = margEffect g j`, the upstream difference `E[g | zⱼ = 1] − E[g | zⱼ = 0]` of the
Bernoulli polynomial at `w = p`. That it is the partial derivative of `F(w) = E_w[g]` is an
upstream fact about `margEffect`, not part of this statement. -/
lemma E_fd_eq_margEffect (g : (U → Bool) → ℝ) (j : U) :
    (bern U p hp0 hp1).E (fd g j) = margEffect (fun _ => p) g j := by
  rw [margEffect_eq_E (fun _ : U => p) (fun _ => hp0) (fun _ => hp1)]
  rfl

omit hp0' hp1' in
lemma E_condOut_setOn (G : Graph U) (y : U → (U → Bool) → ℝ) (h : NbrInterference G y) (i : U)
    (b : Bool) :
    (bern U p hp0 hp1).E (fun z => condOut y i b (setOn (G.N i) b z)) = y i (fun _ => b) := by
  have : ∀ z, condOut y i b (setOn (G.N i) b z) = y i (fun _ => b) := by
    intro z
    refine h i _ _ fun j hj => ?_
    rcases hj with rfl | hj
    · simp
    · have hji : j ≠ i := fun e => G.irrefl i (e ▸ hj)
      simp [Function.update_of_ne hji, setOn, hj]
  rw [FiniteDesign.E_congr _ this, FiniteDesign.E_const]

/-- **Exact bias of DN.** Under neighborhood interference, `ATE − E[DN]` is the average of the
second-order remainders of the expansions of `f¹ᵢ` toward global treatment and `f⁰ᵢ` toward
global control. -/
theorem dn_bias_eq (G : Graph U) (y : U → (U → Bool) → ℝ) (h : NbrInterference G y) :
    gate y - (bern U p hp0 hp1).E (dn G p y)
      = (1 / (Fintype.card U : ℝ)) * ∑ i, (taylorRem p hp0 hp1 true (G.N i) (condOut y i true)
          - taylorRem p hp0 hp1 false (G.N i) (condOut y i false)) := by
  rw [E_dn hp0 hp1 hp0' hp1', gate, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold taylorRem
  rw [E_condOut_setOn hp0 hp1 G y h i true, E_condOut_setOn hp0 hp1 G y h i false,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  simp only [shift, if_true, Bool.false_eq_true, if_false]
  ring

omit hp0' hp1' in
lemma shift_sq_add : shift p true ^ 2 + shift p false ^ 2 = (1 - p) ^ 2 + p ^ 2 := by
  simp [shift]

/-- **Theorem 1, sharpened.** Under neighborhood interference, if both conditional outcomes of
unit `i` have second differences at most `εᵢ` on distinct neighbor pairs, then
`|ATE − E[DN]| ≤ (1/N) ∑ᵢ ((1 − p)² + p²) C(dᵢ, 2) εᵢ`. -/
theorem dn_bias_le (G : Graph U) (y : U → (U → Bool) → ℝ) (h : NbrInterference G y)
    (ε : U → ℝ) (hε : ∀ i b, ∀ j ∈ G.N i, ∀ k ∈ G.N i, j ≠ k → ∀ z,
      |sdiff (condOut y i b) j k z| ≤ ε i) :
    |gate y - (bern U p hp0 hp1).E (dn G p y)|
      ≤ (1 / (Fintype.card U : ℝ)) * ∑ i, ((1 - p) ^ 2 + p ^ 2)
          * (((G.N i).card : ℝ) * (((G.N i).card : ℝ) - 1) / 2 * ε i) := by
  rw [dn_bias_eq hp0 hp1 hp0' hp1' G y h, abs_mul, abs_of_nonneg (by positivity)]
  gcongr
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have h1 := abs_taylorRem_le hp0 hp1 true (fun _ _ => ε i) (fun _ _ => rfl) (G.N i)
    (condOut y i true) (fun j hj k hk hjk z => hε i true j hj k hk hjk z)
  have h0 := abs_taylorRem_le hp0 hp1 false (fun _ _ => ε i) (fun _ _ => rfl) (G.N i)
    (condOut y i false) (fun j hj k hk hjk z => hε i false j hj k hk hjk z)
  rw [pairBound_const] at h1 h0
  calc |taylorRem p hp0 hp1 true (G.N i) (condOut y i true)
          - taylorRem p hp0 hp1 false (G.N i) (condOut y i false)|
      ≤ |taylorRem p hp0 hp1 true (G.N i) (condOut y i true)|
          + |taylorRem p hp0 hp1 false (G.N i) (condOut y i false)| := abs_sub _ _
    _ ≤ _ := add_le_add h1 h0
    _ = _ := by rw [← add_mul, shift_sq_add]

/-- **Theorem 1 as printed.** With maximum degree `d` and a common smoothness constant `ε ≥ 0`,
`|ATE − E[DN]| ≤ d² ε`. -/
theorem dn_bias_le_d_sq (G : Graph U) (y : U → (U → Bool) → ℝ) (h : NbrInterference G y)
    (d : ℕ) (hd : ∀ i, (G.N i).card ≤ d) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε : ∀ i b, ∀ j ∈ G.N i, ∀ k ∈ G.N i, j ≠ k → ∀ z, |sdiff (condOut y i b) j k z| ≤ ε) :
    |gate y - (bern U p hp0 hp1).E (dn G p y)| ≤ (d : ℝ) ^ 2 * ε := by
  refine (dn_bias_le hp0 hp1 hp0' hp1' G y h (fun _ => ε) hε).trans
    (avg_le _ _ (by positivity) fun i => ?_)
  have hc : ((G.N i).card : ℝ) ≤ d := by exact_mod_cast hd i
  have hc0 : (0 : ℝ) ≤ (G.N i).card := Nat.cast_nonneg _
  have hpq : (1 - p) ^ 2 + p ^ 2 ≤ 1 := by nlinarith
  have hpq0 : 0 ≤ (1 - p) ^ 2 + p ^ 2 := by positivity
  have hcc : ((G.N i).card : ℝ) * (((G.N i).card : ℝ) - 1) / 2 ≤ (d : ℝ) ^ 2 := by nlinarith
  have hcc0 : 0 ≤ ((G.N i).card : ℝ) * (((G.N i).card : ℝ) - 1) / 2 := by
    rcases Nat.eq_zero_or_pos (G.N i).card with h0 | h0
    · simp [h0]
    · have : (1 : ℝ) ≤ (G.N i).card := by exact_mod_cast h0
      nlinarith
  calc ((1 - p) ^ 2 + p ^ 2) * (((G.N i).card : ℝ) * (((G.N i).card : ℝ) - 1) / 2 * ε)
      ≤ 1 * ((d : ℝ) ^ 2 * ε) := by
        apply mul_le_mul hpq _ (by positivity) zero_le_one
        exact mul_le_mul_of_nonneg_right hcc hε0
    _ = (d : ℝ) ^ 2 * ε := one_mul _

/-- **The bound of `dn_bias_le` is attained.** For the extremal outcome on any graph (which
satisfies neighborhood interference with `|Δⱼₖ fᵢᵇ| = ε` on every neighbor pair),
`ATE − E[DN] = (1/N) ∑ᵢ ((1 − p)² + p²) C(dᵢ, 2) ε` exactly. -/
theorem dn_bias_tight (G : Graph U) (ε : ℝ) :
    gate (tightOutcome G ε) - (bern U p hp0 hp1).E (dn G p (tightOutcome G ε))
      = (1 / (Fintype.card U : ℝ)) * ∑ i, ((1 - p) ^ 2 + p ^ 2)
          * (((G.N i).card : ℝ) * (((G.N i).card : ℝ) - 1) / 2 * ε) := by
  rw [dn_bias_eq hp0 hp1 hp0' hp1' G _ (tightOutcome_nbr G ε)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [taylorRem_eq_of_sdiff_const hp0 hp1 true (fun _ _ => ε) (fun _ _ => rfl) (G.N i) _
      (fun j hj k hk hjk z => by rw [sdiff_tight G ε i true hj hk hjk]; rfl),
    taylorRem_eq_of_sdiff_const hp0 hp1 false (fun _ _ => -ε) (fun _ _ => rfl) (G.N i) _
      (fun j hj k hk hjk z => by rw [sdiff_tight G ε i false hj hk hjk]; rfl),
    pairBound_const, pairBound_const]
  simp only [shift, if_true, Bool.false_eq_true, if_false]
  ring

end Unit

/-! ### The block lemma -/

section Block

variable {V : Type*} [DecidableEq V]

/-- The [second difference of a function between two blocks](goal): [block `A`](hyp:A) and
[block `B`](hyp:B) are each set to all-treated or all-control, starting from [an
assignment](hyp:z), for [a function of the assignment](hyp:h). -/
def blockDiff (h : (V → Bool) → ℝ) (A B : Finset V) (z : V → Bool) : ℝ :=
  h (setOn A true (setOn B true z)) - h (setOn A false (setOn B true z))
    - h (setOn A true (setOn B false z)) + h (setOn A false (setOn B false z))

lemma setOn_comm {A B : Finset V} (hAB : Disjoint A B) (x y : Bool) (z : V → Bool) :
    setOn A x (setOn B y z) = setOn B y (setOn A x z) := by
  funext u
  have hd : u ∈ A → u ∉ B := fun hu => Finset.disjoint_left.mp hAB hu
  by_cases hA : u ∈ A <;> by_cases hB : u ∈ B <;> simp_all [setOn]

lemma blockDiff_comm (h : (V → Bool) → ℝ) {A B : Finset V} (hAB : Disjoint A B) (z : V → Bool) :
    blockDiff h A B z = blockDiff h B A z := by
  unfold blockDiff
  simp only [setOn_comm hAB]
  ring

lemma blockDiff_empty (h : (V → Bool) → ℝ) (B : Finset V) (z : V → Bool) :
    blockDiff h ∅ B z = 0 := by
  simp [blockDiff, setOn_empty]

lemma blockDiff_singleton (h : (V → Bool) → ℝ) (j k : V) (z : V → Bool) :
    blockDiff h {j} {k} z = sdiff h j k z := by
  rw [blockDiff, sdiff_eq]
  simp only [setOn_singleton]

lemma blockDiff_insert (h : (V → Bool) → ℝ) {a : V} {A B : Finset V} (ha : a ∉ A) (haB : a ∉ B)
    (hAB : Disjoint A B) (z : V → Bool) :
    blockDiff h (insert a A) B z
      = blockDiff h {a} B (setOn A true z) + blockDiff h A B (setOn {a} false z) := by
  have hd : ∀ u, u ∈ A → u ∉ B := fun u hu => Finset.disjoint_left.mp hAB hu
  have e1 : ∀ y, setOn (insert a A) true (setOn B y z)
    = setOn {a} true (setOn B y (setOn A true z)) := by
    intro y; funext u
    by_cases hu : u = a
    · subst hu; simp [setOn]
    · by_cases hA : u ∈ A <;> by_cases hB : u ∈ B <;> simp_all [setOn]
  have e2 : ∀ y, setOn (insert a A) false (setOn B y z)
      = setOn A false (setOn B y (setOn {a} false z)) := by
    intro y; funext u
    by_cases hu : u = a
    · subst hu; simp [setOn, ha, haB]
    · by_cases hA : u ∈ A <;> by_cases hB : u ∈ B <;> simp_all [setOn]
  have e3 : ∀ y, setOn {a} false (setOn B y (setOn A true z))
      = setOn A true (setOn B y (setOn {a} false z)) := by
    intro y; funext u
    by_cases hu : u = a
    · subst hu; simp [setOn, ha, haB]
    · by_cases hA : u ∈ A <;> by_cases hB : u ∈ B <;> simp_all [setOn]
  unfold blockDiff
  rw [e1, e1, e2, e2, e3, e3]
  ring

lemma abs_blockDiff_le_aux (h : (V → Bool) → ℝ) (B : Finset V) (K : V → ℝ) :
    ∀ A : Finset V, Disjoint A B → (∀ a ∈ A, ∀ z, |blockDiff h {a} B z| ≤ K a) →
      ∀ z, |blockDiff h A B z| ≤ ∑ a ∈ A, K a := by
  intro A
  induction A using Finset.induction_on with
  | empty => intro _ _ z; simp [blockDiff_empty]
  | insert a A ha ih =>
    intro hAB hK z
    have haB : a ∉ B := Finset.disjoint_left.mp hAB (Finset.mem_insert_self a A)
    have hAB' : Disjoint A B := Finset.disjoint_of_subset_left (Finset.subset_insert a A) hAB
    rw [blockDiff_insert h ha haB hAB' z, Finset.sum_insert ha]
    refine (abs_add_le _ _).trans (add_le_add (hK a (Finset.mem_insert_self a A) _) ?_)
    exact ih hAB' (fun b hb => hK b (Finset.mem_insert_of_mem hb)) _

/-- **The block lemma** (appendix lemma, with weights). If `|Δⱼₖ h| ≤ w j k` for `j ∈ A`,
`k ∈ B`, then the second difference between the disjoint blocks `A` and `B` is at most
`∑_{j ∈ A} ∑_{k ∈ B} w j k`; with a constant weight this is the paper's `mn·Lδ²`. -/
theorem abs_blockDiff_le (h : (V → Bool) → ℝ) (A B : Finset V) (hAB : Disjoint A B)
    (w : V → V → ℝ) (hw : ∀ j ∈ A, ∀ k ∈ B, ∀ z, |sdiff h j k z| ≤ w j k) (z : V → Bool) :
    |blockDiff h A B z| ≤ ∑ j ∈ A, ∑ k ∈ B, w j k := by
  refine abs_blockDiff_le_aux h B (fun j => ∑ k ∈ B, w j k) A hAB (fun a ha z => ?_) z
  have haB : a ∉ B := Finset.disjoint_left.mp hAB ha
  have hdis : Disjoint ({a} : Finset V) B := Finset.disjoint_singleton_left.mpr haB
  rw [blockDiff_comm h hdis]
  refine abs_blockDiff_le_aux h {a} (fun k => w a k) B hdis.symm (fun k hk z => ?_) z
  have hdis' : Disjoint ({k} : Finset V) {a} :=
    Finset.disjoint_singleton.mpr fun e => haB (e ▸ hk)
  rw [blockDiff_comm h hdis', blockDiff_singleton]
  exact hw a ha k hk z

/-- The block lemma with a constant weight: `|ΔA,B h| ≤ |A||B| ε`. -/
theorem abs_blockDiff_le_const (h : (V → Bool) → ℝ) (A B : Finset V) (hAB : Disjoint A B)
    (ε : ℝ) (hw : ∀ j ∈ A, ∀ k ∈ B, ∀ z, |sdiff h j k z| ≤ ε) (z : V → Bool) :
    |blockDiff h A B z| ≤ (A.card : ℝ) * B.card * ε := by
  refine (abs_blockDiff_le h A B hAB (fun _ _ => ε) hw z).trans (le_of_eq ?_)
  simp only [Finset.sum_const, nsmul_eq_mul]; ring

end Block

/-! ### DN with cluster randomization -/

section Cluster

variable {U C : Type*} [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C]

/-- The [units of a cluster](goal) `c` under [a clustering](hyp:clus). -/
def clusterBlock (clus : U → C) (c : C) : Finset U := univ.filter fun u => clus u = c

/-- The [cluster neighbors of unit `i`](goal) as in the paper's appendix: clusters other than
`i`'s own that contain a neighbor of `i`, for [a graph](hyp:G) and [a clustering](hyp:clus). -/
def nbrClusters (G : Graph U) (clus : U → C) (i : U) : Finset C :=
  ((G.N i).image clus).erase (clus i)

/-- The [cluster neighbors of unit `i`](goal) as defined in the paper's main text (§4): every
cluster containing a neighbor of `i`, including `i`'s own, for [a graph](hyp:G) and [a
clustering](hyp:clus). -/
def nbrClustersMain (G : Graph U) (clus : U → C) (i : U) : Finset C := (G.N i).image clus

/-- The [unit assignment induced by a cluster assignment](goal) [`Z`](hyp:Z) under [a
clustering](hyp:clus). -/
def lift (clus : U → C) (Z : C → Bool) : U → Bool := fun u => Z (clus u)

/-- The [cluster-level DN estimator](goal) (eq. DN-clustering) for [a
clustering](hyp:clus), [treatment probability](hyp:p), [potential outcomes](hyp:y), [a choice
of cluster-neighbor sets](hyp:NC) and [a cluster assignment](hyp:Z). -/
noncomputable def dnCluster (clus : U → C) (p : ℝ) (y : U → (U → Bool) → ℝ)
    (NC : U → Finset C) (Z : C → Bool) : ℝ :=
  (1 / (Fintype.card U : ℝ)) * ∑ i, dnWeight p (clus i) (NC i) Z * y i (lift clus Z)

/-- The [cluster-level conditional outcome](goal) of unit `i`: its outcome with its own cluster
set to [`b`](hyp:b), as a function of [the cluster assignment](hyp:Z). -/
def clusOut (clus : U → C) (y : U → (U → Bool) → ℝ) (i : U) (b : Bool) (Z : C → Bool) : ℝ :=
  y i (lift clus (Function.update Z (clus i) b))

/-- The [number of unit `i`'s neighbors in cluster `c`](goal) (`|C_c ∩ Nᵢ|`) for [a
graph](hyp:G) and [a clustering](hyp:clus). -/
def nbrMass (G : Graph U) (clus : U → C) (i : U) (c : C) : ℝ :=
  ((G.N i).filter fun j => clus j = c).card

omit [Fintype U] [Fintype C] in
lemma own_not_mem_nbrClusters (G : Graph U) (clus : U → C) (i : U) :
    clus i ∉ nbrClusters G clus i := Finset.notMem_erase _ _

omit [Fintype U] [Fintype C] in
/-- The neighbor masses over the appendix's cluster neighbors add up to the cut degree
`dᵢ − dᵢᶜ` (`Graph.cut`). -/
lemma sum_nbrMass (G : Graph U) (clus : U → C) (i : U) :
    ∑ c ∈ nbrClusters G clus i, nbrMass G clus i c = G.cut clus i := by
  unfold Graph.cut nbrMass
  rw [Finset.card_eq_sum_card_image clus, Nat.cast_sum]
  have himg : ((G.N i).filter fun j => clus j ≠ clus i).image clus = nbrClusters G clus i := by
    ext c
    simp only [nbrClusters, Finset.mem_image, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨j, ⟨hj, hne⟩, rfl⟩; exact ⟨hne, j, hj, rfl⟩
    · rintro ⟨hne, j, hj, rfl⟩; exact ⟨j, ⟨hj, hne⟩, rfl⟩
  rw [himg]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hne : c ≠ clus i := Finset.ne_of_mem_erase hc
  congr 2
  ext j
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hj, rfl⟩; exact ⟨⟨hj, hne⟩, rfl⟩
  · rintro ⟨⟨hj, _⟩, h⟩; exact ⟨hj, h⟩

omit [Fintype U] [Fintype C] in
/-- Outside `i`'s closed neighborhood, `i`'s outcome has no first difference, so no second
difference either. -/
lemma sdiff_eq_zero_of_not_nbr (G : Graph U) (y : U → (U → Bool) → ℝ) (hy : NbrInterference G y)
    (i : U) {j : U} (hji : j ≠ i) (hj : j ∉ G.N i) (k : U) (z : U → Bool) :
    sdiff (y i) j k z = 0 := by
  have hfd : ∀ w, fd (y i) j w = 0 := by
    intro w
    unfold fd
    rw [sub_eq_zero]
    refine hy i _ _ fun u hu => ?_
    have hu' : u ≠ j := by
      rintro rfl
      rcases hu with hu | hu
      · exact hji hu
      · exact hj hu
    rw [Function.update_of_ne hu', Function.update_of_ne hu']
  show fd (y i) j (Function.update z k true) - fd (y i) j (Function.update z k false) = 0
  rw [hfd, hfd, sub_self]

omit [Fintype U] [Fintype C] in
/-- Away from unit `i`, `Δⱼₖ yᵢ` is a second difference of a conditional outcome. -/
lemma sdiff_eq_sdiff_condOut (y : U → (U → Bool) → ℝ) (i : U) {j k : U} (hj : j ≠ i)
    (hk : k ≠ i) (z : U → Bool) : sdiff (y i) j k z = sdiff (condOut y i (z i)) j k z := by
  have h : ∀ x w : Bool, condOut y i (z i) (Function.update (Function.update z k w) j x)
      = y i (Function.update (Function.update z k w) j x) := by
    intro x w
    unfold condOut
    have : z i = (Function.update (Function.update z k w) j x) i := by
      rw [Function.update_of_ne hj.symm, Function.update_of_ne hk.symm]
    rw [this, Function.update_eq_self]
  rw [sdiff_eq, sdiff_eq, h, h, h, h]

omit [Fintype C] in
lemma lift_update3 (clus : U → C) (Z : C → Bool) {c d e : C} (hcd : c ≠ d) (hce : c ≠ e)
    (hde : d ≠ e) (x y b : Bool) :
    lift clus (Function.update (Function.update (Function.update Z d y) c x) e b)
      = setOn (clusterBlock clus c) x (setOn (clusterBlock clus d) y
          (lift clus (Function.update Z e b))) := by
  funext u
  simp only [lift, setOn, clusterBlock, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hc : clus u = c
  · rw [hc]; simp [hce]
  · by_cases hd : clus u = d
    · rw [hd]; simp [hde, hcd.symm]
    · by_cases he : clus u = e
      · rw [he]; simp [hce.symm, hde.symm]
      · simp [hc, hd, he]

omit [Fintype C] in
/-- **Cluster second differences** (the appendix's key step). For distinct clusters `c, d`
other than `i`'s own, `|Δ_cd fᵢ^{C,b}| ≤ mᵢ(c) mᵢ(d) εᵢ`, with `mᵢ(c)` the number of `i`'s
neighbors in `c`. -/
theorem abs_sdiff_clusOut_le (G : Graph U) (clus : U → C) (y : U → (U → Bool) → ℝ)
    (hy : NbrInterference G y) (i : U) (εi : ℝ)
    (hε : ∀ b, ∀ j ∈ G.N i, ∀ k ∈ G.N i, j ≠ k → ∀ z, |sdiff (condOut y i b) j k z| ≤ εi)
    (b : Bool) {c d : C} (hcd : c ≠ d) (hc : c ≠ clus i) (hd : d ≠ clus i) (Z : C → Bool) :
    |sdiff (clusOut clus y i b) c d Z| ≤ nbrMass G clus i c * nbrMass G clus i d * εi := by
  have hrw : sdiff (clusOut clus y i b) c d Z = blockDiff (y i) (clusterBlock clus c)
      (clusterBlock clus d) (lift clus (Function.update Z (clus i) b)) := by
    rw [sdiff_eq, blockDiff]
    simp only [clusOut, lift_update3 clus Z hcd hc hd]
  have hdis : Disjoint (clusterBlock clus c) (clusterBlock clus d) := by
    rw [Finset.disjoint_left]
    intro u hu hu'
    simp only [clusterBlock, Finset.mem_filter, Finset.mem_univ, true_and] at hu hu'
    exact hcd (hu ▸ hu')
  rw [hrw]
  refine (abs_blockDiff_le (y i) _ _ hdis
    (fun j k => if j ∈ G.N i ∧ k ∈ G.N i then εi else 0) ?_ _).trans (le_of_eq ?_)
  · intro j hj k hk z
    simp only [clusterBlock, Finset.mem_filter, Finset.mem_univ, true_and] at hj hk
    have hji : j ≠ i := fun e => hc (e ▸ hj.symm)
    have hki : k ≠ i := fun e => hd (e ▸ hk.symm)
    have hjk : j ≠ k := fun e => hcd (hj.symm.trans (e ▸ hk))
    by_cases hjN : j ∈ G.N i
    · by_cases hkN : k ∈ G.N i
      · rw [if_pos ⟨hjN, hkN⟩, sdiff_eq_sdiff_condOut y i hji hki]
        exact hε (z i) j hjN k hkN hjk z
      · rw [if_neg (fun h => hkN h.2), sdiff_comm, sdiff_eq_zero_of_not_nbr G y hy i hki hkN]
        simp
    · rw [if_neg (fun h => hjN h.1), sdiff_eq_zero_of_not_nbr G y hy i hji hjN]
      simp
  · have hcount : ∀ e : C, ∑ j ∈ clusterBlock clus e, (if j ∈ G.N i then (1 : ℝ) else 0)
        = nbrMass G clus i e := by
      intro e
      rw [Finset.sum_boole, nbrMass]
      congr 2
      ext j
      simp only [clusterBlock, Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_comm
    rw [← hcount c, ← hcount d, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hjN : j ∈ G.N i <;> by_cases hkN : k ∈ G.N i <;> simp [hjN, hkN]

variable {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp0' : 0 < p) (hp1' : p < 1)
include hp0' hp1'

omit [DecidableEq U] in
/-- **`E[DN-Cluster]`** is the first-order expansion at the cluster level, for any choice of
cluster neighbors that excludes each unit's own cluster and any outcome schedule. -/
theorem E_dnCluster (clus : U → C) (y : U → (U → Bool) → ℝ) (NC : U → Finset C)
    (hNC : ∀ i, clus i ∉ NC i) :
    (bern C p hp0 hp1).E (dnCluster clus p y NC)
      = (1 / (Fintype.card U : ℝ)) * ∑ i, ((bern C p hp0 hp1).E (clusOut clus y i true)
          - (bern C p hp0 hp1).E (clusOut clus y i false)
          + ∑ c ∈ NC i, ((1 - p) * (bern C p hp0 hp1).E (fd (clusOut clus y i true) c)
            + p * (bern C p hp0 hp1).E (fd (clusOut clus y i false) c))) := by
  unfold dnCluster
  rw [FiniteDesign.E_const_mul, FiniteDesign.E_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  exact E_dnWeight_mul hp0 hp1 hp0' hp1' (clus i) (NC i) (hNC i) (fun Z => y i (lift clus Z))

/-- **Exact bias of DN-Cluster** (appendix cluster neighbors), under neighborhood interference. -/
theorem dnCluster_bias_eq (G : Graph U) (clus : U → C) (y : U → (U → Bool) → ℝ)
    (hy : NbrInterference G y) :
    gate y - (bern C p hp0 hp1).E (dnCluster clus p y (nbrClusters G clus))
      = (1 / (Fintype.card U : ℝ)) * ∑ i,
          (taylorRem p hp0 hp1 true (nbrClusters G clus i) (clusOut clus y i true)
            - taylorRem p hp0 hp1 false (nbrClusters G clus i) (clusOut clus y i false)) := by
  have hset : ∀ i b, (bern C p hp0 hp1).E
      (fun Z => clusOut clus y i b (setOn (nbrClusters G clus i) b Z)) = y i (fun _ => b) := by
    intro i b
    have : ∀ Z, clusOut clus y i b (setOn (nbrClusters G clus i) b Z) = y i (fun _ => b) := by
      intro Z
      refine hy i _ _ fun j hj => ?_
      simp only [lift]
      by_cases hc : clus j = clus i
      · rw [hc]; simp
      · rw [Function.update_of_ne hc]
        have hmem : clus j ∈ nbrClusters G clus i := by
          rcases hj with rfl | hj
          · exact absurd rfl hc
          · exact Finset.mem_erase.mpr ⟨hc, Finset.mem_image_of_mem clus hj⟩
        simp [setOn, hmem]
    rw [FiniteDesign.E_congr _ this, FiniteDesign.E_const]
  rw [E_dnCluster hp0 hp1 hp0' hp1' clus y _ (own_not_mem_nbrClusters G clus), gate, ← mul_sub,
    ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold taylorRem
  rw [hset i true, hset i false, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  simp only [shift, if_true, Bool.false_eq_true, if_false]
  ring

/-- **Theorem `thm:dn-cluster-bias`, sharpened.** With the appendix's cluster neighbors, under
neighborhood interference and per-unit smoothness `εᵢ`,
`|ATE − E[DN-Cluster]| ≤ (1/N) ∑ᵢ ((1 − p)² + p²) ∑_{c < c'} mᵢ(c) mᵢ(c') εᵢ`. -/
theorem dnCluster_bias_le (G : Graph U) (clus : U → C) (y : U → (U → Bool) → ℝ)
    (hy : NbrInterference G y) (ε : U → ℝ)
    (hε : ∀ i b, ∀ j ∈ G.N i, ∀ k ∈ G.N i, j ≠ k → ∀ z, |sdiff (condOut y i b) j k z| ≤ ε i) :
    |gate y - (bern C p hp0 hp1).E (dnCluster clus p y (nbrClusters G clus))|
      ≤ (1 / (Fintype.card U : ℝ)) * ∑ i, ((1 - p) ^ 2 + p ^ 2)
          * pairBound (fun c d => nbrMass G clus i c * nbrMass G clus i d * ε i)
            (nbrClusters G clus i) := by
  rw [dnCluster_bias_eq hp0 hp1 hp0' hp1' G clus y hy, abs_mul, abs_of_nonneg (by positivity)]
  gcongr
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hsym : ∀ c d, nbrMass G clus i c * nbrMass G clus i d * ε i
      = nbrMass G clus i d * nbrMass G clus i c * ε i := fun c d => by ring
  have hb : ∀ b, ∀ c ∈ nbrClusters G clus i, ∀ d ∈ nbrClusters G clus i, c ≠ d → ∀ Z,
      |sdiff (clusOut clus y i b) c d Z| ≤ nbrMass G clus i c * nbrMass G clus i d * ε i :=
    fun b c hc d hd hcd Z => abs_sdiff_clusOut_le G clus y hy i (ε i) (hε i) b hcd
      (Finset.ne_of_mem_erase hc) (Finset.ne_of_mem_erase hd) Z
  have h1 := abs_taylorRem_le hp0 hp1 true _ hsym _ _ (hb true)
  have h0 := abs_taylorRem_le hp0 hp1 false _ hsym _ _ (hb false)
  calc _ ≤ _ := abs_sub _ _
    _ ≤ _ := add_le_add h1 h0
    _ = _ := by rw [← add_mul, shift_sq_add]

/-- **Theorem `thm:dn-cluster-bias` in the paper's form.** With `εᵢ ≥ 0`,
`|ATE − E[DN-Cluster]| ≤ (1/N) ∑ᵢ (dᵢ − dᵢᶜ)² εᵢ`, where `dᵢ − dᵢᶜ = Graph.cut clus i` is the
number of `i`'s neighbors outside its cluster. -/
theorem dnCluster_bias_le_cut_sq (G : Graph U) (clus : U → C) (y : U → (U → Bool) → ℝ)
    (hy : NbrInterference G y) (ε : U → ℝ) (hε0 : ∀ i, 0 ≤ ε i)
    (hε : ∀ i b, ∀ j ∈ G.N i, ∀ k ∈ G.N i, j ≠ k → ∀ z, |sdiff (condOut y i b) j k z| ≤ ε i) :
    |gate y - (bern C p hp0 hp1).E (dnCluster clus p y (nbrClusters G clus))|
      ≤ (1 / (Fintype.card U : ℝ)) * ∑ i, ((G.cut clus i : ℝ) ^ 2 * ε i) := by
  refine (dnCluster_bias_le hp0 hp1 hp0' hp1' G clus y hy ε hε).trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity))
  have hpb := pairBound_prod_le (nbrMass G clus i) (fun c => Nat.cast_nonneg _) (ε i) (hε0 i)
    (nbrClusters G clus i)
  rw [sum_nbrMass] at hpb
  have hpq : (1 - p) ^ 2 + p ^ 2 ≤ 1 := by nlinarith
  have hpq0 : 0 ≤ (1 - p) ^ 2 + p ^ 2 := by positivity
  have hpb0 : 0 ≤ pairBound (fun c d => nbrMass G clus i c * nbrMass G clus i d * ε i)
      (nbrClusters G clus i) := by
    unfold pairBound
    refine div_nonneg (Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun d _ => ?_) zero_le_two
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hε0 i)
  have hsq : 0 ≤ (G.cut clus i : ℝ) ^ 2 * ε i := mul_nonneg (sq_nonneg _) (hε0 i)
  calc ((1 - p) ^ 2 + p ^ 2) * pairBound _ (nbrClusters G clus i)
      ≤ 1 * ((G.cut clus i : ℝ) ^ 2 * ε i / 2) := mul_le_mul hpq hpb hpb0 zero_le_one
    _ ≤ (G.cut clus i : ℝ) ^ 2 * ε i := by linarith

end Cluster

/-! #### The main-text definition of `N_i^C` is biased -/

/-- The [two-unit graph](goal) with one edge. -/
def edge2 : Graph (Fin 2) where
  N i := univ.erase i
  symm i j := by simp [ne_comm]
  irrefl i := by simp

/-- The [no-interference outcome](goal) `yᵢ = zᵢ`. -/
def ownOutcome {U : Type*} (i : U) (z : U → Bool) : ℝ := if z i then 1 else 0

/-- **The main text's `N_i^C` gives a biased DN-Cluster.** Two adjacent units in one cluster,
`yᵢ = zᵢ` (no interference, so every `εᵢ = 0`): with the main-text cluster neighbors (which
include the own cluster) `E[DN-Cluster] = 1/p`, while the ATE is `1`; with the appendix's
definition `E[DN-Cluster] = 1`. -/
theorem dnCluster_mainText_bias {p : ℝ} (hp0' : 0 < p) (hp1' : p < 1) :
    (bern Unit p hp0'.le hp1'.le).E
        (dnCluster (fun _ : Fin 2 => ()) p ownOutcome (nbrClustersMain edge2 (fun _ => ()))) = 1 / p
      ∧ (bern Unit p hp0'.le hp1'.le).E
        (dnCluster (fun _ : Fin 2 => ()) p ownOutcome (nbrClusters edge2 (fun _ => ()))) = 1
      ∧ gate (ownOutcome (U := Fin 2)) = 1 := by
  have hq : (1 - p) ≠ 0 := by linarith
  have hp : p ≠ 0 := hp0'.ne'
  have himg : ∀ i : Fin 2, nbrClustersMain edge2 (fun _ => ()) i = {()} := by
    intro i; fin_cases i <;> decide
  have himg' : ∀ i : Fin 2, nbrClusters edge2 (fun _ => ()) i = ∅ := by
    intro i; fin_cases i <;> decide
  refine ⟨?_, ?_, ?_⟩
  · have hpt : ∀ Z : Unit → Bool, dnCluster (fun _ : Fin 2 => ()) p ownOutcome
        (nbrClustersMain edge2 (fun _ => ())) Z
        = (if Z () then 1 / p ^ 2 else 0) * 1 := by
      intro Z
      simp only [dnCluster, himg, dnWeight, Finset.sum_singleton, ownOutcome, lift, eta, xi,
        Fintype.card_fin, Fin.sum_univ_two]
      rcases Bool.eq_false_or_eq_true (Z ()) with h | h
      · simp [h]; field_simp; ring
      · simp [h]
    rw [FiniteDesign.E_congr _ hpt, E_bool_mul]
    simp; field_simp
  · have hpt : ∀ Z : Unit → Bool, dnCluster (fun _ : Fin 2 => ()) p ownOutcome
        (nbrClusters edge2 (fun _ => ())) Z = (if Z () then 1 / p else 0) * 1 := by
      intro Z
      simp only [dnCluster, himg', dnWeight, Finset.sum_empty, ownOutcome, lift, eta,
        Fintype.card_fin, Fin.sum_univ_two]
      rcases Bool.eq_false_or_eq_true (Z ()) with h | h
      · simp [h]; ring
      · simp [h]
    rw [FiniteDesign.E_congr _ hpt, E_bool_mul]
    simp; field_simp
  · simp [gate, ownOutcome]

/-! ### Horvitz–Thompson -/

section HT

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The [inverse-propensity indicator](goal) `1{x = b}/P(x = b)` of [a coin](hyp:x) for [a target
value](hyp:b) under [treatment probability](hyp:p). -/
noncomputable def ipw (p : ℝ) (b : Bool) (x : Bool) : ℝ := (if x = b then 1 else 0) / coinW p b

variable {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp0' : 0 < p) (hp1' : p < 1)
include hp0' hp1'

/-- **Product of inverse-propensity indicators.** `E[(∏_{j ∈ S} 1{zⱼ = b}/P(zⱼ = b)) X] =
E[X(z^{S=b})]`, for every block and every function `X`. -/
theorem E_prod_ipw_mul (b : Bool) :
    ∀ (S : Finset V) (X : (V → Bool) → ℝ),
      (bern V p hp0 hp1).E (fun z => (∏ j ∈ S, ipw p b (z j)) * X z)
        = (bern V p hp0 hp1).E (fun z => X (setOn S b z)) := by
  have hc : coinW p b ≠ 0 := by cases b <;> simp [coinW] <;> linarith
  intro S
  induction S using Finset.induction_on with
  | empty => intro X; simp [setOn_empty]
  | insert k S hk ih =>
    intro X
    have hpt : ∀ z, (∏ j ∈ insert k S, ipw p b (z j)) * X z
        = (1 / coinW p b) * ((if z k = b then (1 : ℝ) else 0)
          * ((∏ j ∈ S, ipw p b (z j)) * X z)) := by
      intro z
      rw [Finset.prod_insert hk, ipw]
      ring
    rw [FiniteDesign.E_congr _ hpt, FiniteDesign.E_const_mul,
      E_ind_mul_bernoulli (fun _ : V => p) (fun _ => hp0) (fun _ => hp1) k b]
    have hS : ∀ z, (∏ j ∈ S, ipw p b ((Function.update z k b) j)) * X (Function.update z k b)
        = (∏ j ∈ S, ipw p b (z j)) * X (Function.update z k b) := by
      intro z
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (show j ≠ k from fun e => hk (e ▸ hj))]
    rw [FiniteDesign.E_congr _ hS, ih (fun z => X (Function.update z k b))]
    simp only [setOn_insert, setOn_update]
    field_simp

end HT

section HTUnit

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The [Horvitz–Thompson estimator with exposure sets](goal) [`S i`](hyp:S):
`(1/N) ∑ᵢ (∏_{j ∈ Sᵢ} zⱼ/p − ∏_{j ∈ Sᵢ} (1 − zⱼ)/(1 − p)) Yᵢ`, for [treatment
probability](hyp:p), [potential outcomes](hyp:y) and [an assignment](hyp:z). -/
noncomputable def htEstS (S : U → Finset U) (p : ℝ) (y : U → (U → Bool) → ℝ) (z : U → Bool) : ℝ :=
  (1 / (Fintype.card U : ℝ)) * ∑ i,
    ((∏ j ∈ S i, ipw p true (z j)) - ∏ j ∈ S i, ipw p false (z j)) * y i z

/-- The [HT estimator as printed](goal) (§3.1): the products run over `Nᵢ` only, for [a
graph](hyp:G). -/
noncomputable def htPrinted (G : Graph U) (p : ℝ) (y : U → (U → Bool) → ℝ) (z : U → Bool) : ℝ :=
  htEstS G.N p y z

/-- The [corrected HT estimator](goal): the products run over `Nᵢ ∪ {i}`, for [a
graph](hyp:G). -/
noncomputable def htClosed (G : Graph U) (p : ℝ) (y : U → (U → Bool) → ℝ) (z : U → Bool) : ℝ :=
  htEstS (fun i => insert i (G.N i)) p y z

variable {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp0' : 0 < p) (hp1' : p < 1)
include hp0' hp1'

/-- `E[HT_S] = (1/N) ∑ᵢ (E[yᵢ(z^{Sᵢ=1})] − E[yᵢ(z^{Sᵢ=0})])`, for any exposure sets. -/
theorem E_htEstS (S : U → Finset U) (y : U → (U → Bool) → ℝ) :
    (bern U p hp0 hp1).E (htEstS S p y)
      = (1 / (Fintype.card U : ℝ)) * ∑ i, ((bern U p hp0 hp1).E (fun z => y i (setOn (S i) true z))
          - (bern U p hp0 hp1).E (fun z => y i (setOn (S i) false z))) := by
  unfold htEstS
  rw [FiniteDesign.E_const_mul, FiniteDesign.E_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hpt : ∀ z, ((∏ j ∈ S i, ipw p true (z j)) - ∏ j ∈ S i, ipw p false (z j)) * y i z
      = (∏ j ∈ S i, ipw p true (z j)) * y i z - (∏ j ∈ S i, ipw p false (z j)) * y i z :=
    fun z => sub_mul _ _ _
  rw [FiniteDesign.E_congr _ hpt, FiniteDesign.E_sub, E_prod_ipw_mul hp0 hp1 hp0' hp1',
    E_prod_ipw_mul hp0 hp1 hp0' hp1']

/-- **The corrected HT estimator is unbiased for the ATE** under neighborhood interference. -/
theorem htClosed_unbiased (G : Graph U) (y : U → (U → Bool) → ℝ) (hy : NbrInterference G y) :
    (bern U p hp0 hp1).E (htClosed G p y) = gate y := by
  unfold htClosed
  rw [E_htEstS hp0 hp1 hp0' hp1', gate]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : ∀ b z, y i (setOn (insert i (G.N i)) b z) = y i (fun _ => b) := by
    intro b z
    refine hy i _ _ fun j hj => ?_
    have : j ∈ insert i (G.N i) := by
      rcases hj with rfl | hj
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem hj
    simp [setOn, this]
  rw [FiniteDesign.E_congr _ (h true), FiniteDesign.E_congr _ (h false), FiniteDesign.E_const,
    FiniteDesign.E_const]

/-- **The printed HT estimator is biased.** On every graph with at least one unit, for the
no-interference outcome `yᵢ = zᵢ`, the printed HT estimator has expectation `0` while the ATE
is `1`. -/
theorem htPrinted_counterexample [Nonempty U] (G : Graph U) :
    (bern U p hp0 hp1).E (htPrinted G p ownOutcome) = 0 ∧ gate (ownOutcome (U := U)) = 1 := by
  constructor
  · unfold htPrinted
    rw [E_htEstS hp0 hp1 hp0' hp1']
    have h : ∀ i b z, ownOutcome i (setOn (G.N i) b z) = ownOutcome i z := by
      intro i b z
      simp [ownOutcome, setOn, G.irrefl i]
    simp [h]
  · have hc : (Fintype.card U : ℝ) ≠ 0 := by
      have := Fintype.card_pos (α := U); positivity
    simp [gate, ownOutcome, hc]

end HTUnit

/-! ### The multiplicative outcome model -/

section Mult

variable {V : Type*} [DecidableEq V]

/-- The [multiplicative outcome model](goal) `c₀ ∏_{l ∈ S} (1 + aₗ zₗ)` with [a base
level](hyp:c0), [per-neighbor coefficients](hyp:a) and [a neighbor set](hyp:S). The paper's
model is `aₗ = δ cₗ/|Nᵢ|`. -/
noncomputable def multModel (c0 : ℝ) (a : V → ℝ) (S : Finset V) (z : V → Bool) : ℝ :=
  c0 * ∏ l ∈ S, (1 + a l * if z l then 1 else 0)

lemma prod_update2 (F : V → Bool → ℝ) (S : Finset V) {j k : V} (hj : j ∈ S) (hk : k ∈ S)
    (hjk : j ≠ k) (z : V → Bool) (x y : Bool) :
    ∏ l ∈ S, F l (Function.update (Function.update z k y) j x l)
      = F j x * F k y * ∏ l ∈ (S.erase j).erase k, F l (z l) := by
  rw [← Finset.mul_prod_erase S _ hj, ← Finset.mul_prod_erase (S.erase j) _
    (Finset.mem_erase.mpr ⟨hjk.symm, hk⟩)]
  have hrest : ∏ l ∈ (S.erase j).erase k, F l (Function.update (Function.update z k y) j x l)
      = ∏ l ∈ (S.erase j).erase k, F l (z l) := by
    refine Finset.prod_congr rfl fun l hl => ?_
    have hlk : l ≠ k := Finset.ne_of_mem_erase hl
    have hlj : l ≠ j := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)
    rw [Function.update_of_ne hlj, Function.update_of_ne hlk]
  rw [hrest, Function.update_self, Function.update_of_ne hjk.symm, Function.update_self]
  ring

/-- **Second differences of the multiplicative model**:
`Δⱼₖ f = c₀ aⱼ aₖ ∏_{l ∈ S∖{j,k}} (1 + aₗ zₗ)`. -/
theorem sdiff_multModel (c0 : ℝ) (a : V → ℝ) (S : Finset V) {j k : V} (hj : j ∈ S) (hk : k ∈ S)
    (hjk : j ≠ k) (z : V → Bool) :
    sdiff (multModel c0 a S) j k z
      = c0 * a j * a k * ∏ l ∈ (S.erase j).erase k, (1 + a l * if z l then 1 else 0) := by
  rw [sdiff_eq]
  simp only [multModel,
    prod_update2 (fun l (b : Bool) => 1 + a l * if b then (1 : ℝ) else 0) S hj hk hjk]
  simp
  ring

/-- **Smoothness constant of the multiplicative model.** If `|S| ≤ d` with `d ≥ 1` and
`|aₗ| ≤ δc/d` with `δ, c ≥ 0`, then `|Δⱼₖ f| ≤ |c₀| (δc/d)² e^{δc}` on distinct pairs of `S`.
So `ε = O(δ²/d²)` and the bias bound `d² ε ≤ |c₀| (δc)² e^{δc}` does not grow with `d`. -/
theorem multModel_eps_le (c0 : ℝ) (a : V → ℝ) (S : Finset V) (d : ℕ) (hd : 1 ≤ d)
    (hS : S.card ≤ d) (δ c : ℝ) (hδ : 0 ≤ δ) (hc : 0 ≤ c) (ha : ∀ l ∈ S, |a l| ≤ δ * c / d)
    {j k : V} (hj : j ∈ S) (hk : k ∈ S) (hjk : j ≠ k) (z : V → Bool) :
    |sdiff (multModel c0 a S) j k z| ≤ |c0| * (δ * c / d) ^ 2 * Real.exp (δ * c) := by
  set A := δ * c / d with hA
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hA0 : 0 ≤ A := by positivity
  rw [sdiff_multModel c0 a S hj hk hjk z]
  have hrest : |∏ l ∈ (S.erase j).erase k, (1 + a l * if z l then (1 : ℝ) else 0)|
      ≤ (1 + A) ^ d := by
    rw [Finset.abs_prod]
    have hle : ∏ l ∈ (S.erase j).erase k, |1 + a l * if z l then (1 : ℝ) else 0|
        ≤ ∏ _l ∈ (S.erase j).erase k, (1 + A) := by
      refine Finset.prod_le_prod₀ (fun l _ => abs_nonneg _) fun l hl => ?_
      have hlS : l ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hl)
      refine (abs_add_le _ _).trans ?_
      rw [abs_one, abs_mul]
      have := ha l hlS
      split_ifs <;> simp <;> linarith
    refine hle.trans ?_
    rw [Finset.prod_const]
    refine pow_le_pow_right₀ (by linarith) ?_
    exact (Finset.card_le_card ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))).trans hS
  have hexp : (1 + A) ^ d ≤ Real.exp (δ * c) := by
    have h1 : 1 + A ≤ Real.exp A := by linarith [Real.add_one_le_exp A]
    calc (1 + A) ^ d ≤ Real.exp A ^ d := pow_le_pow_left₀ (by linarith) h1 d
      _ = Real.exp (d * A) := (Real.exp_natCast_mul d A).symm
      _ = Real.exp (δ * c) := by rw [hA]; field_simp
  rw [abs_mul, abs_mul, abs_mul]
  have hj' := ha j hj
  have hk' := ha k hk
  calc |c0| * |a j| * |a k| * |∏ l ∈ (S.erase j).erase k, (1 + a l * if z l then (1 : ℝ) else 0)|
      ≤ |c0| * A * A * (1 + A) ^ d := by gcongr
    _ ≤ |c0| * A * A * Real.exp (δ * c) := by gcongr
    _ = |c0| * A ^ 2 * Real.exp (δ * c) := by ring

end Mult

end DiffNbrs
end ExperimentLib
