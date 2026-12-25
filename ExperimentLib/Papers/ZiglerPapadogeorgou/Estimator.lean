/-
Cluster-level estimands and the IPTW estimator (§5.1–§5.2) of Zigler & Papadogeorgou
(arXiv:1807.08660v1), in design form.

Fix a key-associated unit `key j ∈ T_j` for each outcome unit and an allocation strategy `π`.
The weight of outcome unit `j` at its local assignment `v` is
`g_j(v) = 1(v_{i*} = a) π(v_{(-i*)} | A_{i*} = a; α)` (`gKey`); its mean against `Y_j` is
`Ȳ_j(A_{i*} = a, α)` (`sum_gKey_Y`). The paper's per-unit term of eq. (15),
`π(A_{(-i*)} | A_{i*} = a, α) I(A_{i*} = a) Y_j / f(A^k | W^k, X^k)`, is the 2025 follow-up's
`PSIM.wt D S g Y j (res S j A)`: under partial interference `T_j = P^k`, so `PSIM.pi1 D S j` is
the cluster propensity of the observed cluster vector. Here `D` is the assignment law given the
covariates, which under ignorability (Assumption 2) does not depend on the potential outcomes.

* Eq. (15)–(16): `hatYk`, `hatYpop`; the paper's unbiasedness claim is `E_hatYk`, `E_hatYpop`.
  They hold for any interference sets and any dependence between clusters; positivity is needed
  only where `g ≠ 0` (Assumption 1 is the stronger `FullPos`).
* Eqs. (10)–(14): `Ybark`, `DEk_eq`, `IEk_eq`, `DEstarK`, `IEstarK`.
* Eq. (13)'s `DE^*(α) = K⁻¹ ∑_k DE^{k*}(α)` is a different, cluster-averaged estimand from
  eq. (8)'s per-unit `D̄E^*(α) = M⁻¹ ∑_j DE_{(i*,j)}(α)`. The paper's own population average
  potential outcome (§5.1) is the cluster average, and eq. (16) is unbiased for it by design. In
  general `D̄E^* = ∑_k (|M^k|/M) DE^{k*}` (`DEstar_eq_weighted`), so the text's "(8)–(9) can be
  constructed from (11)–(12) as" (13)–(14), and §6's per-zip-code reading, hold for equal cluster
  sizes (`DEstar_eq_DEstarK`), or when cluster effects are uncorrelated with cluster size, but not
  in general (`Clustered.DEstar_ne_DEstarK`, `Clustered.IEstar_ne_IEstarK`). An unbiased estimator
  of the per-unit eq. (8) exists (`E_hatY_DEstar`). Eq. (8) is estimated without bias by the 2025
  paper's `Ŷ_h` (`E_hatY_DEstar`), and so is the `ℳ`-indexed `D̄E_ℳ` (`E_hatY_DEbarM`), for which
  the paper gives no estimator.
-/
module

public import ExperimentLib.Papers.ZiglerPapadogeorgou.Setting
public import ExperimentLib.Core.Model.InterventionSets
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib
namespace ZP

open PSIM (Loc res pi1 Pos wt hatY barY)

variable {N M κ : Type*} [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M]
  [Fintype κ] [DecidableEq κ]

section Weights

variable {S : M → Finset N}

/-! ### Weights -/

/-- The [weight](goal) `1(v_i = a) π(v_{(-i)} | A_i = a; α)` of [outcome unit `j`](hyp:j) for
[`p_i ∈ T_j`](hyp:i), [treatment `a`](hyp:a) and [allocation `π`](hyp:π). -/
noncomputable def gAt (π : Alloc S) (a : Bool) (j : M) (i : ↥(S j)) (v : Loc S j) : ℝ :=
  if v i = a then π j i a (drop i v) else 0

omit [Fintype N] [Fintype M] [DecidableEq M] in
/-- [`∑_v g_{(i,j)}(v) F(v) = ∑_s π(s | a) F(a, s)`](goal). -/
theorem sum_gAt_mul (π : Alloc S) (a : Bool) (j : M) (i : ↥(S j)) (F : Loc S j → ℝ) :
    ∑ v, gAt π a j i v * F v = ∑ s, π j i a s * F (ins i a s) := by
  have h : ∀ v, gAt π a j i v * F v = if v i = a then π j i a (drop i v) * F v else 0 :=
    fun v => by unfold gAt; split_ifs <;> simp
  simp_rw [h]
  rw [sum_ins]
  simp only [drop_ins]

omit [Fintype N] [Fintype M] [DecidableEq M] in
/-- [The weight `g_{(i,j)}` averages `Y_j` to `Ȳ_j(A_i = a, α)`](goal) (eq. (2)). -/
theorem sum_gAt_Y (Y : (j : M) → Loc S j → ℝ) (π : Alloc S) (a : Bool) (j : M) (i : ↥(S j)) :
    ∑ v, gAt π a j i v * Y j v = Yi Y π j i a := by
  rw [sum_gAt_mul]; unfold Yi
  exact Finset.sum_congr rfl fun s _ => mul_comm _ _

/-- The [key-associated weights](goal) `g_j = g_{(i*(j), j)}` for [a key-associated
unit of each outcome unit](hyp:key). -/
noncomputable def gKey (π : Alloc S) (key : (j : M) → ↥(S j)) (a : Bool) :
    (j : M) → Loc S j → ℝ :=
  fun j => gAt π a j (key j)

/-! ### Clusters (§5) -/

/-- The [outcome units `M^k` of cluster `k`](goal) under [a clustering of the outcome
units](hyp:cM). -/
def Mk (cM : M → κ) (k : κ) : Finset M := univ.filter (fun j => cM j = k)

end Weights

variable (D : FiniteDesign (N → Bool)) (S : M → Finset N)

/-- **Assumption 1 (positivity), design form.** [Every assignment of every interference set has
positive probability](goal) under [the assignment law](hyp:D). Under partial interference
`T_j = P^k` and `pi1 D S j v = Pr(A^k = v)` is the cluster propensity score. -/
def FullPos : Prop := ∀ j (v : Loc S j), pi1 D S j v ≠ 0

omit [Fintype M] [DecidableEq M] in
lemma pos_of_fullPos (h : FullPos D S) (g : (j : M) → Loc S j → ℝ) : Pos D S g :=
  fun m v _ => h m v

/-- **Eq. (15).** The [cluster IPTW estimator](goal)
`Ŷ^k(A_{i*} = a; α) = |M^k|⁻¹ ∑_{j ∈ M^k} π(A_{(-i*)} | A_{i*} = a, α) I(A_{i*} = a) Y_j / f(A^k)`
at [the observed allocation `z`](hyp:z). -/
noncomputable def hatYk (π : Alloc S) (key : (j : M) → ↥(S j)) (cM : M → κ)
    (Y : (j : M) → Loc S j → ℝ) (a : Bool) (k : κ) (z : N → Bool) : ℝ :=
  (∑ j ∈ Mk cM k, wt D S (gKey π key a) Y j (res S j z)) / ((Mk cM k).card : ℝ)

/-- **Eq. (16).** The [population IPTW estimator](goal) `Ŷ(A_{i*} = a; α) = K⁻¹ ∑_k Ŷ^k`. -/
noncomputable def hatYpop (π : Alloc S) (key : (j : M) → ↥(S j)) (cM : M → κ)
    (Y : (j : M) → Loc S j → ℝ) (a : Bool) (z : N → Bool) : ℝ :=
  (∑ k, hatYk D S π key cM Y a k z) / (Fintype.card κ : ℝ)

variable {S}

/-- **Eq. (10).** The [cluster-level average potential outcome](goal)
`Ȳ^k(A_{i*} = a, α) = |M^k|⁻¹ ∑_{j ∈ M^k} Ȳ_j(A_{i*} = a, α)`. -/
noncomputable def Ybark (Y : (j : M) → Loc S j → ℝ) (π : Alloc S) (key : (j : M) → ↥(S j))
    (cM : M → κ) (a : Bool) (k : κ) : ℝ :=
  (∑ j ∈ Mk cM k, Yi Y π j (key j) a) / ((Mk cM k).card : ℝ)

/-- The [population average potential outcome](goal) `Ȳ(A_{i*} = a, α) = K⁻¹ ∑_k Ȳ^k` (§5.1). -/
noncomputable def Ybarpop (Y : (j : M) → Loc S j → ℝ) (π : Alloc S) (key : (j : M) → ↥(S j))
    (cM : M → κ) (a : Bool) : ℝ :=
  (∑ k, Ybark Y π key cM a k) / (Fintype.card κ : ℝ)

omit [Fintype M] [DecidableEq M] in
/-- Each unit's weighted term has mean `Ȳ_j(A_{i*} = a, α)`. -/
lemma E_wt_gKey (Y : (j : M) → Loc S j → ℝ) (π : Alloc S) (key : (j : M) → ↥(S j)) (a : Bool)
    (hpos : Pos D S (gKey π key a)) (j : M) :
    D.E (fun z => wt D S (gKey π key a) Y j (res S j z)) = Yi Y π j (key j) a := by
  rw [PSIM.E_wt D S _ Y hpos j]
  exact sum_gAt_Y Y π a j (key j)

omit [DecidableEq M] [Fintype κ] in
/-- **§5.2, unbiasedness of eq. (15).** Under [positivity of the key-associated
weights](hyp:hpos), [`Ŷ^k(A_{i*} = a; α)` is unbiased for `Ȳ^k(A_{i*} = a, α)`](goal) when the
propensity score is known. The paper gives no proof (it cites earlier work). -/
theorem E_hatYk (Y : (j : M) → Loc S j → ℝ) (π : Alloc S) (key : (j : M) → ↥(S j))
    (cM : M → κ) (a : Bool) (hpos : Pos D S (gKey π key a)) (k : κ) :
    D.E (hatYk D S π key cM Y a k) = Ybark Y π key cM a k := by
  unfold hatYk Ybark
  simp_rw [div_eq_mul_inv]
  rw [FiniteDesign.E_mul_const, FiniteDesign.E_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => E_wt_gKey D Y π key a hpos j

omit [DecidableEq M] in
/-- **§5.2, unbiasedness of eq. (16).** [`Ŷ(A_{i*} = a; α)` is unbiased for
`Ȳ(A_{i*} = a, α)`](goal) under [positivity](hyp:hpos) ("follows trivially"). -/
theorem E_hatYpop (Y : (j : M) → Loc S j → ℝ) (π : Alloc S) (key : (j : M) → ↥(S j))
    (cM : M → κ) (a : Bool) (hpos : Pos D S (gKey π key a)) :
    D.E (hatYpop D S π key cM Y a) = Ybarpop Y π key cM a := by
  unfold hatYpop Ybarpop
  simp_rw [div_eq_mul_inv]
  rw [FiniteDesign.E_mul_const, FiniteDesign.E_sum]
  congr 1
  exact Finset.sum_congr rfl fun k _ => E_hatYk D Y π key cM a hpos k

/-! ### Cluster and population effects -/

/-- The [cluster-level key-associated direct effect](goal)
`DE^{k*}(α) = Ȳ^k(A_{i*} = 1, α) − Ȳ^k(A_{i*} = 0, α)` (first form of eq. (11)). -/
noncomputable def DEk (Y : (j : M) → Loc S j → ℝ) (π : Alloc S) (key : (j : M) → ↥(S j))
    (cM : M → κ) (k : κ) : ℝ :=
  Ybark Y π key cM true k - Ybark Y π key cM false k

/-- The [cluster-level key-associated indirect effect](goal)
`IE^{k*a}(α, α') = Ȳ^k(A_{i*} = a, α) − Ȳ^k(A_{i*} = a, α')` (first form of eq. (12)). -/
noncomputable def IEk (Y : (j : M) → Loc S j → ℝ) (π π' : Alloc S) (key : (j : M) → ↥(S j))
    (cM : M → κ) (a : Bool) (k : κ) : ℝ :=
  Ybark Y π key cM a k - Ybark Y π' key cM a k

omit [Fintype N] [Fintype κ] [DecidableEq M] in
/-- **Eq. (11).** [`DE^{k*}(α) = |M^k|⁻¹ ∑_{j ∈ M^k} DE_{(i*,j)}(α)`](goal). -/
theorem DEk_eq (Y : (j : M) → Loc S j → ℝ) (π : Alloc S) (key : (j : M) → ↥(S j))
    (cM : M → κ) (k : κ) :
    DEk Y π key cM k = (∑ j ∈ Mk cM k, DEij Y π j (key j)) / ((Mk cM k).card : ℝ) := by
  unfold DEk Ybark DEij
  rw [← sub_div, ← Finset.sum_sub_distrib]

omit [Fintype N] [Fintype κ] [DecidableEq M] in
/-- **Eq. (12)**, with the `α'` the printed right side drops:
[`IE^{k*a}(α, α') = |M^k|⁻¹ ∑_{j ∈ M^k} IE^a_{(i*,j)}(α, α')`](goal). -/
theorem IEk_eq (Y : (j : M) → Loc S j → ℝ) (π π' : Alloc S) (key : (j : M) → ↥(S j))
    (cM : M → κ) (a : Bool) (k : κ) :
    IEk Y π π' key cM a k = (∑ j ∈ Mk cM k, IEij Y π π' j (key j) a) / ((Mk cM k).card : ℝ) := by
  unfold IEk Ybark IEij
  rw [← sub_div, ← Finset.sum_sub_distrib]

/-- **Eq. (13).** The [cluster-averaged direct effect](goal) `DE^*(α) = K⁻¹ ∑_k DE^{k*}(α)`. -/
noncomputable def DEstarK (Y : (j : M) → Loc S j → ℝ) (π : Alloc S) (key : (j : M) → ↥(S j))
    (cM : M → κ) : ℝ :=
  (∑ k, DEk Y π key cM k) / (Fintype.card κ : ℝ)

/-- **Eq. (14).** The [cluster-averaged indirect effect](goal)
`IE^{a*}(α, α') = K⁻¹ ∑_k IE^{k*a}(α, α')`. -/
noncomputable def IEstarK (Y : (j : M) → Loc S j → ℝ) (π π' : Alloc S)
    (key : (j : M) → ↥(S j)) (cM : M → κ) (a : Bool) : ℝ :=
  (∑ k, IEk Y π π' key cM a k) / (Fintype.card κ : ℝ)

omit [Fintype N] [DecidableEq M] in
lemma DEstarK_eq (Y : (j : M) → Loc S j → ℝ) (π : Alloc S) (key : (j : M) → ↥(S j))
    (cM : M → κ) :
    DEstarK Y π key cM = Ybarpop Y π key cM true - Ybarpop Y π key cM false := by
  unfold DEstarK Ybarpop DEk
  rw [← sub_div, ← Finset.sum_sub_distrib]

omit [Fintype N] [DecidableEq M] in
lemma IEstarK_eq (Y : (j : M) → Loc S j → ℝ) (π π' : Alloc S) (key : (j : M) → ↥(S j))
    (cM : M → κ) (a : Bool) :
    IEstarK Y π π' key cM a = Ybarpop Y π key cM a - Ybarpop Y π' key cM a := by
  unfold IEstarK Ybarpop IEk
  rw [← sub_div, ← Finset.sum_sub_distrib]

omit [DecidableEq M] in
/-- **§5.2: the direct-effect estimator.** Under [positivity of both arms](hyp:h1,h0),
[`Ŷ(A_{i*} = 1; α) − Ŷ(A_{i*} = 0; α)` is unbiased for eq. (13)'s `DE^*(α)`](goal). -/
theorem E_hatDEstarK (Y : (j : M) → Loc S j → ℝ) (π : Alloc S) (key : (j : M) → ↥(S j))
    (cM : M → κ) (h1 : Pos D S (gKey π key true)) (h0 : Pos D S (gKey π key false)) :
    D.E (fun z => hatYpop D S π key cM Y true z - hatYpop D S π key cM Y false z)
      = DEstarK Y π key cM := by
  rw [FiniteDesign.E_sub, E_hatYpop D Y π key cM true h1, E_hatYpop D Y π key cM false h0,
    DEstarK_eq]

omit [DecidableEq M] in
/-- **§5.2: the indirect-effect estimator.** Under [positivity for both allocations](hyp:hp,hp'),
[`Ŷ(A_{i*} = a; α) − Ŷ(A_{i*} = a; α')` is unbiased for eq. (14)'s `IE^{a*}(α, α')`](goal). -/
theorem E_hatIEstarK (Y : (j : M) → Loc S j → ℝ) (π π' : Alloc S) (key : (j : M) → ↥(S j))
    (cM : M → κ) (a : Bool) (hp : Pos D S (gKey π key a)) (hp' : Pos D S (gKey π' key a)) :
    D.E (fun z => hatYpop D S π key cM Y a z - hatYpop D S π' key cM Y a z)
      = IEstarK Y π π' key cM a := by
  rw [FiniteDesign.E_sub, E_hatYpop D Y π key cM a hp, E_hatYpop D Y π' key cM a hp',
    IEstarK_eq]

/-! ### Eq. (13) is a cluster-averaged estimand, not eq. (8) -/

omit [DecidableEq M] in
/-- The [unit average is the cluster-size-weighted average of cluster averages](goal):
`M⁻¹ ∑_j d_j = ∑_k (|M^k|/M) (|M^k|⁻¹ ∑_{j ∈ M^k} d_j)`. -/
lemma avg_eq_weighted (cM : M → κ) (d : M → ℝ) :
    (∑ j, d j) / (Fintype.card M : ℝ)
      = ∑ k, ((Mk cM k).card / (Fintype.card M : ℝ))
          * ((∑ j ∈ Mk cM k, d j) / ((Mk cM k).card : ℝ)) := by
  rw [← Finset.sum_fiberwise Finset.univ cM d, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  change (∑ j ∈ Mk cM k, d j) / _ = _
  by_cases h : (Mk cM k).card = 0
  · rw [Finset.card_eq_zero] at h; simp [h]
  · have h' : ((Mk cM k).card : ℝ) ≠ 0 := by exact_mod_cast h
    field_simp

omit [DecidableEq M] in
/-- With [clusters of equal size `c > 0`](hyp:hc,hc0), [the unit average is the average of the
cluster averages](goal). -/
lemma avg_eq_clusterAvg (cM : M → κ) (d : M → ℝ) {c : ℕ} (hc : ∀ k, (Mk cM k).card = c)
    (hc0 : c ≠ 0) :
    (∑ j, d j) / (Fintype.card M : ℝ)
      = (∑ k, (∑ j ∈ Mk cM k, d j) / ((Mk cM k).card : ℝ)) / (Fintype.card κ : ℝ) := by
  have hM : (Fintype.card M : ℝ) = Fintype.card κ * c := by
    have := Finset.sum_fiberwise Finset.univ cM (fun _ => (1 : ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ] at this
    rw [← this]
    simp only [Mk] at hc
    simp [hc, Finset.card_univ]
  rw [avg_eq_weighted cM d, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hc k, hM]
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc0
  by_cases hK : (Fintype.card κ : ℝ) = 0
  · simp [hK]
  · field_simp

omit [Fintype N] [DecidableEq M] in
/-- **Eqs. (8) and (13).** [The per-unit population effect of eq. (8) is the cluster-size-weighted
average `∑_k (|M^k|/M) DE^{k*}(α)`](goal). Eq. (13)'s unweighted `K⁻¹ ∑_k DE^{k*}(α)` is a
different, cluster-averaged estimand; the text's "(8) can be constructed from (11) as (13)" holds
for equal cluster sizes (`DEstar_eq_DEstarK`) but can fail otherwise
(`Clustered.DEstar_ne_DEstarK`). -/
theorem DEstar_eq_weighted (Y : (j : M) → Loc S j → ℝ) (π : Alloc S) (key : (j : M) → ↥(S j))
    (cM : M → κ) :
    DEstar key Y π = ∑ k, ((Mk cM k).card / (Fintype.card M : ℝ)) * DEk Y π key cM k := by
  unfold DEstar
  rw [avg_eq_weighted cM]
  simp_rw [DEk_eq]

omit [Fintype N] [DecidableEq M] in
/-- **Eqs. (9) and (14).** [`ĪE^{*a}(α, α') = ∑_k (|M^k|/M) IE^{k*a}(α, α')`](goal). -/
theorem IEstar_eq_weighted (Y : (j : M) → Loc S j → ℝ) (π π' : Alloc S)
    (key : (j : M) → ↥(S j)) (cM : M → κ) (a : Bool) :
    IEstar key Y π π' a
      = ∑ k, ((Mk cM k).card / (Fintype.card M : ℝ)) * IEk Y π π' key cM a k := by
  unfold IEstar
  rw [avg_eq_weighted cM]
  simp_rw [IEk_eq]

omit [Fintype N] [DecidableEq M] in
/-- **Eq. (13) holds for equal cluster sizes.** If [every cluster has `c > 0` outcome
units](hyp:hc,hc0), [`D̄E^*(α) = K⁻¹ ∑_k DE^{k*}(α)`](goal). -/
theorem DEstar_eq_DEstarK (Y : (j : M) → Loc S j → ℝ) (π : Alloc S) (key : (j : M) → ↥(S j))
    (cM : M → κ) {c : ℕ} (hc : ∀ k, (Mk cM k).card = c) (hc0 : c ≠ 0) :
    DEstar key Y π = DEstarK Y π key cM := by
  unfold DEstar DEstarK
  rw [avg_eq_clusterAvg cM _ hc hc0]
  simp_rw [DEk_eq]

omit [Fintype N] [DecidableEq M] in
/-- **Eq. (14) holds for equal cluster sizes.** -/
theorem IEstar_eq_IEstarK (Y : (j : M) → Loc S j → ℝ) (π π' : Alloc S)
    (key : (j : M) → ↥(S j)) (cM : M → κ) (a : Bool) {c : ℕ} (hc : ∀ k, (Mk cM k).card = c)
    (hc0 : c ≠ 0) :
    IEstar key Y π π' a = IEstarK Y π π' key cM a := by
  unfold IEstar IEstarK
  rw [avg_eq_clusterAvg cM _ hc hc0]
  simp_rw [IEk_eq]

/-! ### Eq. (8) and the `ℳ`-indexed effects through the 2025 estimator -/

omit [Fintype N] [DecidableEq M] in
lemma barY_gKey (Y : (j : M) → Loc S j → ℝ) (π : Alloc S) (key : (j : M) → ↥(S j)) (a : Bool) :
    barY S (gKey π key a) Y = (∑ j, Yi Y π j (key j) a) / (Fintype.card M : ℝ) := by
  unfold barY
  congr 1
  exact Finset.sum_congr rfl fun j _ => sum_gAt_Y Y π a j (key j)

omit [DecidableEq M] in
/-- **Eq. (8) is estimable without bias.** The 2025 paper's estimator `Ŷ_h` (`PSIM.hatY`, the
unit average `M⁻¹ ∑_j`) with [positive key-associated weights](hyp:h1,h0) is [unbiased for
`D̄E^*(α)`](goal). -/
theorem E_hatY_DEstar (Y : (j : M) → Loc S j → ℝ) (π : Alloc S) (key : (j : M) → ↥(S j))
    (h1 : Pos D S (gKey π key true)) (h0 : Pos D S (gKey π key false)) :
    D.E (fun z => hatY D S (gKey π key true) Y z - hatY D S (gKey π key false) Y z)
      = DEstar key Y π := by
  rw [PSIM.E_hatTau D S _ _ Y h0 h1, barY_gKey, barY_gKey]
  unfold DEstar DEij
  rw [← sub_div, ← Finset.sum_sub_distrib]

omit [DecidableEq M] in
/-- **Eq. (9) is estimable without bias** by the 2025 estimator under [positivity](hyp:hp,hp'). -/
theorem E_hatY_IEstar (Y : (j : M) → Loc S j → ℝ) (π π' : Alloc S) (key : (j : M) → ↥(S j))
    (a : Bool) (hp : Pos D S (gKey π key a)) (hp' : Pos D S (gKey π' key a)) :
    D.E (fun z => hatY D S (gKey π key a) Y z - hatY D S (gKey π' key a) Y z)
      = IEstar key Y π π' a := by
  rw [PSIM.E_hatTau D S _ _ Y hp' hp, barY_gKey, barY_gKey]
  unfold IEstar IEij
  rw [← sub_div, ← Finset.sum_sub_distrib]

/-- The [`ℳ`-indexed weights](goal) `|T_j|⁻¹ ∑_{i ∈ T_j} g_{(i,j)}`. -/
noncomputable def gAvg (π : Alloc S) (a : Bool) : (j : M) → Loc S j → ℝ :=
  fun j v => (∑ i : ↥(S j), gAt π a j i v) / ((S j).card : ℝ)

omit [Fintype N] [DecidableEq M] in
lemma barY_gAvg (Y : (j : M) → Loc S j → ℝ) (π : Alloc S) (a : Bool) :
    barY S (gAvg π a) Y = (∑ j, YM Y π j a) / (Fintype.card M : ℝ) := by
  unfold barY
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold gAvg YM
  simp_rw [div_mul_eq_mul_div, Finset.sum_mul]
  rw [← Finset.sum_div, Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun i _ => sum_gAt_Y Y π a j i

omit [DecidableEq M] in
/-- **The `ℳ`-indexed effect is estimable too.** The paper estimates only the key-associated
effects (§4.3: "a subset of `ℳ`-indexed effects for which estimators can be derived from existing
work"). Under [Assumption 1](hyp:hpos), the 2025 estimator with the `ℳ`-indexed weights is
[unbiased for `D̄E_ℳ(α)`](goal). -/
theorem E_hatY_DEbarM (Y : (j : M) → Loc S j → ℝ) (π : Alloc S) (hpos : FullPos D S) :
    D.E (fun z => hatY D S (gAvg π true) Y z - hatY D S (gAvg π false) Y z) = DEbarM Y π := by
  rw [PSIM.E_hatTau D S _ _ Y (pos_of_fullPos D S hpos _) (pos_of_fullPos D S hpos _),
    barY_gAvg, barY_gAvg]
  unfold DEbarM DEj
  rw [← sub_div, ← Finset.sum_sub_distrib]

end ZP
end ExperimentLib
