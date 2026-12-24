/-
Bias reduction from analysis: Eckles, Karrer & Ugander's Theorem 2.2 (§2.4.2) and Corollary A.2
(Appendix A.3).

An effective treatment of threshold type puts a unit in arm `b` when the unit's own cluster is in
arm `b` and at least `l` of a set `J` of clusters are (`thresholdArm`). Independent assignment is
the case of singleton clusters (`clus = id`), where `J` is a set of units.

* `sum_threshold_cross`: the comparison behind both results. For i.i.d. coins and a function that
  increases as more coins land on `b`, conditioning on more matches gives a larger mean. The proof
  averages the function over permutations of the coins, which plays the role of the paper's
  "select a 0 at random and change it into a 1".
* `abs_bias_threshold_le`: with monotone responses, raising the thresholds never increases the
  absolute bias under Bernoulli cluster randomization (Corollary A.2; Theorem 2.2 is `clus = id`,
  `abs_bias_threshold_le_indep`).
* `abs_bias_nbr_le_itr`: the fractional neighborhood (FNTR) exposure has no larger absolute bias
  than ITR under cluster randomization, by Harris's inequality.
* `nbr_not_threshold`, `nbr_restrictive_counterexample`: the FNTR exposure is not of threshold type
  in clusters, and a more restrictive one can have more bias.

See `docs/notes/eku-holtz-proof-check.md`.
-/
module

public import ExperimentLib.Papers.EcklesKarrerUgander.ExposureEstimand
public import ExperimentLib.Core.Probability.Harris
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased
open ExperimentLib.Statistics.DesignBased (condE)

namespace ExperimentLib
namespace EcklesKarrerUgander

/-! ### Permutation averaging for i.i.d. coins -/

section Coins

variable {ι : Type*} [Fintype ι]

/-- The [number of coordinates of `x` equal to `b`](goal). -/
def matchCount (b : Bool) (x : ι → Bool) : ℕ := (univ.filter fun j => x j = b).card

/-- [`f` increases as more coordinates equal `b`](goal): `f x ≤ f x'` whenever every coordinate
equal to `b` in `x` is equal to `b` in `x'`. For `b = true` this is `Monotone f`. -/
def ArmMonotone {ι : Type*} (b : Bool) (f : (ι → Bool) → ℝ) : Prop :=
  ∀ x x', (∀ j, x j = b → x' j = b) → f x ≤ f x'

lemma matchCount_comp (b : Bool) (τ : Equiv.Perm ι) (x : ι → Bool) :
    matchCount b (fun j => x (τ j)) = matchCount b x :=
  Finset.card_equiv τ (by simp)

variable [DecidableEq ι]

/-- If [`x` has no more matches than `x'`](hyp:h), [a permutation moves its matches into those of
`x'`](goal). -/
lemma exists_perm_match (b : Bool) (x x' : ι → Bool) (h : matchCount b x ≤ matchCount b x') :
    ∃ τ : Equiv.Perm ι, ∀ j, x (τ j) = b → x' j = b := by
  obtain ⟨t, ht, hcard⟩ := Finset.exists_subset_card_eq h
  let e : {j // j ∈ t} ≃ {j // x j = b} := Fintype.equivOfCardEq (by
    rw [Fintype.card_coe, hcard, Fintype.card_subtype]; rfl)
  refine ⟨e.extendSubtype, fun j hj => ?_⟩
  by_contra hn
  exact e.extendSubtype_not_mem j (fun hjt => hn (Finset.mem_filter.mp (ht hjt)).2) hj

/-- The [sum of `g` over all permutations of the coordinates of `x`](goal). -/
def permSum (g : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  ∑ σ : Equiv.Perm ι, g fun j => x (σ j)

lemma permSum_le (b : Bool) (g : (ι → Bool) → ℝ) (hg : ArmMonotone b g) (x x' : ι → Bool)
    (h : matchCount b x ≤ matchCount b x') : permSum g x ≤ permSum g x' := by
  obtain ⟨τ, hτ⟩ := exists_perm_match b x x' h
  calc permSum g x = ∑ σ : Equiv.Perm ι, g fun j => x (τ (σ j)) :=
        (Equiv.sum_comp (Equiv.mulLeft τ) fun σ : Equiv.Perm ι => g fun j => x (σ j)).symm
    _ ≤ permSum g x' := Finset.sum_le_sum fun σ _ => hg _ _ fun j hj => hτ (σ j) hj

lemma sum_mul_permSum (v g : (ι → Bool) → ℝ)
    (hv : ∀ (σ : Equiv.Perm ι) x, v (fun j => x (σ j)) = v x) :
    ∑ x, v x * permSum g x = (Fintype.card (Equiv.Perm ι) : ℝ) * ∑ x, v x * g x := by
  simp only [permSum, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h : ∀ σ : Equiv.Perm ι, ∑ x, v x * g (fun j => x (σ j)) = ∑ x, v x * g x := fun σ => by
    rw [← (Equiv.arrowCongr σ.symm (Equiv.refl Bool)).sum_comp fun x => v x * g x]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hx : (Equiv.arrowCongr σ.symm (Equiv.refl Bool)) x = fun j => x (σ j) := by
      ext j; simp [Equiv.arrowCongr]
    rw [hx, hv σ x]
  rw [Finset.sum_congr rfl fun σ _ => h σ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Finset.mul_sum]

/-- **More matches, larger mean.** Let [`v₁` and `v₂` be nonnegative weights](hyp:h₁,h₂) that are
[unchanged by permuting coordinates](hyp:hv₁,hv₂), with [no more matches where `v₁` is positive
than where `v₂` is](hyp:hsep). If [`g` increases with the matches](hyp:hg), then [its `v₁`-mean is
at most its `v₂`-mean](goal), in cross-multiplied form. -/
theorem sum_threshold_cross (b : Bool) (v₁ v₂ g : (ι → Bool) → ℝ) (h₁ : ∀ x, 0 ≤ v₁ x)
    (h₂ : ∀ x, 0 ≤ v₂ x) (hv₁ : ∀ (σ : Equiv.Perm ι) x, v₁ (fun j => x (σ j)) = v₁ x)
    (hv₂ : ∀ (σ : Equiv.Perm ι) x, v₂ (fun j => x (σ j)) = v₂ x)
    (hsep : ∀ x x', v₁ x ≠ 0 → v₂ x' ≠ 0 → matchCount b x ≤ matchCount b x')
    (hg : ArmMonotone b g) :
    (∑ x, v₁ x * g x) * ∑ x, v₂ x ≤ (∑ x, v₂ x * g x) * ∑ x, v₁ x := by
  have hn : (0 : ℝ) < Fintype.card (Equiv.Perm ι) := by exact_mod_cast Fintype.card_pos
  refine le_of_mul_le_mul_left ?_ hn
  rw [← mul_assoc, ← mul_assoc, ← sum_mul_permSum v₁ g hv₁, ← sum_mul_permSum v₂ g hv₂,
    Finset.sum_mul_sum, mul_comm (∑ x, v₂ x * permSum g x), Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun x' _ => ?_
  by_cases hx : v₁ x = 0
  · simp [hx]
  by_cases hx' : v₂ x' = 0
  · simp [hx']
  have h := mul_le_mul_of_nonneg_left (permSum_le b g hg x x' (hsep x x' hx hx'))
    (mul_nonneg (h₁ x) (h₂ x'))
  linarith

end Coins

/-! ### Splitting off the coordinates outside `J` -/

section Split

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- The [assignment that is `x` on `J` and `u` off `J`](goal). -/
def combine (J : Finset C) (x : {c // c ∈ J} → Bool) (u : {c // c ∉ J} → Bool) : C → Bool :=
  (Equiv.piEquivPiSubtypeProd (fun c => c ∈ J) fun _ => Bool).symm (x, u)

omit [Fintype C] in
lemma combine_mem (J : Finset C) (x : {c // c ∈ J} → Bool) (u : {c // c ∉ J} → Bool)
    (j : {c // c ∈ J}) : combine J x u j = x j := by
  simp [combine, Equiv.piEquivPiSubtypeProd, j.2]

omit [Fintype C] in
lemma combine_not_mem (J : Finset C) (x : {c // c ∈ J} → Bool) (u : {c // c ∉ J} → Bool)
    (j : {c // c ∉ J}) : combine J x u j = u j := by
  simp [combine, Equiv.piEquivPiSubtypeProd, j.2]

/-- For [coin weights `w`](hyp:w), the [sum of `f` over the coordinates off `J`](goal), on the event
that coordinate `c₀` equals `b`. -/
def sumOutside (J : Finset C) (c₀ : C) (w : Bool → ℝ) (b : Bool) (f : (C → Bool) → ℝ)
    (x : {c // c ∈ J} → Bool) : ℝ :=
  ∑ u : {c // c ∉ J} → Bool, (∏ j, w (u j)) *
    ((if combine J x u c₀ = b then 1 else 0) * f (combine J x u))

lemma sum_split (J : Finset C) (c₀ : C) (w : Bool → ℝ) (b : Bool) (P : ℕ → Prop)
    [DecidablePred P] (f : (C → Bool) → ℝ) :
    ∑ z : C → Bool, (∏ c, w (z c)) *
        ((if z c₀ = b ∧ P (J.filter fun c => z c = b).card then 1 else 0) * f z)
      = ∑ x : {c // c ∈ J} → Bool,
          (if P (matchCount b x) then ∏ j, w (x j) else 0) * sumOutside J c₀ w b f x := by
  rw [← (Equiv.piEquivPiSubtypeProd (fun c => c ∈ J) fun _ => Bool).symm.sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sumOutside, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  change (∏ c, w (combine J x u c)) * ((if combine J x u c₀ = b ∧
    P (J.filter fun c => combine J x u c = b).card then 1 else 0) * f (combine J x u)) = _
  have hprod : ∏ c, w (combine J x u c) = (∏ j, w (x j)) * ∏ j, w (u j) := by
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun c => c ∈ J) fun c => w (combine J x u c)]
    congr 1
    · exact Finset.prod_congr (Finset.ext fun _ => by simp) fun j _ => by rw [combine_mem]
    · exact Finset.prod_congr (Finset.ext fun _ => by simp) fun j _ => by rw [combine_not_mem]
  have hcard : (J.filter fun c => combine J x u c = b).card = matchCount b x := by
    rw [matchCount, Finset.card_filter, Finset.card_filter,
      ← Finset.sum_coe_sort J fun c => if combine J x u c = b then 1 else 0]
    exact Finset.sum_congr rfl fun j _ => by rw [combine_mem]
  rw [hprod, hcard]
  by_cases h1 : combine J x u c₀ = b <;> by_cases h2 : P (matchCount b x) <;> simp [h1, h2]
  ring

lemma sumOutside_armMonotone (J : Finset C) (c₀ : C) (hc₀ : c₀ ∉ J) (w : Bool → ℝ)
    (hw : ∀ a, 0 ≤ w a) (b : Bool) (f : (C → Bool) → ℝ) (hf : ArmMonotone b f) :
    ArmMonotone b (sumOutside J c₀ w b f) := by
  intro x x' h
  refine Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_
    (Finset.prod_nonneg fun _ _ => hw _)
  have h0 : ∀ y : {c // c ∈ J} → Bool, combine J y u c₀ = u ⟨c₀, hc₀⟩ := fun y =>
    combine_not_mem J y u ⟨c₀, hc₀⟩
  rw [h0, h0]
  refine mul_le_mul_of_nonneg_left (hf _ _ fun c hc => ?_) (by split_ifs <;> norm_num)
  by_cases hcJ : c ∈ J
  · rw [combine_mem J x' u ⟨c, hcJ⟩]
    exact h _ (by rwa [combine_mem J x u ⟨c, hcJ⟩] at hc)
  · rw [combine_not_mem J x' u ⟨c, hcJ⟩]
    rwa [combine_not_mem J x u ⟨c, hcJ⟩] at hc

lemma sumOutside_one (J : Finset C) (c₀ : C) (hc₀ : c₀ ∉ J) (w : Bool → ℝ) (b : Bool)
    (x x' : {c // c ∈ J} → Bool) :
    sumOutside J c₀ w b (fun _ => 1) x = sumOutside J c₀ w b (fun _ => 1) x' := by
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [combine_not_mem J x u ⟨c₀, hc₀⟩, combine_not_mem J x' u ⟨c₀, hc₀⟩]

end Split

/-! ### Threshold exposures under Bernoulli cluster randomization -/

section Threshold

variable {U C : Type*} [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C]

/-- The [threshold exposure](goal) of Appendix A.3: [unit `i`'s cluster](hyp:clus) is in arm `b`,
and at least [`l i`](hyp:l) of the clusters in [`J i`](hyp:J) are. With `clus = id` it is the class
of §2.4.2, which counts units: ITR is `l = 0`, and FNTR takes `J i` the neighbors of `i`. -/
def thresholdArm (clus : U → C) (J : U → Finset C) (l : U → ℕ) (i : U) (b : Bool)
    (z : C → Bool) : Prop :=
  z (clus i) = b ∧ l i ≤ ((J i).filter fun c => z c = b).card

instance (clus : U → C) (J : U → Finset C) (l : U → ℕ) (i : U) (b : Bool) :
    DecidablePred (thresholdArm clus J l i b) := fun _ => by
  unfold thresholdArm; infer_instance

/-- The probability of each arm under a Bernoulli(`p`) coin. -/
def armProb (p : ℝ) (b : Bool) : ℝ := if b = true then p else 1 - p

lemma armProb_pos (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (b : Bool) : 0 < armProb p b := by
  cases b <;> simp [armProb, hp0, hp1]

lemma design_p_eq (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (z : C → Bool) :
    (design (C := C) p hp0 hp1).p z = ∏ c, armProb p (z c) := by
  simp only [design, clusterDesign, bernoulliDesign, prodDesign_p, coinDesign]
  refine Finset.prod_congr rfl fun c _ => ?_
  cases z c <;> simp [armProb]

/-- An event of positive probability: [the probability of an event that holds when every cluster is
in arm `b`](hyp:h) is [positive](goal). -/
lemma pr_pos_of_const (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (b : Bool) (A : (C → Bool) → Prop)
    [DecidablePred A] (h : A fun _ => b) : 0 < (design (C := C) p hp0.le hp1.le).Pr A := by
  set D := design (C := C) p hp0.le hp1.le
  have hle := Finset.single_le_sum (f := fun z => D.p z * FiniteDesign.ind A z)
    (fun z _ => mul_nonneg (D.p_nonneg z) (FiniteDesign.ind_nonneg _ z))
    (Finset.mem_univ (fun _ : C => b))
  have hpos : 0 < D.p (fun _ => b) := by
    rw [design_p_eq]
    exact Finset.prod_pos fun _ _ => armProb_pos p hp0 hp1 b
  have h1 : FiniteDesign.ind A (fun _ => b) = 1 := by simp [FiniteDesign.ind, h]
  simp only [h1, mul_one] at hle
  exact hpos.trans_le hle

/-- If [`f` increases with the clusters in arm `b`](hyp:hf), [its conditional mean on an event of
positive probability](hyp:hA) is [at most its value when every cluster is in arm `b`](goal). -/
lemma condE_le_const {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω) (A : Ω → Prop)
    [DecidablePred A] (f : Ω → ℝ) (M : ℝ) (hf : ∀ z, f z ≤ M) (hA : 0 < D.Pr A) :
    condE D A f ≤ M := by
  unfold condE
  rw [div_le_iff₀ hA, FiniteDesign.Pr, ← FiniteDesign.E_const_mul]
  refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (D.p_nonneg z)
  change FiniteDesign.ind A z * f z ≤ M * FiniteDesign.ind A z
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (hf z) (FiniteDesign.ind_nonneg _ z)

omit [Fintype U] [DecidableEq U] in
/-- **More restrictive threshold exposures move the conditional mean towards global treatment.**
Under [Bernoulli(`p`) cluster randomization](hyp:hp0,hp1), let [exposure `lA` be more restrictive
than `lB` with the same `J`](hyp:hAB), with [`lA` attainable](hyp:hl). If [`f` increases with the
clusters in arm `b`](hyp:hf), then [`E[f ∣ B] ≤ E[f ∣ A]`](goal). -/
theorem condE_threshold_le (clus : U → C) (J : U → Finset C) (lA lB : U → ℕ) (i : U) (b : Bool)
    (hAB : ∀ z, thresholdArm clus J lA i b z → thresholdArm clus J lB i b z)
    (hl : lA i ≤ (J i).card) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (f : (C → Bool) → ℝ)
    (hf : ArmMonotone b f) :
    condE (design (C := C) p hp0.le hp1.le) (thresholdArm clus J lB i b) f
      ≤ condE (design (C := C) p hp0.le hp1.le) (thresholdArm clus J lA i b) f := by
  set D := design (C := C) p hp0.le hp1.le with hD
  set c₀ := clus i
  set J' := (J i).erase c₀
  set δ : ℕ := if c₀ ∈ J i then 1 else 0
  have hc₀ : c₀ ∉ J' := Finset.notMem_erase _ _
  -- Given the own cluster is in arm `b`, the count over `J` is the count over `J'` plus `δ`.
  have hcount : ∀ z : C → Bool, z c₀ = b →
      ((J i).filter fun c => z c = b).card = (J'.filter fun c => z c = b).card + δ := by
    intro z hz
    by_cases hJ : c₀ ∈ J i
    · have hmem : c₀ ∈ (J i).filter fun c => z c = b := Finset.mem_filter.mpr ⟨hJ, hz⟩
      rw [show J'.filter (fun c => z c = b) = ((J i).filter fun c => z c = b).erase c₀ from
        Finset.filter_erase _ _ _, show δ = 1 from ite_eq_left hJ, Finset.card_erase_add_one hmem]
    · rw [show δ = 0 from ite_eq_right hJ,
        show J' = J i from Finset.erase_eq_of_notMem hJ, add_zero]
  let PA : ℕ → Prop := fun n => lA i ≤ n + δ
  let PR : ℕ → Prop := fun n => ¬ lA i ≤ n + δ ∧ lB i ≤ n + δ
  have hindA : ∀ z, FiniteDesign.ind (thresholdArm clus J lA i b) z
      = if z c₀ = b ∧ PA (J'.filter fun c => z c = b).card then 1 else 0 := fun z => by
    unfold FiniteDesign.ind thresholdArm
    refine if_congr (and_congr_right fun hz => ?_) rfl rfl
    rw [hcount z hz]
  have hindB : ∀ z, FiniteDesign.ind (thresholdArm clus J lB i b) z
      = (if z c₀ = b ∧ PA (J'.filter fun c => z c = b).card then 1 else 0)
        + if z c₀ = b ∧ PR (J'.filter fun c => z c = b).card then 1 else 0 := fun z => by
    have hiff : ∀ l : U → ℕ, thresholdArm clus J l i b z ↔
        z c₀ = b ∧ l i ≤ (J'.filter fun c => z c = b).card + δ := fun l =>
      and_congr_right fun hz => by rw [hcount z hz]
    have hz' := hAB z
    rw [hiff lA, hiff lB] at hz'
    simp only [FiniteDesign.ind, hiff lB]
    by_cases hz : z c₀ = b
    · by_cases hA : lA i ≤ (J'.filter fun c => z c = b).card + δ
      · simp [hz, PA, PR, hA, (hz' ⟨hz, hA⟩).2]
      · simp only [hz, PA, PR, hA, true_and, and_false, not_false_eq_true, ite_false, zero_add]
    · simp [hz]
  -- The weights of the two events, as functions of the coins in `J'`.
  let v : ∀ (P : ℕ → Prop) [DecidablePred P], ({c // c ∈ J'} → Bool) → ℝ :=
    fun P _ x => if P (matchCount b x) then ∏ j, armProb p (x j) else 0
  have hv0 : ∀ (P : ℕ → Prop) [DecidablePred P] x, 0 ≤ v P x := fun P _ x => by
    simp only [v]
    split_ifs
    · exact Finset.prod_nonneg fun _ _ => (armProb_pos p hp0 hp1 _).le
    · exact le_rfl
  have hvperm : ∀ (P : ℕ → Prop) [DecidablePred P] (σ : Equiv.Perm {c // c ∈ J'}) x,
      v P (fun j => x (σ j)) = v P x := fun P _ σ x => by
    simp only [v, matchCount_comp]
    rw [Equiv.prod_comp σ fun j => armProb p (x j)]
  have hE : ∀ (P : ℕ → Prop) [DecidablePred P] (h : (C → Bool) → ℝ),
      D.E (fun z => (if z c₀ = b ∧ P (J'.filter fun c => z c = b).card then 1 else 0) * h z)
        = ∑ x, v P x * sumOutside J' c₀ (armProb p) b h x := fun P _ h => by
    unfold FiniteDesign.E
    simp only [hD, design_p_eq]
    exact sum_split J' c₀ (armProb p) b P h
  set g := sumOutside J' c₀ (armProb p) b f
  set q := sumOutside J' c₀ (armProb p) b (fun _ => 1) fun _ => b
  have hq : ∀ x, sumOutside J' c₀ (armProb p) b (fun _ => 1) x = q := fun x =>
    sumOutside_one J' c₀ hc₀ _ b _ _
  have hq0 : 0 ≤ q := Finset.sum_nonneg fun u _ => mul_nonneg
    (Finset.prod_nonneg fun _ _ => (armProb_pos p hp0 hp1 _).le) (by split_ifs <;> norm_num)
  have hPr : ∀ (P : ℕ → Prop) [DecidablePred P],
      D.E (fun z => if z c₀ = b ∧ P (J'.filter fun c => z c = b).card then (1 : ℝ) else 0)
        = (∑ x, v P x) * q := fun P _ => by
    have h := hE P fun _ => 1
    simp only [mul_one, hq] at h
    rw [h, Finset.sum_mul]
  have hcross := sum_threshold_cross b (v PR) (v PA) g (hv0 PR) (hv0 PA) (hvperm PR)
    (hvperm PA) (fun x x' hx hx' => by
      have h1 : PR (matchCount b x) := by
        by_contra hn; exact hx (ite_eq_right hn)
      have h2 : PA (matchCount b x') := by
        by_contra hn; exact hx' (ite_eq_right hn)
      simp only [PR, PA] at h1 h2
      omega)
    (sumOutside_armMonotone J' c₀ hc₀ (armProb p) (fun a => (armProb_pos p hp0 hp1 a).le) b f hf)
  have hApos : 0 < D.Pr (thresholdArm clus J lA i b) :=
    pr_pos_of_const p hp0 hp1 b _ ⟨rfl, by simpa using hl⟩
  have hBpos : 0 < D.Pr (thresholdArm clus J lB i b) :=
    pr_pos_of_const p hp0 hp1 b _ (hAB _ ⟨rfl, by simpa using hl⟩)
  have hPA : D.Pr (thresholdArm clus J lA i b) = (∑ x, v PA x) * q := by
    rw [FiniteDesign.Pr, D.E_congr hindA, hPr PA]
  have hPB : D.Pr (thresholdArm clus J lB i b) = (∑ x, v PA x) * q + (∑ x, v PR x) * q := by
    rw [FiniteDesign.Pr, D.E_congr hindB, FiniteDesign.E_add, hPr PA, hPr PR]
  have hfA : D.E (fun z => FiniteDesign.ind (thresholdArm clus J lA i b) z * f z)
      = ∑ x, v PA x * g x := by
    rw [D.E_congr fun z => by rw [hindA z], hE PA f]
  have hfB : D.E (fun z => FiniteDesign.ind (thresholdArm clus J lB i b) z * f z)
      = (∑ x, v PA x * g x) + ∑ x, v PR x * g x := by
    rw [D.E_congr fun z => by rw [hindB z, add_mul], FiniteDesign.E_add, hE PA f, hE PR f]
  unfold condE
  rw [div_le_div_iff₀ hBpos hApos, hfA, hfB, hPA, hPB]
  nlinarith [mul_le_mul_of_nonneg_right hcross hq0]

end Threshold

/-! ### From conditional means to the bias of the estimand -/

section Bias

variable {U C : Type*} [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C]

omit [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C] in
lemma armMonotone_true (clus : U → C) (f : (U → Bool) → ℝ) (hf : Monotone f) :
    ArmMonotone true fun z : C → Bool => f (lift clus z) := by
  intro z z' h
  refine hf fun i => ?_
  have := h (clus i)
  simp only [lift]
  cases hz : z (clus i)
  · exact Bool.false_le _
  · rw [this hz]

omit [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C] in
lemma armMonotone_false (clus : U → C) (f : (U → Bool) → ℝ) (hf : Monotone f) :
    ArmMonotone false fun z : C → Bool => -f (lift clus z) := by
  intro z z' h
  refine neg_le_neg (hf fun i => ?_)
  have := h (clus i)
  simp only [lift]
  cases hz : z (clus i)
  · rw [this hz]
  · exact Bool.le_true _

lemma condE_neg {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω) (A : Ω → Prop) [DecidablePred A]
    (f : Ω → ℝ) : condE D A (fun z => -f z) = -condE D A f := by
  unfold condE
  rw [← neg_div, ← FiniteDesign.E_neg]
  simp only [mul_neg]

/-- [Exposure `GA` is closer to global treatment than `GB`](goal) under a design: for every unit
and arm `b`, and every function that increases with the clusters in arm `b`, the conditional mean
given `GA` lies between the one given `GB` and the value at global assignment to `b`. -/
def CloserToGlobal (D : FiniteDesign (C → Bool)) (GA GB : U → Bool → (C → Bool) → Prop)
    [∀ i b, DecidablePred (GA i b)] [∀ i b, DecidablePred (GB i b)] : Prop :=
  ∀ i b (f : (C → Bool) → ℝ), ArmMonotone b f →
    condE D (GB i b) f ≤ condE D (GA i b) f ∧ condE D (GA i b) f ≤ f fun _ => b

omit [DecidableEq U] in
lemma abs_bias_exposure_le_of_monotone (D : FiniteDesign (C → Bool)) (clus : U → C)
    (GA GB : U → Bool → (C → Bool) → Prop) [∀ i b, DecidablePred (GA i b)]
    [∀ i b, DecidablePred (GB i b)] (h : CloserToGlobal D GA GB) (μ : U → (U → Bool) → ℝ)
    (hμ : ∀ i, Monotone (μ i)) :
    |tauExposure D clus μ GA - gate μ| ≤ |tauExposure D clus μ GB - gate μ| := by
  have hform : ∀ (G : U → Bool → (C → Bool) → Prop) [∀ i b, DecidablePred (G i b)],
      tauExposure D clus μ G - gate μ = (1 / (Fintype.card U : ℝ)) *
        ∑ i, ((condE D (G i true) (fun z => μ i (lift clus z))
          - condE D (G i false) fun z => μ i (lift clus z))
          - (μ i (fun _ => true) - μ i fun _ => false)) := fun G _ => by
    rw [tauExposure, muExposure, muExposure, gate, ← mul_sub, ← mul_sub,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  have hN : 0 ≤ 1 / (Fintype.card U : ℝ) := by positivity
  have ht : ∀ i, _ := fun i => h i true _ (armMonotone_true clus (μ i) (hμ i))
  have hc : ∀ i, _ := fun i => h i false _ (armMonotone_false clus (μ i) (hμ i))
  simp only [condE_neg, neg_le_neg_iff] at hc
  have ht' : ∀ i, condE D (GA i true) (fun z => μ i (lift clus z)) ≤ μ i fun _ => true :=
    fun i => (ht i).2
  have hc' : ∀ i, μ i (fun _ => false) ≤ condE D (GA i false) fun z => μ i (lift clus z) :=
    fun i => (hc i).2
  have hle : tauExposure D clus μ GB - gate μ ≤ tauExposure D clus μ GA - gate μ := by
    rw [hform, hform]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hN
    linarith [(ht i).1, (hc i).1]
  have h0 : tauExposure D clus μ GA - gate μ ≤ 0 := by
    rw [hform]
    refine mul_nonpos_of_nonneg_of_nonpos hN (Finset.sum_nonpos fun i _ => ?_)
    linarith [ht' i, hc' i]
  rw [abs_of_nonpos h0, abs_of_nonpos (hle.trans h0)]
  linarith

omit [DecidableEq U] in
/-- If [`GA` is closer to global treatment than `GB`](hyp:h) and [the responses are all increasing
or all decreasing in the assignment](hyp:hμ), then [`GA` has no larger absolute bias for the
average treatment effect](goal). -/
theorem abs_bias_exposure_le (D : FiniteDesign (C → Bool)) (clus : U → C)
    (GA GB : U → Bool → (C → Bool) → Prop) [∀ i b, DecidablePred (GA i b)]
    [∀ i b, DecidablePred (GB i b)] (h : CloserToGlobal D GA GB) (μ : U → (U → Bool) → ℝ)
    (hμ : (∀ i, Monotone (μ i)) ∨ ∀ i, Antitone (μ i)) :
    |tauExposure D clus μ GA - gate μ| ≤ |tauExposure D clus μ GB - gate μ| := by
  rcases hμ with hμ | hμ
  · exact abs_bias_exposure_le_of_monotone D clus GA GB h μ hμ
  · have hneg := abs_bias_exposure_le_of_monotone D clus GA GB h (fun i d => -μ i d)
      fun i => (hμ i).neg
    have hτ : ∀ (G : U → Bool → (C → Bool) → Prop) [∀ i b, DecidablePred (G i b)],
        tauExposure D clus (fun i d => -μ i d) G - gate (fun i d => -μ i d)
          = -(tauExposure D clus μ G - gate μ) := fun G _ => by
      simp only [tauExposure, muExposure, gate, condE_neg, Finset.sum_neg_distrib,
        Finset.sum_sub_distrib]
      ring
    rwa [hτ, hτ, abs_neg, abs_neg] at hneg

omit [DecidableEq U] in
/-- **Corollary A.2.** Under [Bernoulli(`p`) cluster randomization](hyp:hp0,hp1), let `lA` and
`lB` be thresholds on the number of matching clusters in the same sets `J i`, with [the `lA`
exposure more restrictive for every unit and arm](hyp:hAB) and [attainable](hyp:hl). If [the
responses are all increasing or all decreasing in the assignment](hyp:hμ), then [the more
restrictive exposure has no larger absolute bias](goal). -/
theorem abs_bias_threshold_le (clus : U → C) (J : U → Finset C) (lA lB : U → ℕ)
    (hAB : ∀ i b z, thresholdArm clus J lA i b z → thresholdArm clus J lB i b z)
    (hl : ∀ i, lA i ≤ (J i).card) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (μ : U → (U → Bool) → ℝ) (hμ : (∀ i, Monotone (μ i)) ∨ ∀ i, Antitone (μ i)) :
    |tauExposure (design (C := C) p hp0.le hp1.le) clus μ (thresholdArm clus J lA) - gate μ|
      ≤ |tauExposure (design (C := C) p hp0.le hp1.le) clus μ (thresholdArm clus J lB)
          - gate μ| :=
  abs_bias_exposure_le _ clus _ _ (fun i b f hf =>
    ⟨condE_threshold_le clus J lA lB i b (hAB i b) (hl i) p hp0 hp1 f hf,
      condE_le_const _ _ f _ (fun z => hf z _ fun _ _ => rfl)
        (pr_pos_of_const p hp0 hp1 b _ ⟨rfl, by simpa using hl i⟩)⟩) μ hμ

/-- **Theorem 2.2.** Under [independent Bernoulli(`p`) assignment](hyp:hp0,hp1), let `lA` and `lB`
be thresholds on the number of units of the same sets `J i` that match the global treatment, with
[the `lA` exposure more restrictive for every unit and arm](hyp:hAB) and [attainable](hyp:hl). If
[the responses are all increasing or all decreasing in the assignment](hyp:hμ), then [the more
restrictive exposure has no larger absolute bias](goal). -/
theorem abs_bias_threshold_le_indep (J : U → Finset U) (lA lB : U → ℕ)
    (hAB : ∀ i b z, thresholdArm id J lA i b z → thresholdArm id J lB i b z)
    (hl : ∀ i, lA i ≤ (J i).card) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (μ : U → (U → Bool) → ℝ) (hμ : (∀ i, Monotone (μ i)) ∨ ∀ i, Antitone (μ i)) :
    |tauExposure (design (C := U) p hp0.le hp1.le) id μ (thresholdArm id J lA) - gate μ|
      ≤ |tauExposure (design (C := U) p hp0.le hp1.le) id μ (thresholdArm id J lB) - gate μ| :=
  abs_bias_threshold_le id J lA lB hAB hl p hp0 hp1 μ hμ

end Bias

/-! ### The fractional neighborhood exposure under cluster randomization -/

section Neighborhood

variable {U C : Type*} [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C]

/-- The [neighborhood exposure (FNTR) under cluster randomization](goal): unit `i`'s cluster is in
arm `b`, and at least [`l i`](hyp:l) of its [neighbors `N i`](hyp:N), counted as units, are. -/
def nbrArm (clus : U → C) (N : U → Finset U) (l : U → ℕ) (i : U) (b : Bool)
    (z : C → Bool) : Prop :=
  z (clus i) = b ∧ l i ≤ ((N i).filter fun j => z (clus j) = b).card

instance (clus : U → C) (N : U → Finset U) (l : U → ℕ) (i : U) (b : Bool) :
    DecidablePred (nbrArm clus N l i b) := fun _ => by
  unfold nbrArm; infer_instance

/-- Conditioning on one coin: under [Bernoulli(`p`)](hyp:hp0,hp1) randomization, [the mean of `h` on
the event that cluster `c₀` is in arm `b`](goal) is that arm's probability times the mean of `h`
when the coin of `c₀` always lands on `b`. -/
lemma E_own_mul (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (c₀ : C) (b : Bool) (h : (C → Bool) → ℝ)
    (p' : C → ℝ) (hp' : p' = Function.update (fun _ => p) c₀ (if b = true then 1 else 0))
    (h0 : ∀ c, 0 ≤ p' c) (h1 : ∀ c, p' c ≤ 1) :
    (design (C := C) p hp0.le hp1.le).E (fun z => (if z c₀ = b then 1 else 0) * h z)
      = armProb p b * (clusterDesign p' h0 h1).E h := by
  unfold FiniteDesign.E
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [design_p_eq]
  simp only [clusterDesign, bernoulliDesign, prodDesign_p, coinDesign]
  rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ c₀),
    ← Finset.mul_prod_erase univ (fun c => cond (z c) (p' c) (1 - p' c)) (Finset.mem_univ c₀)]
  have hrest : ∏ c ∈ univ.erase c₀, cond (z c) (p' c) (1 - p' c)
      = ∏ c ∈ univ.erase c₀, armProb p (z c) := by
    refine Finset.prod_congr rfl fun c hc => ?_
    rw [hp', Function.update_of_ne (Finset.ne_of_mem_erase hc)]
    cases z c <;> simp [armProb]
  rw [hrest, hp', Function.update_self]
  cases b <;> cases z c₀ <;> simp [armProb] <;> ring

omit [Fintype U] [DecidableEq U] in
/-- **A neighborhood exposure is closer to global treatment than ITR**, under [Bernoulli(`p`)
cluster randomization](hyp:hp0,hp1) with [attainable thresholds](hyp:hl): given the unit's own
arm, the exposure event and the outcome move together with the other clusters, so Harris's
inequality applies. -/
theorem nbrArm_closerToGlobal (clus : U → C) (N : U → Finset U) (l : U → ℕ)
    (hl : ∀ i, l i ≤ (N i).card) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    CloserToGlobal (design (C := C) p hp0.le hp1.le) (nbrArm clus N l) (ownArm clus) := by
  intro i b f hf
  set D := design (C := C) p hp0.le hp1.le
  have hpos : 0 < D.Pr (nbrArm clus N l i b) :=
    pr_pos_of_const p hp0 hp1 b _ ⟨rfl, by simpa using hl i⟩
  refine ⟨?_, condE_le_const _ _ f _ (fun z => hf z _ fun _ _ => rfl) hpos⟩
  set p' : C → ℝ := Function.update (fun _ => p) (clus i) (if b = true then 1 else 0) with hp'
  have h0 : ∀ c, 0 ≤ p' c := fun c => by
    by_cases hc : c = clus i
    · subst hc; rw [hp', Function.update_self]; split_ifs <;> norm_num
    · rw [hp', Function.update_of_ne hc]; exact hp0.le
  have h1 : ∀ c, p' c ≤ 1 := fun c => by
    by_cases hc : c = clus i
    · subst hc; rw [hp', Function.update_self]; split_ifs <;> norm_num
    · rw [hp', Function.update_of_ne hc]; exact hp1.le
  let k : (C → Bool) → ℝ := fun z =>
    if l i ≤ ((N i).filter fun j => z (clus j) = b).card then 1 else 0
  have hk : ArmMonotone b k := by
    intro z z' h
    have hsub : ((N i).filter fun j => z (clus j) = b).card
        ≤ ((N i).filter fun j => z' (clus j) = b).card :=
      Finset.card_le_card fun j hj => by
        rw [Finset.mem_filter] at hj ⊢
        exact ⟨hj.1, h _ hj.2⟩
    by_cases h2 : l i ≤ ((N i).filter fun j => z (clus j) = b).card
    · simp [k, h2, h2.trans hsub]
    · simp only [k, h2, ite_false]; split_ifs <;> norm_num
  have harris : (clusterDesign p' h0 h1).E k * (clusterDesign p' h0 h1).E f
      ≤ (clusterDesign p' h0 h1).E fun z => k z * f z := by
    cases b
    · have hanti : ∀ g : (C → Bool) → ℝ, ArmMonotone false g → Antitone g := fun g hg z z' h =>
        hg _ _ fun c hc => by
          have := h c
          rw [hc] at this
          exact Bool.eq_false_of_le_false this
      have hcov := Deps.cov_nonneg_of_antitone p' h0 h1 (hanti k hk) (hanti f hf)
      rw [FiniteDesign.Cov_eq] at hcov
      linarith
    · have hmono : ∀ g : (C → Bool) → ℝ, ArmMonotone true g → Monotone g := fun g hg z z' h =>
        hg _ _ fun c hc => by
          have := h c
          rw [hc] at this
          exact Bool.eq_true_of_true_le this
      exact Deps.harris_design p' h0 h1 (hmono k hk) (hmono f hf)
  have hind : ∀ z, FiniteDesign.ind (nbrArm clus N l i b) z
      = (if z (clus i) = b then 1 else 0) * k z := fun z => by
    simp only [FiniteDesign.ind, nbrArm, k]
    by_cases h1 : z (clus i) = b <;>
      by_cases h2 : l i ≤ ((N i).filter fun j => z (clus j) = b).card <;> simp [h1, h2]
  have hw := armProb_pos p hp0 hp1 b
  have hE := fun h => E_own_mul p hp0 hp1 (clus i) b h p' hp' h0 h1
  have hPown : D.Pr (ownArm clus i b) = armProb p b := by
    have h := hE fun _ => 1
    simp only [mul_one, FiniteDesign.E_const] at h
    exact h
  have hPn : D.Pr (nbrArm clus N l i b) = armProb p b * (clusterDesign p' h0 h1).E k := by
    rw [FiniteDesign.Pr, D.E_congr hind, hE k]
  have hNn : D.E (fun z => FiniteDesign.ind (nbrArm clus N l i b) z * f z)
      = armProb p b * (clusterDesign p' h0 h1).E fun z => k z * f z := by
    rw [← hE fun z => k z * f z]
    exact D.E_congr fun z => by rw [hind]; ring
  have hNo : D.E (fun z => FiniteDesign.ind (ownArm clus i b) z * f z)
      = armProb p b * (clusterDesign p' h0 h1).E f := hE f
  have hkpos : 0 < (clusterDesign p' h0 h1).E k := by
    rw [hPn] at hpos
    exact (mul_pos_iff_of_pos_left hw).mp hpos
  unfold condE
  rw [hPown, hNo, hPn, hNn, mul_div_cancel_left₀ _ hw.ne', mul_div_mul_left _ _ hw.ne',
    le_div_iff₀ hkpos]
  linarith

omit [DecidableEq U] in
/-- **FNTR against ITR under cluster randomization.** With [responses all increasing or all
decreasing in the assignment](hyp:hμ) and [attainable thresholds](hyp:hl), [the neighborhood
exposure has no larger absolute bias than ITR](goal) under [Bernoulli(`p`) cluster
randomization](hyp:hp0,hp1). Corollary A.2 does not cover this comparison
(`nbr_not_threshold`). -/
theorem abs_bias_nbr_le_itr (clus : U → C) (N : U → Finset U) (l : U → ℕ)
    (hl : ∀ i, l i ≤ (N i).card) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (μ : U → (U → Bool) → ℝ) (hμ : (∀ i, Monotone (μ i)) ∨ ∀ i, Antitone (μ i)) :
    |tauExposure (design (C := C) p hp0.le hp1.le) clus μ (nbrArm clus N l) - gate μ|
      ≤ |tauExposure (design (C := C) p hp0.le hp1.le) clus μ (ownArm clus) - gate μ| :=
  abs_bias_exposure_le _ clus _ _ (nbrArm_closerToGlobal clus N l hl p hp0 hp1) μ hμ

/-- The clusters of the paper's Appendix A.3 example: the unit `0` alone in cluster `0`, ten
neighbors in cluster `1`, one in cluster `2`, and one (the paper's vertex `a`, unit `12`) in
cluster `3`. -/
def exClus : Fin 13 → Fin 4 := fun j =>
  if j.val = 0 then 0 else if j.val ≤ 10 then 1 else if j.val = 11 then 2 else 3

/-- In that example unit `0` neighbors every other unit. -/
def exNbr : Fin 13 → Finset (Fin 13) := fun i => univ.erase i

lemma ex_nbr_two : ∀ z : Fin 4 → Bool, nbrArm exClus exNbr (fun _ => 2) 0 true z ↔
    z 0 = true ∧ (z 1 = true ∨ (z 2 = true ∧ z 3 = true)) := by
  decide

lemma ex_nbr_three : ∀ z : Fin 4 → Bool, nbrArm exClus exNbr (fun _ => 3) 0 true z ↔
    z 0 = true ∧ z 1 = true := by
  decide

/-- **FNTR is not a cluster-level threshold exposure.** In the paper's own example, with at least
two matching neighbors required, [no set `J` of clusters and no threshold `l` give the same
event](goal): treating the large cluster suffices, neither small one does, and both together do. -/
theorem nbr_not_threshold :
    ¬ ∃ (J : Fin 13 → Finset (Fin 4)) (l : Fin 13 → ℕ), ∀ z,
      nbrArm exClus exNbr (fun _ => 2) 0 true z ↔ thresholdArm exClus J l 0 true z := by
  rintro ⟨J, l, h⟩
  have key : ∀ S : Finset (Fin 4),
      min (S.filter fun c => (![true, true, false, false] : Fin 4 → Bool) c = true).card
          (S.filter fun c => (![true, false, true, true] : Fin 4 → Bool) c = true).card
        ≤ max (S.filter fun c => (![true, false, true, false] : Fin 4 → Bool) c = true).card
          (S.filter fun c => (![true, false, false, true] : Fin 4 → Bool) c = true).card := by
    decide
  have hX : l 0 ≤ ((J 0).filter fun c =>
      (![true, true, false, false] : Fin 4 → Bool) c = true).card :=
    ((h ![true, true, false, false]).mp ((ex_nbr_two _).mpr (by decide))).2
  have hYW : l 0 ≤ ((J 0).filter fun c =>
      (![true, false, true, true] : Fin 4 → Bool) c = true).card :=
    ((h ![true, false, true, true]).mp ((ex_nbr_two _).mpr (by decide))).2
  have hY : ¬ l 0 ≤ ((J 0).filter fun c =>
      (![true, false, true, false] : Fin 4 → Bool) c = true).card := fun hc =>
    absurd ((ex_nbr_two _).mp ((h ![true, false, true, false]).mpr ⟨rfl, hc⟩)) (by decide)
  have hW : ¬ l 0 ≤ ((J 0).filter fun c =>
      (![true, false, false, true] : Fin 4 → Bool) c = true).card := fun hc =>
    absurd ((ex_nbr_two _).mp ((h ![true, false, false, true]).mpr ⟨rfl, hc⟩)) (by decide)
  have hk := key (J 0)
  omega

/-- **The paper's counterexample.** In the same example let `Y₀ = 1` when units `0` and `12` are
both treated, and `0` otherwise, at `p = 1/2`: [requiring three matching neighbors gives
`E[Y₀ ∣ A] = 1/2`, and requiring two gives `E[Y₀ ∣ B] = 3/5`](goal), against `1` under global
treatment. The more restrictive neighborhood exposure is further from the truth. -/
theorem nbr_restrictive_counterexample :
    let D := design (C := Fin 4) (1 / 2) (by norm_num) (by norm_num)
    let Y : (Fin 13 → Bool) → ℝ := fun d => if d 0 = true ∧ d 12 = true then 1 else 0
    condE D (nbrArm exClus exNbr (fun _ => 3) 0 true) (fun z => Y (lift exClus z)) = 1 / 2 ∧
      condE D (nbrArm exClus exNbr (fun _ => 2) 0 true) (fun z => Y (lift exClus z)) = 3 / 5 ∧
      Y (fun _ => true) = 1 := by
  intro D Y
  have hY : ∀ z : Fin 4 → Bool, Y (lift exClus z) = if z 0 = true ∧ z 3 = true then 1 else 0 :=
    fun z => rfl
  have hE : ∀ h : (Fin 4 → Bool) → ℝ, D.E h = (1 / 16) * ∑ z, h z := fun h => by
    unfold FiniteDesign.E
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [design_p_eq]
    have : ∀ a, armProb (1 / 2) a = 1 / 2 := fun a => by cases a <;> norm_num [armProb]
    simp only [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  have hcond : ∀ (l : Fin 13 → ℕ) (P : (Fin 4 → Bool) → Prop) [DecidablePred P],
      (∀ z, nbrArm exClus exNbr l 0 true z ↔ P z) →
      condE D (nbrArm exClus exNbr l 0 true) (fun z => Y (lift exClus z))
        = ((univ.filter fun z : Fin 4 → Bool => P z ∧ z 0 = true ∧ z 3 = true).card : ℝ)
          / (univ.filter fun z : Fin 4 → Bool => P z).card := fun l P _ hP => by
    have hi : ∀ z, FiniteDesign.ind (nbrArm exClus exNbr l 0 true) z = if P z then 1 else 0 :=
      fun z => if_congr (hP z) rfl rfl
    have hm : ∀ z, FiniteDesign.ind (nbrArm exClus exNbr l 0 true) z * Y (lift exClus z)
        = if P z ∧ z 0 = true ∧ z 3 = true then 1 else 0 := fun z => by
      rw [hi, hY]
      by_cases h1 : P z <;> by_cases h2 : z 0 = true ∧ z 3 = true <;> simp [h1, h2]
    rw [condE, FiniteDesign.Pr, D.E_congr hm, D.E_congr hi, hE, hE, Finset.sum_boole,
      Finset.sum_boole, mul_div_mul_left _ _ (by norm_num)]
  refine ⟨?_, ?_, by simp [Y]⟩
  · rw [hcond _ _ ex_nbr_three,
      show (univ.filter fun z : Fin 4 → Bool =>
        (z 0 = true ∧ z 1 = true) ∧ z 0 = true ∧ z 3 = true).card = 2 by decide,
      show (univ.filter fun z : Fin 4 → Bool => z 0 = true ∧ z 1 = true).card = 4 by decide]
    norm_num
  · rw [hcond _ _ ex_nbr_two,
      show (univ.filter fun z : Fin 4 → Bool => (z 0 = true ∧ (z 1 = true ∨ (z 2 = true ∧
        z 3 = true))) ∧ z 0 = true ∧ z 3 = true).card = 3 by decide,
      show (univ.filter fun z : Fin 4 → Bool => z 0 = true ∧ (z 1 = true ∨ (z 2 = true ∧
        z 3 = true))).card = 5 by decide]
    norm_num

end Neighborhood

end EcklesKarrerUgander
end ExperimentLib
