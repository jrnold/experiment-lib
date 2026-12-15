/-
M18g: randomizing the clustering need not reduce the HT variance (Ugander & Yin 2023, Figure 1
and §3; arXiv:2009.02297).

Figure 1 counts only the inverse-probability terms `∑ᵢ 1/πᵢ` of the HT variance, and those do
fall under averaging (`sum_div_expProb_mixDesign_le`). The cross terms need not: when the
clusterings are correlated across the whole graph, the mixture adds the between-clustering
variance `Var_θ E[Ŷ | θ]` (`var_mixDesign_ge`), which does not shrink with `n`.

`mixing_counterexample`: on `m` disjoint edges, mix (with probability 1/2 each) the clustering
into edges, where every unit has `π = 1/2`, with the clustering into singletons, where every unit
has `π = 1/4`. With `Yᵢ(1) = 1` and `p = 1/2`, the two GCR designs have `Var Ŷ¹ = 1/m` and `3/m`,
but the RGCR mixture has `Var Ŷ¹ ≥ 1/9` for every `m`; so it exceeds their average for `m ≥ 19`
and both of them for `m ≥ 28`. 1-hop-max avoids this through local dependence (Lemma B.6).
-/
module

public import ExperimentLib.Papers.UganderYin.UganderYin
@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased
open ExperimentLib.Statistics.DesignBased (uniformDesign E_uniformDesign)

namespace ExperimentLib

namespace Mixing

variable (m : ℕ)

/-- [`m` disjoint edges](goal): unit `(e, b)` is joined to `(e, !b)`. -/
def edges : Graph (Fin m × Bool) where
  N u := {(u.1, !u.2)}
  symm u v := by
    simp only [Finset.mem_singleton]
    constructor <;> rintro rfl <;> simp
  irrefl u := by simp [Prod.ext_iff]

/-- The partner of a unit. -/
def partner (u : Fin m × Bool) : Fin m × Bool := (u.1, !u.2)

lemma partner_ne (u : Fin m × Bool) : partner m u ≠ u := by simp [partner, Prod.ext_iff]

lemma cnbhd_edges (u : Fin m × Bool) : (edges m).cnbhd u = {u, partner m u} := rfl

/-- The clustering into edges (labeled by the `false` end). -/
def pairClus (u : Fin m × Bool) : Fin m × Bool := (u.1, false)

/-- The two clusterings: edges (`true`) and singletons (`false`). -/
def clus (θ : Bool) : Fin m × Bool → Fin m × Bool := if θ then pairClus m else id

lemma clusSet_pair (u : Fin m × Bool) : clusSet (edges m) (pairClus m) u = {(u.1, false)} := by
  simp [clusSet, cnbhd_edges, pairClus, partner, Finset.image_insert]

lemma clusSet_id (u : Fin m × Bool) : clusSet (edges m) id u = {u, partner m u} := by
  simp [clusSet, cnbhd_edges]

lemma card_clusSet_pair (u : Fin m × Bool) : (clusSet (edges m) (pairClus m) u).card = 1 := by
  rw [clusSet_pair]; rfl

lemma card_clusSet_id (u : Fin m × Bool) : (clusSet (edges m) id u).card = 2 := by
  rw [clusSet_id, Finset.card_pair (partner_ne m u).symm]

lemma card_union_pair (u v : Fin m × Bool) :
    (clusSet (edges m) (pairClus m) u ∪ clusSet (edges m) (pairClus m) v).card
      = if v = partner m u ∨ v = u then 1 else 2 := by
  rw [clusSet_pair, clusSet_pair]
  by_cases h : u.1 = v.1
  · have : v = partner m u ∨ v = u := by
      rcases u with ⟨e, b⟩; rcases v with ⟨e', b'⟩
      simp only [partner, Prod.mk.injEq] at h ⊢
      subst h; cases b <;> cases b' <;> simp
    rw [if_pos this, h, Finset.union_self]; rfl
  · have : ¬ (v = partner m u ∨ v = u) := by
      rintro (rfl | rfl) <;> simp [partner] at h
    rw [if_neg this, Finset.card_union_of_disjoint (by simp [Prod.ext_iff, h])]; rfl

lemma card_union_id (u v : Fin m × Bool) :
    (clusSet (edges m) id u ∪ clusSet (edges m) id v).card
      = if v = partner m u ∨ v = u then 2 else 4 := by
  rw [clusSet_id, clusSet_id]
  by_cases h : u.1 = v.1
  · have : v = partner m u ∨ v = u := by
      rcases u with ⟨e, b⟩; rcases v with ⟨e', b'⟩
      simp only [partner, Prod.mk.injEq] at h ⊢
      subst h; cases b <;> cases b' <;> simp
    rw [if_pos this]
    rcases this with rfl | rfl
    · rw [show partner m (partner m u) = u by simp [partner],
        Finset.pair_comm (partner m u) u, Finset.union_self,
        Finset.card_pair (partner_ne m u).symm]
    · rw [Finset.union_self, Finset.card_pair (partner_ne m v).symm]
  · have : ¬ (v = partner m u ∨ v = u) := by
      rintro (rfl | rfl) <;> simp [partner] at h
    rw [if_neg this, Finset.card_union_of_disjoint (by simp [partner, Prod.ext_iff, Ne.symm h]),
      Finset.card_pair (partner_ne m u).symm, Finset.card_pair (partner_ne m v).symm]

/-- GCR with the fixed clustering `c` at `p = 1/2`. -/
noncomputable abbrev gcr : FiniteDesign (Fin m × Bool → Bool) :=
  design (C := Fin m × Bool) (1 / 2) (by norm_num) (by norm_num)

/-- **Exact GCR variance** for a clustering in which every unit meets `s` clusters, partners meet
`s` jointly and other pairs are independent: `Var Ŷ¹ = 2(2^s − 1)/n`. -/
lemma var_gcr (c : Fin m × Bool → Fin m × Bool) (hm : 0 < m) (s : ℕ)
    (hs : ∀ u, (clusSet (edges m) c u).card = s)
    (hu : ∀ u v, (clusSet (edges m) c u ∪ clusSet (edges m) c v).card
      = if v = partner m u ∨ v = u then s else 2 * s) :
    (gcr m).Var (hatY (gcr m) (lift c) (fullExp (edges m) true) fun _ => 1)
      = 2 * (2 ^ s - 1) / (2 * m) := by
  have hπ : ∀ u, expProb (gcr m) (lift c) (fullExp (edges m) true) u = (1 / 2) ^ s := fun u => by
    rw [expProb_fullExp_true, hs]
  set r : ℝ := (1 / 2) ^ s with hrdef
  have hr0 : r ≠ 0 := by positivity
  have hr : r * 2 ^ s = 1 := by rw [hrdef, ← mul_pow]; norm_num
  have hπ0 : ∀ u, expProb (gcr m) (lift c) (fullExp (edges m) true) u ≠ 0 := fun u => by
    rw [hπ]; exact hr0
  rw [var_hatY _ _ _ _ hπ0, ← Finset.sum_add_distrib]
  have hrow : ∀ u, (1 - expProb (gcr m) (lift c) (fullExp (edges m) true) u)
        / expProb (gcr m) (lift c) (fullExp (edges m) true) u * 1 ^ 2
      + ∑ v ∈ Finset.univ.erase u,
          (jointProb (gcr m) (lift c) (fullExp (edges m) true) (fullExp (edges m) true) u v
            - expProb (gcr m) (lift c) (fullExp (edges m) true) u
              * expProb (gcr m) (lift c) (fullExp (edges m) true) v)
          / (expProb (gcr m) (lift c) (fullExp (edges m) true) u
              * expProb (gcr m) (lift c) (fullExp (edges m) true) v) * 1 * 1
      = 2 * (2 ^ s - 1) := by
    intro u
    have hterm : ∀ v ∈ Finset.univ.erase u,
        (jointProb (gcr m) (lift c) (fullExp (edges m) true) (fullExp (edges m) true) u v
            - expProb (gcr m) (lift c) (fullExp (edges m) true) u
              * expProb (gcr m) (lift c) (fullExp (edges m) true) v)
          / (expProb (gcr m) (lift c) (fullExp (edges m) true) u
              * expProb (gcr m) (lift c) (fullExp (edges m) true) v) * 1 * 1
        = if v = partner m u then (2 : ℝ) ^ s - 1 else 0 := by
      intro v hv
      have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
      rw [jointProb_fullExp_true_true, hu, hπ, hπ, mul_one, mul_one]
      by_cases hvp : v = partner m u
      · rw [if_pos (Or.inl hvp), if_pos hvp, ← hrdef, div_eq_iff (mul_ne_zero hr0 hr0)]
        linear_combination (-r) * hr
      · rw [if_neg (by tauto), if_neg hvp,
          show (1 / 2 : ℝ) ^ (2 * s) = r * r by rw [hrdef, two_mul, pow_add]]
        simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.univ.erase u),
      if_pos (Finset.mem_erase.mpr ⟨partner_ne m u, Finset.mem_univ _⟩), hπ,
      one_pow, mul_one, sub_div, div_self hr0,
      show 1 / r = 2 ^ s by rw [eq_comm, eq_div_iff hr0, mul_comm, hr]]
    ring
  rw [Finset.sum_congr rfl fun u _ => hrow u, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
  push_cast
  have : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp

/-- **GCR on the edges**: `Var Ŷ¹ = 1/m`. -/
theorem var_gcr_pair (hm : 0 < m) :
    (gcr m).Var (hatY (gcr m) (lift (pairClus m)) (fullExp (edges m) true) fun _ => 1)
      = 1 / m := by
  rw [var_gcr m _ hm 1 (card_clusSet_pair m) (fun u v => by rw [card_union_pair])]
  have : (0 : ℝ) < m := by exact_mod_cast hm
  rw [div_eq_div_iff (by positivity) (by positivity)]; ring

/-- **GCR on the singletons**: `Var Ŷ¹ = 3/m`. -/
theorem var_gcr_single (hm : 0 < m) :
    (gcr m).Var (hatY (gcr m) (lift id) (fullExp (edges m) true) fun _ => 1) = 3 / m := by
  rw [var_gcr m _ hm 2 (card_clusSet_id m) (fun u v => by rw [card_union_id])]
  have : (0 : ℝ) < m := by exact_mod_cast hm
  rw [div_eq_div_iff (by positivity) (by positivity)]; ring

/-- The RGCR design mixing the two clusterings with probability 1/2 each. -/
noncomputable abbrev rgcr : FiniteDesign (Bool × (Fin m × Bool → Bool)) :=
  mixDesign (uniformDesign Bool) fun _ => gcr m

/-- Its unit assignment. -/
def assign (x : Bool × (Fin m × Bool → Bool)) : Fin m × Bool → Bool := lift (clus m x.1) x.2

lemma condProb (θ : Bool) (u : Fin m × Bool) :
    expProb (gcr m) (fun z => assign m (θ, z)) (fullExp (edges m) true) u
      = if θ then 1 / 2 else 1 / 4 := by
  cases θ
  · change expProb (gcr m) (lift id) _ u = _
    rw [expProb_fullExp_true, card_clusSet_id]; norm_num
  · change expProb (gcr m) (lift (pairClus m)) _ u = _
    rw [expProb_fullExp_true, card_clusSet_pair]; norm_num

lemma mixProb (u : Fin m × Bool) :
    expProb (rgcr m) (assign m) (fullExp (edges m) true) u = 3 / 8 := by
  rw [expProb_mixDesign, FiniteDesign.E_congr _ fun θ => condProb m θ u, E_uniformDesign,
    Fintype.sum_bool]
  simp [Fintype.card_bool]
  norm_num

/-- **Mixing two clusterings can raise the HT variance, and keep it from vanishing.** On `m ≥ 1`
disjoint edges with `Yᵢ(1) = 1` and `p = 1/2`, [RGCR mixing the edge clustering and the singleton
clustering has `Var Ŷ¹ ≥ 1/9`, while the two GCR designs have `Var Ŷ¹ = 1/m` and `3/m`](goal).
So the mixture's variance does not vanish as `m` grows. -/
theorem mixing_counterexample (hm : 0 < m) :
    1 / 9 ≤ (rgcr m).Var (hatY (rgcr m) (assign m) (fullExp (edges m) true) fun _ => 1) ∧
      (gcr m).Var (hatY (gcr m) (lift (pairClus m)) (fullExp (edges m) true) fun _ => 1)
        = 1 / m ∧
      (gcr m).Var (hatY (gcr m) (lift id) (fullExp (edges m) true) fun _ => 1) = 3 / m := by
  refine ⟨?_, var_gcr_pair m hm, var_gcr_single m hm⟩
  refine le_trans (le_of_eq ?_) (var_mixDesign_ge _ _ _)
  have hcond : ∀ θ, (gcr m).E
      (fun ω => hatY (rgcr m) (assign m) (fullExp (edges m) true) (fun _ => 1) (θ, ω))
      = if θ then 4 / 3 else 2 / 3 := by
    intro θ
    refine (E_hatY_mixDesign_cond (uniformDesign Bool) (fun _ => gcr m) (assign m)
      (fullExp (edges m) true) (fun _ => 1) θ).trans ?_
    simp only [condProb, mixProb, one_mul, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
    have : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    push_cast
    cases θ <;> simp <;> field_simp <;> norm_num
  rw [FiniteDesign.Var_congr _ hcond, FiniteDesign.Var_eq, E_uniformDesign, E_uniformDesign,
    Fintype.sum_bool, Fintype.sum_bool]
  simp [Fintype.card_bool]
  norm_num

/-- For [`m ≥ 19` edges](hyp:hm), [the RGCR variance exceeds the average of the two GCR
variances](goal) (it is at least `1/9`, the average is `2/m`). -/
theorem mixing_worse_than_average (hm : 19 ≤ m) :
    ((gcr m).Var (hatY (gcr m) (lift (pairClus m)) (fullExp (edges m) true) fun _ => 1)
        + (gcr m).Var (hatY (gcr m) (lift id) (fullExp (edges m) true) fun _ => 1)) / 2
      < (rgcr m).Var (hatY (rgcr m) (assign m) (fullExp (edges m) true) fun _ => 1) := by
  obtain ⟨h9, h1, h3⟩ := mixing_counterexample m (by omega)
  have hm' : (19 : ℝ) ≤ m := by exact_mod_cast hm
  have : (2 : ℝ) / m < 1 / 9 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  rw [h1, h3]
  have e : ((1 : ℝ) / m + 3 / m) / 2 = 2 / m := by ring
  linarith

/-- For [`m ≥ 28` edges](hyp:hm), [the RGCR variance exceeds both GCR variances](goal). -/
theorem mixing_worse_than_both (hm : 28 ≤ m) :
    (gcr m).Var (hatY (gcr m) (lift (pairClus m)) (fullExp (edges m) true) fun _ => 1)
        < (rgcr m).Var (hatY (rgcr m) (assign m) (fullExp (edges m) true) fun _ => 1) ∧
      (gcr m).Var (hatY (gcr m) (lift id) (fullExp (edges m) true) fun _ => 1)
        < (rgcr m).Var (hatY (rgcr m) (assign m) (fullExp (edges m) true) fun _ => 1) := by
  obtain ⟨h9, h1, h3⟩ := mixing_counterexample m (by omega)
  have hm' : (28 : ℝ) ≤ m := by exact_mod_cast hm
  have : (3 : ℝ) / m < 1 / 9 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  have : (1 : ℝ) / m < 1 / 9 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  exact ⟨by linarith, by linarith⟩

end Mixing

end ExperimentLib
