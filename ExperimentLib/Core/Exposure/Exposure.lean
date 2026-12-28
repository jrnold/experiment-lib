/-
Exposure conditions and the Horvitz–Thompson estimator under an exposure model.

Paper-independent definitions behind Ugander, Karrer, Backstrom & Kleinberg (2013), "Graph
cluster randomization: network exposure to multiple universes" (KDD 2013, arXiv:1305.6979),
§§2–3, in the framework of Aronow & Samii. Nothing here depends on clusters: the design is any
`FiniteDesign Ω` together with a map `a : Ω → U → Bool` giving the unit-level assignment.

* Exposure conditions on a `Graph` (§2): `threshExp` (a unit and at least `t i` of its
  neighbors receive condition `x`), with `fullExp`, `absExp` and `fracExp` as instances, and
  the core-type condition `coreExp`. The paper's neighborhoods are *closed* (`i` together with
  its neighbors, `Graph.cnbhd`); `Graph.N` is irreflexive, so the unit is always added
  explicitly.
* `htExp`: the HT estimator `(1/n) ∑ᵢ Yᵢ (1[σ¹ᵢ]/π¹ᵢ − 1[σ⁰ᵢ]/π⁰ᵢ)` (§3).
  `E_htExp`: unbiased for the global effect when the conditions are properly specified and the
  exposure probabilities are nonzero.
* Exact variance: `var_htExp` (all ordered pairs, including `i = j`), and the paper's
  decomposition (3)–(5): `var_htExp_decomp`, `var_hatY` (eq. 4), `cov_hatY` (eq. 5).
* `var_htExp_le`: a generic finite-sample upper bound from exposure-probability lower bounds, a
  bound on pairwise inflation `π_ij/(π_iπ_j)`, and dependency sets; `var_htExp_ge`: a lower
  bound under positive association. These carry the arguments of the paper's Propositions 4.3
  and 4.4 without any graph assumptions. (Proposition 3.3 uses `SignedVariance.lean` in the
  paper's folder, which needs no sign condition.)

`ExposureMapping.lean` shows that this two-condition model is an instance of Causalean's
exposure mappings (Aronow & Samii): `htExp_eq_htEffectObs`, `hatY_eq_htMean_true`.
-/
module

public import ExperimentLib.Core.Estimator
@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib

variable {U : Type*} [DecidableEq U]

namespace Graph

variable (G : Graph U)

/-- For [a graph](hyp:G) and [a unit](hyp:i), the [closed neighborhood](goal) `{i} ∪ N i`
(the paper's `B₁(i)` and the `i ∪ Nᵢ` of §3). -/
def cnbhd (i : U) : Finset U := insert i (G.N i)

/-- For [a graph](hyp:G) and [a unit](hyp:i), the [degree](goal) `|N i|` (unclamped). -/
def deg (i : U) : ℕ := (G.N i).card

lemma mem_cnbhd_self (i : U) : i ∈ G.cnbhd i := Finset.mem_insert_self _ _

lemma mem_cnbhd {i j : U} : j ∈ G.cnbhd i ↔ j = i ∨ j ∈ G.N i := Finset.mem_insert

lemma mem_cnbhd_comm {i j : U} : j ∈ G.cnbhd i ↔ i ∈ G.cnbhd j := by
  rw [mem_cnbhd, mem_cnbhd, G.symm i j]
  constructor <;> rintro (h | h)
  · exact Or.inl h.symm
  · exact Or.inr h
  · exact Or.inl h.symm
  · exact Or.inr h

lemma card_cnbhd (i : U) : (G.cnbhd i).card = G.deg i + 1 :=
  Finset.card_insert_of_notMem (G.irrefl i)

end Graph

/-! ### Exposure conditions (§2) -/

/-- For [a graph](hyp:G), [a condition](hyp:x), [an assignment](hyp:z) and [a unit](hyp:i),
the [number of `i`'s neighbors that receive condition `x`](goal). -/
def nbrCount (G : Graph U) (x : Bool) (z : U → Bool) (i : U) : ℕ :=
  ((G.N i).filter (fun j => z j = x)).card

lemma nbrCount_le_deg (G : Graph U) (x : Bool) (z : U → Bool) (i : U) :
    nbrCount G x z i ≤ G.deg i := Finset.card_filter_le _ _

/-- **Threshold neighborhood exposure.** For [a graph](hyp:G), [per-unit thresholds](hyp:t)
and [a condition](hyp:x), [unit `i` is exposed to `x` under `z`](goal) when `i` receives `x`
and at least `t i` of its neighbors do. Full, absolute-`k` and fractional-`q` exposure (§2) are
the thresholds `dᵢ`, `min k dᵢ` and `q dᵢ`. -/
def threshExp (G : Graph U) (t : U → ℝ) (x : Bool) (i : U) (z : U → Bool) : Prop :=
  z i = x ∧ t i ≤ (nbrCount G x z i : ℝ)

noncomputable instance (G : Graph U) (t : U → ℝ) (x : Bool) (i : U) :
    DecidablePred (threshExp G t x i) := fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- **Full neighborhood exposure** (§2): "`i` and all `i`'s neighbors receive that treatment
condition" — every unit of the closed neighborhood of [unit `i`](hyp:i) in [the graph](hyp:G)
receives [condition `x`](hyp:x) under [the assignment](hyp:z) ([the condition](goal)). -/
def fullExp (G : Graph U) (x : Bool) (i : U) (z : U → Bool) : Prop :=
  ∀ j ∈ G.cnbhd i, z j = x

instance (G : Graph U) (x : Bool) (i : U) : DecidablePred (fullExp G x i) :=
  fun _ => inferInstanceAs (Decidable (∀ j ∈ G.cnbhd i, _))

/-- **Absolute `k`-neighborhood exposure** (§2): `i` and at least `k` neighbors receive the
condition; a unit of degree `d < k` uses full neighborhood exposure (threshold `min k d`) — [the
condition](goal) for [a graph](hyp:G), [a count `k`](hyp:k) and [a condition](hyp:x). -/
def absExp (G : Graph U) (k : ℕ) (x : Bool) : U → (U → Bool) → Prop :=
  threshExp G (fun i => (min k (G.deg i) : ℕ)) x

/-- **Fractional `q`-neighborhood exposure** (§2): `i` and at least `q·dᵢ` neighbors receive the
condition — [the condition](goal) for [a graph](hyp:G), [a fraction `q`](hyp:q) and [a
condition](hyp:x). -/
def fracExp (G : Graph U) (q : ℝ) (x : Bool) : U → (U → Bool) → Prop :=
  threshExp G (fun i => q * G.deg i) x

noncomputable instance (G : Graph U) (k : ℕ) (x : Bool) (i : U) :
    DecidablePred (absExp G k x i) := fun z => inferInstanceAs (Decidable (threshExp G _ x i z))

noncomputable instance (G : Graph U) (q : ℝ) (x : Bool) (i : U) :
    DecidablePred (fracExp G q x i) := fun z => inferInstanceAs (Decidable (threshExp G _ x i z))

/-- Full neighborhood exposure is threshold exposure at the degree. -/
theorem fullExp_iff_threshExp (G : Graph U) (x : Bool) (i : U) (z : U → Bool) :
    fullExp G x i z ↔ threshExp G (fun i => (G.deg i : ℝ)) x i z := by
  unfold fullExp threshExp nbrCount
  rw [Nat.cast_le]
  constructor
  · intro h
    refine ⟨h i (G.mem_cnbhd_self i), ?_⟩
    rw [Finset.filter_true_of_mem fun j hj => h j (Finset.mem_insert_of_mem hj)]
    rfl
  · rintro ⟨hi, hc⟩ j hj
    rcases G.mem_cnbhd.mp hj with rfl | hj
    · exact hi
    · have heq := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ (G.N i)) hc
      rw [← heq] at hj
      exact (Finset.mem_filter.mp hj).2

/-- **Nesting** (§2): raising the threshold shrinks the exposure condition. -/
theorem threshExp_mono (G : Graph U) {t t' : U → ℝ} (h : ∀ i, t i ≤ t' i) (x : Bool) (i : U)
    (z : U → Bool) (hz : threshExp G t' x i z) : threshExp G t x i z :=
  ⟨hz.1, (h i).trans hz.2⟩

/-- Full neighborhood exposure implies every threshold exposure with thresholds at most the
degree (in particular absolute-`k` and fractional-`q ≤ 1`). -/
theorem threshExp_of_fullExp (G : Graph U) {t : U → ℝ} (ht : ∀ i, t i ≤ G.deg i) (x : Bool)
    (i : U) (z : U → Bool) (hz : fullExp G x i z) : threshExp G t x i z :=
  threshExp_mono G ht x i z ((fullExp_iff_threshExp G x i z).mp hz)

/-- Fractional exposure with `q = 1` is full neighborhood exposure. -/
theorem fracExp_one (G : Graph U) (x : Bool) (i : U) (z : U → Bool) :
    fracExp G 1 x i z ↔ fullExp G x i z := by
  rw [fullExp_iff_threshExp]; simp [fracExp]

/-- Absolute `k`-exposure with `k` at least the degree is full neighborhood exposure. -/
theorem absExp_of_deg_le (G : Graph U) (k : ℕ) (x : Bool) (i : U) (hk : G.deg i ≤ k)
    (z : U → Bool) : absExp G k x i z ↔ fullExp G x i z := by
  rw [fullExp_iff_threshExp]; simp [absExp, threshExp, min_eq_right hk]

/-- **Core exposure** (§2, heterogeneous `k`-core of the induced subgraph). [Unit `i`](hyp:i) is
[core-exposed to condition `x`](goal) under [the assignment](hyp:z) when it lies in a set `W` of
units that all receive `x` and in which each `v ∈ W` has at least `t v` neighbors in `W`. The
union of such sets has the same property (`exists_max_core` in
`Papers/UganderKarrerBackstromKleinberg/CoreExposure.lean`), so this is membership of `i` in the
maximal one. Absolute `k`-core and fractional `q`-core exposure are the thresholds `k` and
`q dᵢ`, with `dᵢ` the degree in `G`, not in `G[{v : z v = x}]`. -/
def coreExp (G : Graph U) (t : U → ℝ) (x : Bool) (i : U) (z : U → Bool) : Prop :=
  ∃ W : Finset U, i ∈ W ∧ ∀ v ∈ W, z v = x ∧ t v ≤ (((G.N v).filter (· ∈ W)).card : ℝ)

/-- **Proposition 3.2, pointwise.** Core exposure implies the corresponding neighborhood
exposure: "every assignment vector in which a vertex `i` would be … core exposed corresponds to
neighborhood exposure" (§2). -/
theorem threshExp_of_coreExp (G : Graph U) (t : U → ℝ) (x : Bool) (i : U) (z : U → Bool)
    (h : coreExp G t x i z) : threshExp G t x i z := by
  obtain ⟨W, hiW, hW⟩ := h
  refine ⟨(hW i hiW).1, (hW i hiW).2.trans ?_⟩
  exact_mod_cast Finset.card_le_card fun j hj => by
    rw [Finset.mem_filter] at hj ⊢
    exact ⟨hj.1, (hW j hj.2).1⟩

/-! ### The HT estimator under an exposure model (§3) -/

variable [Fintype U] {Ω : Type*} [Fintype Ω]

/-- For [a design](hyp:D), [the unit-level assignment it induces](hyp:a), [exposure
conditions](hyp:σ) and [a unit](hyp:i), the [exposure probability](goal) `πᵢ = Pr(Z ∈ σᵢ)`. -/
noncomputable def expProb (D : FiniteDesign Ω) (a : Ω → U → Bool) (σ : U → (U → Bool) → Prop)
    [∀ i, DecidablePred (σ i)] (i : U) : ℝ :=
  D.Pr (fun ω => σ i (a ω))

/-- For [a design](hyp:D), [the unit-level assignment](hyp:a), [two families of exposure
conditions](hyp:σ,σ') and [two units](hyp:i,j), the [joint exposure probability](goal)
`π_ij = Pr(Z ∈ σᵢ ∩ σ'ⱼ)` (the paper writes `∪`, a typo). -/
noncomputable def jointProb (D : FiniteDesign Ω) (a : Ω → U → Bool)
    (σ σ' : U → (U → Bool) → Prop) [∀ i, DecidablePred (σ i)] [∀ i, DecidablePred (σ' i)]
    (i j : U) : ℝ :=
  D.Pr (fun ω => σ i (a ω) ∧ σ' j (a ω))

/-- The [indicator](goal) of [unit `i`](hyp:i) being in [its exposure condition](hyp:σ) under
[the assignment map](hyp:a). -/
def expInd (a : Ω → U → Bool) (σ : U → (U → Bool) → Prop) [∀ i, DecidablePred (σ i)]
    (i : U) : Ω → ℝ :=
  FiniteDesign.ind (fun ω => σ i (a ω))

/-- The paper's [HT estimator of the global effect under an exposure model](goal)
`τ̂ = (1/n) ∑ᵢ Yᵢ(Z) (1[Z ∈ σ¹ᵢ]/π¹ᵢ − 1[Z ∈ σ⁰ᵢ]/π⁰ᵢ)`, for [a design](hyp:D), [the
unit-level assignment](hyp:a), [exposure conditions to treatment and control](hyp:σ1,σ0) and
[potential outcomes](hyp:μ). -/
noncomputable def htExp (D : FiniteDesign Ω) (a : Ω → U → Bool)
    (σ1 σ0 : U → (U → Bool) → Prop) [∀ i, DecidablePred (σ1 i)] [∀ i, DecidablePred (σ0 i)]
    (μ : U → (U → Bool) → ℝ) (ω : Ω) : ℝ :=
  (1 / (Fintype.card U : ℝ)) * ∑ i,
    (expInd a σ1 i ω / expProb D a σ1 i - expInd a σ0 i ω / expProb D a σ0 i) * μ i (a ω)

/-- [The exposure conditions are properly specified](goal) for [the potential
outcomes](hyp:μ): each unit's outcome on [`σ¹ᵢ`](hyp:σ1) is its outcome when everyone is
treated, and on [`σ⁰ᵢ`](hyp:σ0) its outcome when no one is (§2, "for all `z₁ ∈ σ¹ᵢ`,
`Yᵢ(z₁) = Yᵢ(1)`"). -/
def ExposureSpec (σ1 σ0 : U → (U → Bool) → Prop) (μ : U → (U → Bool) → ℝ) : Prop :=
  ∀ i z, (σ1 i z → μ i z = μ i (fun _ => true)) ∧ (σ0 i z → μ i z = μ i (fun _ => false))

/-- For [exposure probabilities and outcomes](hyp:y1,y0), [unit `i`'s term](goal)
`1[σ¹ᵢ] y¹ᵢ/π¹ᵢ − 1[σ⁰ᵢ] y⁰ᵢ/π⁰ᵢ` of the HT estimator. -/
noncomputable def htUnit (D : FiniteDesign Ω) (a : Ω → U → Bool)
    (σ1 σ0 : U → (U → Bool) → Prop) [∀ i, DecidablePred (σ1 i)] [∀ i, DecidablePred (σ0 i)]
    (y1 y0 : U → ℝ) (i : U) (ω : Ω) : ℝ :=
  expInd a σ1 i ω / expProb D a σ1 i * y1 i - expInd a σ0 i ω / expProb D a σ0 i * y0 i

section HT

variable (D : FiniteDesign Ω) (a : Ω → U → Bool) (σ1 σ0 : U → (U → Bool) → Prop)
  [∀ i, DecidablePred (σ1 i)] [∀ i, DecidablePred (σ0 i)]

omit [Fintype U] [DecidableEq U] [Fintype Ω] in
lemma expInd_mul_of_spec {σ : U → (U → Bool) → Prop} [∀ i, DecidablePred (σ i)]
    (f : U → (U → Bool) → ℝ) (b : Bool) (i : U)
    (h : ∀ z, σ i z → f i z = f i (fun _ => b)) (ω : Ω) :
    expInd a σ i ω * f i (a ω) = expInd a σ i ω * f i (fun _ => b) := by
  unfold expInd FiniteDesign.ind
  by_cases hω : σ i (a ω)
  · rw [if_pos hω, h _ hω]
  · simp [hω]

omit [DecidableEq U] in
/-- Under proper specification the estimator is the average of the unit terms `htUnit` with
`y¹ᵢ = Yᵢ(1)`, `y⁰ᵢ = Yᵢ(0)`. -/
lemma htExp_eq_sum_htUnit (μ : U → (U → Bool) → ℝ) (hspec : ExposureSpec σ1 σ0 μ) :
    htExp D a σ1 σ0 μ = fun ω => ∑ i, (1 / (Fintype.card U : ℝ)) *
      htUnit D a σ1 σ0 (fun i => μ i (fun _ => true)) (fun i => μ i (fun _ => false)) i ω := by
  funext ω
  unfold htExp htUnit
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := expInd_mul_of_spec a μ true i (fun z hz => (hspec i z).1 hz) ω
  have h0 := expInd_mul_of_spec a μ false i (fun z hz => (hspec i z).2 hz) ω
  have e1 : expInd a σ1 i ω / expProb D a σ1 i * μ i (a ω)
      = expInd a σ1 i ω / expProb D a σ1 i * μ i (fun _ => true) := by
    rw [div_mul_eq_mul_div, h1, ← div_mul_eq_mul_div]
  have e0 : expInd a σ0 i ω / expProb D a σ0 i * μ i (a ω)
      = expInd a σ0 i ω / expProb D a σ0 i * μ i (fun _ => false) := by
    rw [div_mul_eq_mul_div, h0, ← div_mul_eq_mul_div]
  rw [sub_mul, e1, e0]

omit [DecidableEq U] in
/-- **Unbiasedness** (§3): "Assuming the probabilities are positive, the expectation over `Z`
clearly gives `τ`, though note that this does assume that the exposure conditions are not
misspecified." Under [proper specification](hyp:hspec) and [nonzero exposure
probabilities](hyp:h1,h0), [`E τ̂` is the global effect](goal). -/
theorem E_htExp (μ : U → (U → Bool) → ℝ) (hspec : ExposureSpec σ1 σ0 μ)
    (h1 : ∀ i, expProb D a σ1 i ≠ 0) (h0 : ∀ i, expProb D a σ0 i ≠ 0) :
    D.E (htExp D a σ1 σ0 μ) = gate μ := by
  rw [htExp_eq_sum_htUnit D a σ1 σ0 μ hspec, FiniteDesign.E_sum, gate, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [FiniteDesign.E_const_mul]
  congr 1
  unfold htUnit
  rw [FiniteDesign.E_sub, FiniteDesign.E_mul_const, FiniteDesign.E_mul_const]
  simp only [div_eq_mul_inv]
  rw [FiniteDesign.E_mul_const, FiniteDesign.E_mul_const]
  change expProb D a σ1 i * (expProb D a σ1 i)⁻¹ * _ -
      expProb D a σ0 i * (expProb D a σ0 i)⁻¹ * _ = _
  rw [mul_inv_cancel₀ (h1 i), mul_inv_cancel₀ (h0 i)]
  ring

omit [Fintype U] [DecidableEq U] [Fintype Ω] in
lemma expInd_mul_expInd (σ σ' : U → (U → Bool) → Prop) [∀ i, DecidablePred (σ i)]
    [∀ i, DecidablePred (σ' i)] (i j : U) (ω : Ω) :
    expInd a σ i ω * expInd a σ' j ω
      = FiniteDesign.ind (fun ω => σ i (a ω) ∧ σ' j (a ω)) ω := by
  unfold expInd FiniteDesign.ind
  by_cases h : σ i (a ω) <;> by_cases h' : σ' j (a ω) <;> simp [h, h']

omit [Fintype U] [DecidableEq U] in
/-- `Cov(1[σᵢ], 1[σ'ⱼ]) = π_ij − πᵢπⱼ`. -/
lemma cov_expInd (σ σ' : U → (U → Bool) → Prop) [∀ i, DecidablePred (σ i)]
    [∀ i, DecidablePred (σ' i)] (i j : U) :
    D.Cov (expInd a σ i) (expInd a σ' j)
      = jointProb D a σ σ' i j - expProb D a σ i * expProb D a σ' j := by
  rw [FiniteDesign.Cov_eq]
  congr 1
  exact D.E_congr fun ω => expInd_mul_expInd a σ σ' i j ω

omit [Fintype U] [DecidableEq U] in
/-- `jointProb σ σ i i = πᵢ`. -/
lemma jointProb_self (σ : U → (U → Bool) → Prop) [∀ i, DecidablePred (σ i)] (i : U) :
    jointProb D a σ σ i i = expProb D a σ i :=
  D.Pr_congr _ _ fun _ => and_self_iff

/-- The [inflation](goal) `π_ij/(πᵢπⱼ) − 1` of [a pair of units](hyp:i,j) for [two exposure
conditions](hyp:σ,σ'): zero for independent exposures. -/
noncomputable def infl (σ σ' : U → (U → Bool) → Prop) [∀ i, DecidablePred (σ i)]
    [∀ i, DecidablePred (σ' i)] (i j : U) : ℝ :=
  jointProb D a σ σ' i j / (expProb D a σ i * expProb D a σ' j) - 1

omit [Fintype U] [DecidableEq U] in
/-- The covariance of two unit terms in terms of the four inflations. -/
lemma cov_htUnit (y1 y0 : U → ℝ) (h1 : ∀ i, expProb D a σ1 i ≠ 0)
    (h0 : ∀ i, expProb D a σ0 i ≠ 0) (i j : U) :
    D.Cov (htUnit D a σ1 σ0 y1 y0 i) (htUnit D a σ1 σ0 y1 y0 j)
      = y1 i * y1 j * infl D a σ1 σ1 i j - y1 i * y0 j * infl D a σ1 σ0 i j
        - y0 i * y1 j * infl D a σ0 σ1 i j + y0 i * y0 j * infl D a σ0 σ0 i j := by
  have hform : ∀ k, htUnit D a σ1 σ0 y1 y0 k = fun ω =>
      ∑ b ∈ ({true, false} : Finset Bool),
        (if b then y1 k / expProb D a σ1 k else -(y0 k / expProb D a σ0 k)) *
          (if b then expInd a σ1 k ω else expInd a σ0 k ω) := by
    intro k; funext ω
    simp [htUnit]; ring
  rw [hform i, hform j, FiniteDesign.Cov_linear_comb]
  simp only [Finset.sum_insert (show true ∉ ({false} : Finset Bool) by decide),
    Finset.sum_singleton, if_true, Bool.false_eq_true, if_false]
  rw [cov_expInd, cov_expInd, cov_expInd, cov_expInd]
  unfold infl
  have := h1 i; have := h1 j; have := h0 i; have := h0 j
  field_simp
  ring

omit [DecidableEq U] in
/-- **Exact variance, all-pairs form.** Under [proper specification](hyp:hspec) and [nonzero
exposure probabilities](hyp:h1,h0), [the variance of `τ̂`](goal) is
`(1/n²) ∑ᵢ ∑ⱼ [y¹ᵢy¹ⱼ c¹¹ᵢⱼ − y¹ᵢy⁰ⱼ c¹⁰ᵢⱼ − y⁰ᵢy¹ⱼ c⁰¹ᵢⱼ + y⁰ᵢy⁰ⱼ c⁰⁰ᵢⱼ]` with
`cˣʸᵢⱼ = πˣʸᵢⱼ/(πˣᵢπʸⱼ) − 1` (`infl`), summed over all ordered pairs including `i = j`. -/
theorem var_htExp (μ : U → (U → Bool) → ℝ) (hspec : ExposureSpec σ1 σ0 μ)
    (h1 : ∀ i, expProb D a σ1 i ≠ 0) (h0 : ∀ i, expProb D a σ0 i ≠ 0) :
    D.Var (htExp D a σ1 σ0 μ) = (1 / (Fintype.card U : ℝ)) ^ 2 * ∑ i, ∑ j,
      (μ i (fun _ => true) * μ j (fun _ => true) * infl D a σ1 σ1 i j
        - μ i (fun _ => true) * μ j (fun _ => false) * infl D a σ1 σ0 i j
        - μ i (fun _ => false) * μ j (fun _ => true) * infl D a σ0 σ1 i j
        + μ i (fun _ => false) * μ j (fun _ => false) * infl D a σ0 σ0 i j) := by
  rw [htExp_eq_sum_htUnit D a σ1 σ0 μ hspec, FiniteDesign.Var_linear_comb, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cov_htUnit D a σ1 σ0 _ _ h1 h0]
  ring

omit [DecidableEq U] in
/-- The estimator depends on the exposure conditions only through the events they define. -/
theorem htExp_congr (σ1' σ0' : U → (U → Bool) → Prop) [∀ i, DecidablePred (σ1' i)]
    [∀ i, DecidablePred (σ0' i)] (h1 : ∀ i z, σ1 i z ↔ σ1' i z) (h0 : ∀ i z, σ0 i z ↔ σ0' i z)
    (μ : U → (U → Bool) → ℝ) : htExp D a σ1 σ0 μ = htExp D a σ1' σ0' μ := by
  funext ω
  unfold htExp expInd expProb FiniteDesign.Pr FiniteDesign.ind
  simp only [h1, h0]

/-! ### The paper's decomposition, eqs. (3)–(5) -/

/-- The paper's [HT estimator of the mean outcome under exposure `σ`](goal)
`Ŷˣ = (1/n) ∑ᵢ 1[Z ∈ σˣᵢ] yᵢ / πˣᵢ`, for [exposure conditions](hyp:σ) and [outcomes](hyp:y). -/
noncomputable def hatY (σ : U → (U → Bool) → Prop) [∀ i, DecidablePred (σ i)] (y : U → ℝ)
    (ω : Ω) : ℝ :=
  (1 / (Fintype.card U : ℝ)) * ∑ i, expInd a σ i ω / expProb D a σ i * y i

omit [DecidableEq U] in
/-- **Eq. (3).** Under [proper specification](hyp:hspec), [`Var τ̂ = Var Ŷ¹ + Var Ŷ⁰ −
2 Cov(Ŷ¹, Ŷ⁰)`](goal) with `y¹ᵢ = Yᵢ(1)`, `y⁰ᵢ = Yᵢ(0)`. -/
theorem var_htExp_decomp (μ : U → (U → Bool) → ℝ) (hspec : ExposureSpec σ1 σ0 μ) :
    D.Var (htExp D a σ1 σ0 μ)
      = D.Var (hatY D a σ1 fun i => μ i (fun _ => true))
        + D.Var (hatY D a σ0 fun i => μ i (fun _ => false))
        - 2 * D.Cov (hatY D a σ1 fun i => μ i (fun _ => true))
            (hatY D a σ0 fun i => μ i (fun _ => false)) := by
  rw [← FiniteDesign.Var_sub, htExp_eq_sum_htUnit D a σ1 σ0 μ hspec]
  refine D.Var_congr fun ω => ?_
  unfold hatY htUnit
  rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]

omit [DecidableEq U] in
lemma hatY_eq (σ : U → (U → Bool) → Prop) [∀ i, DecidablePred (σ i)] (y : U → ℝ) :
    hatY D a σ y = fun ω => ∑ i, (1 / (Fintype.card U : ℝ) * (y i / expProb D a σ i)) *
      expInd a σ i ω := by
  funext ω; unfold hatY; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **Eq. (4).** For [exposure conditions](hyp:σ) with [nonzero probabilities](hyp:hπ) and
[outcomes](hyp:y), [the variance of `Ŷˣ`](goal) is
`(1/n²)[∑ᵢ (1 − πᵢ)/πᵢ yᵢ² + ∑ᵢ ∑_{j ≠ i} (π_ij − πᵢπⱼ)/(πᵢπⱼ) yᵢyⱼ]`. -/
theorem var_hatY (σ : U → (U → Bool) → Prop) [∀ i, DecidablePred (σ i)] (y : U → ℝ)
    (hπ : ∀ i, expProb D a σ i ≠ 0) :
    D.Var (hatY D a σ y) = (1 / (Fintype.card U : ℝ)) ^ 2 *
      (∑ i, (1 - expProb D a σ i) / expProb D a σ i * y i ^ 2
        + ∑ i, ∑ j ∈ Finset.univ.erase i,
            (jointProb D a σ σ i j - expProb D a σ i * expProb D a σ j)
              / (expProb D a σ i * expProb D a σ j) * y i * y j) := by
  rw [hatY_eq, FiniteDesign.Var_linear_comb, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), mul_add, Finset.mul_sum]
  congr 1
  · rw [cov_expInd, jointProb_self]
    have := hπ i
    field_simp
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [cov_expInd]
    have := hπ i; have := hπ j
    field_simp

/-- **Eq. (5).** If [a unit is never exposed to treatment and control at once](hyp:hdisj) and
[the exposure probabilities are nonzero](hyp:h1,h0), [the covariance of `Ŷ¹` and `Ŷ⁰`](goal) is
`(1/n²)[∑ᵢ ∑_{j ≠ i} (π¹⁰ᵢⱼ − π¹ᵢπ⁰ⱼ)/(π¹ᵢπ⁰ⱼ) y¹ᵢy⁰ⱼ − ∑ᵢ y¹ᵢy⁰ᵢ]`. -/
theorem cov_hatY (y1 y0 : U → ℝ) (hdisj : ∀ i z, ¬ (σ1 i z ∧ σ0 i z))
    (h1 : ∀ i, expProb D a σ1 i ≠ 0) (h0 : ∀ i, expProb D a σ0 i ≠ 0) :
    D.Cov (hatY D a σ1 y1) (hatY D a σ0 y0) = (1 / (Fintype.card U : ℝ)) ^ 2 *
      (∑ i, ∑ j ∈ Finset.univ.erase i,
          (jointProb D a σ1 σ0 i j - expProb D a σ1 i * expProb D a σ0 j)
            / (expProb D a σ1 i * expProb D a σ0 j) * y1 i * y0 j
        - ∑ i, y1 i * y0 i) := by
  rw [hatY_eq, hatY_eq, FiniteDesign.Cov_linear_comb, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hself : jointProb D a σ1 σ0 i i = 0 := by
    unfold jointProb FiniteDesign.Pr
    rw [D.E_congr (Y := fun _ => 0) fun ω => by
      unfold FiniteDesign.ind; rw [if_neg (hdisj i (a ω))]]
    exact D.E_const 0
  have hsum : ∑ j ∈ Finset.univ.erase i, 1 / (Fintype.card U : ℝ) * (y1 i / expProb D a σ1 i)
      * (1 / (Fintype.card U : ℝ) * (y0 j / expProb D a σ0 j))
      * D.Cov (expInd a σ1 i) (expInd a σ0 j)
      = ∑ j ∈ Finset.univ.erase i, (1 / (Fintype.card U : ℝ)) ^ 2 *
        ((jointProb D a σ1 σ0 i j - expProb D a σ1 i * expProb D a σ0 j)
          / (expProb D a σ1 i * expProb D a σ0 j) * y1 i * y0 j) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [cov_expInd]
    have := h1 i; have := h0 j
    field_simp
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), mul_sub, Finset.mul_sum, hsum,
    cov_expInd, hself]
  have := h1 i; have := h0 i
  field_simp
  ring

/-! ### Generic finite-sample bounds -/

omit [Fintype U] [DecidableEq U] [Fintype Ω] in
lemma mul_mul_le_of_bounds {x y c M B : ℝ} (hx0 : 0 ≤ x) (hxM : x ≤ M) (hy0 : 0 ≤ y)
    (hyM : y ≤ M) (hc : c ≤ B) (hB : 0 ≤ B) : x * y * c ≤ M ^ 2 * B := by
  have hxy : x * y ≤ M ^ 2 := by
    rw [sq]; exact mul_le_mul hxM hyM hy0 (hx0.trans hxM)
  rcases le_or_gt 0 c with hc0 | hc0
  · exact (mul_le_mul_of_nonneg_right hxy hc0).trans
      (mul_le_mul_of_nonneg_left hc (by nlinarith))
  · exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hx0 hy0) hc0.le).trans
      (mul_nonneg (sq_nonneg M) hB)

omit [Fintype U] [DecidableEq U] in
lemma neg_one_le_infl (σ σ' : U → (U → Bool) → Prop) [∀ i, DecidablePred (σ i)]
    [∀ i, DecidablePred (σ' i)] (i j : U) (hi : 0 < expProb D a σ i)
    (hj : 0 < expProb D a σ' j) : -1 ≤ infl D a σ σ' i j := by
  unfold infl
  have := D.Pr_nonneg (fun ω => σ i (a ω) ∧ σ' j (a ω))
  have : 0 ≤ jointProb D a σ σ' i j / (expProb D a σ i * expProb D a σ' j) :=
    div_nonneg this (mul_pos hi hj).le
  linarith

omit [Fintype U] [DecidableEq U] in
lemma infl_self (σ : U → (U → Bool) → Prop) [∀ i, DecidablePred (σ i)] (i : U)
    (hi : expProb D a σ i ≠ 0) : infl D a σ σ i i = 1 / expProb D a σ i - 1 := by
  unfold infl; rw [jointProb_self]; field_simp

omit [DecidableEq U] in
lemma inv_card_sq_mul_sum_const (X : ℝ) :
    (1 / (Fintype.card U : ℝ)) ^ 2 * ∑ _i : U, X = X / (Fintype.card U : ℝ) := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rcases eq_or_ne (Fintype.card U : ℝ) 0 with h | h
  · rw [h]; simp
  · field_simp

/-- **Generic variance upper bound** (the argument of Proposition 4.4 with the graph
abstracted away). Suppose [the conditions are properly specified](hyp:hspec), [outcomes lie in
`[0, Y_M]`](hyp:hy1,hy0), [exposure probabilities are at least `ℓ₁`, `ℓ₀ > 0`](hyp:hℓ1,hℓ0),
[distinct pairs have `π¹¹ᵢⱼ ≤ β₁ π¹ᵢπ¹ⱼ` and `π⁰⁰ᵢⱼ ≤ β₀ π⁰ᵢπ⁰ⱼ` with `β ≥ 1`](hyp:hβ1,hβ0),
and [unit terms are uncorrelated outside dependency sets `Dep i`](hyp:hdep) [with at most `Dn`
other members](hyp:hDn). Then [`Var τ̂ ≤ (Y_M²/n)[(1/ℓ₁ − 1) + (1/ℓ₀ − 1) + 2 +
Dn((β₁ − 1) + (β₀ − 1) + 2)]`](goal). -/
theorem var_htExp_le (μ : U → (U → Bool) → ℝ) (hspec : ExposureSpec σ1 σ0 μ) (YM : ℝ)
    (hy1 : ∀ i, 0 ≤ μ i (fun _ => true) ∧ μ i (fun _ => true) ≤ YM)
    (hy0 : ∀ i, 0 ≤ μ i (fun _ => false) ∧ μ i (fun _ => false) ≤ YM)
    (ℓ1 ℓ0 : ℝ) (hℓ1 : 0 < ℓ1) (hℓ0 : 0 < ℓ0) (hπ1 : ∀ i, ℓ1 ≤ expProb D a σ1 i)
    (hπ0 : ∀ i, ℓ0 ≤ expProb D a σ0 i) (β1 β0 : ℝ) (hβ1one : 1 ≤ β1) (hβ0one : 1 ≤ β0)
    (hβ1 : ∀ i j, i ≠ j →
      jointProb D a σ1 σ1 i j ≤ β1 * (expProb D a σ1 i * expProb D a σ1 j))
    (hβ0 : ∀ i j, i ≠ j →
      jointProb D a σ0 σ0 i j ≤ β0 * (expProb D a σ0 i * expProb D a σ0 j))
    (Dep : U → Finset U)
    (hdep : ∀ i j, j ∉ Dep i →
      D.Cov (htUnit D a σ1 σ0 (fun i => μ i (fun _ => true)) (fun i => μ i (fun _ => false)) i)
        (htUnit D a σ1 σ0 (fun i => μ i (fun _ => true)) (fun i => μ i (fun _ => false)) j) = 0)
    (Dn : ℝ) (hDn : ∀ i, (((Dep i).erase i).card : ℝ) ≤ Dn) :
    D.Var (htExp D a σ1 σ0 μ) ≤ YM ^ 2 / (Fintype.card U : ℝ) *
      ((1 / ℓ1 - 1) + (1 / ℓ0 - 1) + 2 + Dn * ((β1 - 1) + (β0 - 1) + 2)) := by
  set y1 : U → ℝ := fun i => μ i (fun _ => true)
  set y0 : U → ℝ := fun i => μ i (fun _ => false)
  set Cv := fun i j => D.Cov (htUnit D a σ1 σ0 y1 y0 i) (htUnit D a σ1 σ0 y1 y0 j)
  have p1 : ∀ i, 0 < expProb D a σ1 i := fun i => hℓ1.trans_le (hπ1 i)
  have p0 : ∀ i, 0 < expProb D a σ0 i := fun i => hℓ0.trans_le (hπ0 i)
  have n1 : ∀ i, expProb D a σ1 i ≠ 0 := fun i => (p1 i).ne'
  have n0 : ∀ i, expProb D a σ0 i ≠ 0 := fun i => (p0 i).ne'
  have le1 : ∀ i, expProb D a σ1 i ≤ 1 := fun i => D.Pr_le_one _
  have le0 : ∀ i, expProb D a σ0 i ≤ 1 := fun i => D.Pr_le_one _
  -- cross terms: `−y y' c ≤ Y_M²` since `c ≥ −1`
  have hcross : ∀ σ σ' [∀ i, DecidablePred (σ i)] [∀ i, DecidablePred (σ' i)] (y y' : U → ℝ)
      (i j : U), 0 ≤ y i → y i ≤ YM → 0 ≤ y' j → y' j ≤ YM → 0 < expProb D a σ i →
      0 < expProb D a σ' j → -(y i * y' j * infl D a σ σ' i j) ≤ YM ^ 2 := by
    intro σ σ' _ _ y y' i j h0 hM h0' hM' hi hj
    have hc := neg_one_le_infl D a σ σ' i j hi hj
    have := mul_mul_le_of_bounds h0 hM h0' hM' (c := -infl D a σ σ' i j) (B := 1)
      (by linarith) zero_le_one
    linarith [show y i * y' j * -infl D a σ σ' i j = -(y i * y' j * infl D a σ σ' i j) by ring]
  -- own-condition terms: `y y' c ≤ Y_M² B` when `c ≤ B`, `B ≥ 0`
  have hdiag : ∀ i, Cv i i ≤ YM ^ 2 * ((1 / ℓ1 - 1) + (1 / ℓ0 - 1) + 2) := by
    intro i
    simp only [Cv]
    rw [cov_htUnit D a σ1 σ0 y1 y0 n1 n0, infl_self D a σ1 i (n1 i),
      infl_self D a σ0 i (n0 i)]
    have b1 : 1 / expProb D a σ1 i - 1 ≤ 1 / ℓ1 - 1 :=
      sub_le_sub_right (one_div_le_one_div_of_le hℓ1 (hπ1 i)) 1
    have b0 : 1 / expProb D a σ0 i - 1 ≤ 1 / ℓ0 - 1 :=
      sub_le_sub_right (one_div_le_one_div_of_le hℓ0 (hπ0 i)) 1
    have z1 : 0 ≤ 1 / expProb D a σ1 i - 1 := by
      rw [sub_nonneg, le_div_iff₀ (p1 i), one_mul]; exact le1 i
    have z0 : 0 ≤ 1 / expProb D a σ0 i - 1 := by
      rw [sub_nonneg, le_div_iff₀ (p0 i), one_mul]; exact le0 i
    have a1 := mul_mul_le_of_bounds (hy1 i).1 (hy1 i).2 (hy1 i).1 (hy1 i).2 b1 (z1.trans b1)
    have a0 := mul_mul_le_of_bounds (hy0 i).1 (hy0 i).2 (hy0 i).1 (hy0 i).2 b0 (z0.trans b0)
    have c10 := hcross σ1 σ0 y1 y0 i i (hy1 i).1 (hy1 i).2 (hy0 i).1 (hy0 i).2 (p1 i) (p0 i)
    have c01 := hcross σ0 σ1 y0 y1 i i (hy0 i).1 (hy0 i).2 (hy1 i).1 (hy1 i).2 (p0 i) (p1 i)
    nlinarith
  have hoff : ∀ i j, i ≠ j → Cv i j ≤ YM ^ 2 * ((β1 - 1) + (β0 - 1) + 2) := by
    intro i j hij
    simp only [Cv]
    rw [cov_htUnit D a σ1 σ0 y1 y0 n1 n0]
    have b1 : infl D a σ1 σ1 i j ≤ β1 - 1 := by
      unfold infl
      rw [sub_le_sub_iff_right, div_le_iff₀ (mul_pos (p1 i) (p1 j))]
      exact hβ1 i j hij
    have b0 : infl D a σ0 σ0 i j ≤ β0 - 1 := by
      unfold infl
      rw [sub_le_sub_iff_right, div_le_iff₀ (mul_pos (p0 i) (p0 j))]
      exact hβ0 i j hij
    have a1 := mul_mul_le_of_bounds (hy1 i).1 (hy1 i).2 (hy1 j).1 (hy1 j).2 b1
      (by linarith)
    have a0 := mul_mul_le_of_bounds (hy0 i).1 (hy0 i).2 (hy0 j).1 (hy0 j).2 b0
      (by linarith)
    have c10 := hcross σ1 σ0 y1 y0 i j (hy1 i).1 (hy1 i).2 (hy0 j).1 (hy0 j).2 (p1 i) (p0 j)
    have c01 := hcross σ0 σ1 y0 y1 i j (hy0 i).1 (hy0 i).2 (hy1 j).1 (hy1 j).2 (p0 i) (p1 j)
    nlinarith
  have hKoff : 0 ≤ YM ^ 2 * ((β1 - 1) + (β0 - 1) + 2) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  have hrow : ∀ i, ∑ j, Cv i j ≤ YM ^ 2 *
      ((1 / ℓ1 - 1) + (1 / ℓ0 - 1) + 2 + Dn * ((β1 - 1) + (β0 - 1) + 2)) := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    rw [← Finset.sum_subset (s₁ := (Dep i).erase i)
      (fun j hj => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1, Finset.mem_univ j⟩)
      (fun j hj1 hj =>
        hdep i j fun h => hj (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj1).1, h⟩))]
    have hs : ∑ j ∈ (Dep i).erase i, Cv i j
        ≤ (((Dep i).erase i).card : ℝ) * (YM ^ 2 * ((β1 - 1) + (β0 - 1) + 2)) := by
      rw [← nsmul_eq_mul]
      exact Finset.sum_le_card_nsmul _ _ _ fun j hj =>
        hoff i j (Ne.symm (Finset.mem_erase.mp hj).1)
    have hs' := mul_le_mul_of_nonneg_right (hDn i) hKoff
    nlinarith [hdiag i]
  rw [htExp_eq_sum_htUnit D a σ1 σ0 μ hspec, FiniteDesign.Var_linear_comb]
  calc ∑ i, ∑ j, 1 / (Fintype.card U : ℝ) * (1 / (Fintype.card U : ℝ)) * Cv i j
      = (1 / (Fintype.card U : ℝ)) ^ 2 * ∑ i, ∑ j, Cv i j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ (1 / (Fintype.card U : ℝ)) ^ 2 * ∑ _i : U, YM ^ 2 *
          ((1 / ℓ1 - 1) + (1 / ℓ0 - 1) + 2 + Dn * ((β1 - 1) + (β0 - 1) + 2)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hrow i) (sq_nonneg _)
    _ = _ := by rw [inv_card_sq_mul_sum_const]; ring

/-- **Generic variance lower bound** (the argument of Proposition 4.3). Suppose [the conditions
are properly specified](hyp:hspec), [a unit is never exposed to both conditions](hyp:hdisj),
[exposure probabilities are positive](hyp:p1,p0), [outcomes are at least
`Y_m ≥ 0`](hyp:hYm,hy1,hy0), and [exposures are positively associated within a condition and
negatively across conditions](hyp:h11,h00,h10,h01) for distinct units. Then
[`Var τ̂ ≥ (Y_m²/n²) ∑ᵢ (1/π¹ᵢ + 1/π⁰ᵢ)`](goal). -/
theorem var_htExp_ge (μ : U → (U → Bool) → ℝ) (hspec : ExposureSpec σ1 σ0 μ)
    (hdisj : ∀ i z, ¬ (σ1 i z ∧ σ0 i z))
    (p1 : ∀ i, 0 < expProb D a σ1 i) (p0 : ∀ i, 0 < expProb D a σ0 i)
    (Ym : ℝ) (hYm : 0 ≤ Ym) (hy1 : ∀ i, Ym ≤ μ i (fun _ => true))
    (hy0 : ∀ i, Ym ≤ μ i (fun _ => false))
    (h11 : ∀ i j, i ≠ j → expProb D a σ1 i * expProb D a σ1 j ≤ jointProb D a σ1 σ1 i j)
    (h00 : ∀ i j, i ≠ j → expProb D a σ0 i * expProb D a σ0 j ≤ jointProb D a σ0 σ0 i j)
    (h10 : ∀ i j, i ≠ j → jointProb D a σ1 σ0 i j ≤ expProb D a σ1 i * expProb D a σ0 j)
    (h01 : ∀ i j, i ≠ j → jointProb D a σ0 σ1 i j ≤ expProb D a σ0 i * expProb D a σ1 j) :
    (1 / (Fintype.card U : ℝ)) ^ 2 *
        ∑ i, Ym ^ 2 * (1 / expProb D a σ1 i + 1 / expProb D a σ0 i)
      ≤ D.Var (htExp D a σ1 σ0 μ) := by
  have n1 : ∀ i, expProb D a σ1 i ≠ 0 := fun i => (p1 i).ne'
  have n0 : ∀ i, expProb D a σ0 i ≠ 0 := fun i => (p0 i).ne'
  rw [var_htExp D a σ1 σ0 μ hspec n1 n0]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (sq_nonneg _)
  set y1 : U → ℝ := fun i => μ i (fun _ => true)
  set y0 : U → ℝ := fun i => μ i (fun _ => false)
  have hz1 : ∀ i, 0 ≤ y1 i := fun i => hYm.trans (hy1 i)
  have hz0 : ∀ i, 0 ≤ y0 i := fun i => hYm.trans (hy0 i)
  set T := fun j => y1 i * y1 j * infl D a σ1 σ1 i j - y1 i * y0 j * infl D a σ1 σ0 i j
      - y0 i * y1 j * infl D a σ0 σ1 i j + y0 i * y0 j * infl D a σ0 σ0 i j
  have hoff : ∀ j, j ≠ i → 0 ≤ T j := by
    intro j hji
    have hij : i ≠ j := Ne.symm hji
    have c11 : 0 ≤ infl D a σ1 σ1 i j := by
      unfold infl; rw [sub_nonneg, le_div_iff₀ (mul_pos (p1 i) (p1 j)), one_mul]; exact h11 i j hij
    have c00 : 0 ≤ infl D a σ0 σ0 i j := by
      unfold infl; rw [sub_nonneg, le_div_iff₀ (mul_pos (p0 i) (p0 j)), one_mul]; exact h00 i j hij
    have c10 : infl D a σ1 σ0 i j ≤ 0 := by
      unfold infl; rw [sub_nonpos, div_le_iff₀ (mul_pos (p1 i) (p0 j)), one_mul]; exact h10 i j hij
    have c01 : infl D a σ0 σ1 i j ≤ 0 := by
      unfold infl; rw [sub_nonpos, div_le_iff₀ (mul_pos (p0 i) (p1 j)), one_mul]; exact h01 i j hij
    have := mul_nonneg (mul_nonneg (hz1 i) (hz1 j)) c11
    have := mul_nonneg (mul_nonneg (hz0 i) (hz0 j)) c00
    have := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hz1 i) (hz0 j)) c10
    have := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hz0 i) (hz1 j)) c01
    simp only [T]; linarith
  have hdiag : Ym ^ 2 * (1 / expProb D a σ1 i + 1 / expProb D a σ0 i) ≤ T i := by
    have hself : ∀ σ σ' [∀ i, DecidablePred (σ i)] [∀ i, DecidablePred (σ' i)],
        (∀ z, ¬ (σ i z ∧ σ' i z)) → expProb D a σ i ≠ 0 → expProb D a σ' i ≠ 0 →
        infl D a σ σ' i i = -1 := by
      intro σ σ' _ _ hd hn hn'
      unfold infl jointProb FiniteDesign.Pr
      rw [D.E_congr (Y := fun _ => 0) fun ω => by
        unfold FiniteDesign.ind; rw [if_neg (hd (a ω))], D.E_const]
      simp
    simp only [T]
    rw [infl_self D a σ1 i (n1 i), infl_self D a σ0 i (n0 i),
      hself σ1 σ0 (hdisj i) (n1 i) (n0 i),
      hself σ0 σ1 (fun z h => hdisj i z ⟨h.2, h.1⟩) (n0 i) (n1 i)]
    have le1 : expProb D a σ1 i ≤ 1 := D.Pr_le_one _
    have le0 : expProb D a σ0 i ≤ 1 := D.Pr_le_one _
    have z1 : 0 ≤ 1 / expProb D a σ1 i - 1 := by
      rw [sub_nonneg, le_div_iff₀ (p1 i), one_mul]; exact le1
    have z0 : 0 ≤ 1 / expProb D a σ0 i - 1 := by
      rw [sub_nonneg, le_div_iff₀ (p0 i), one_mul]; exact le0
    have s1 : Ym ^ 2 ≤ y1 i * y1 i := by rw [sq]; exact mul_le_mul (hy1 i) (hy1 i) hYm (hz1 i)
    have s0 : Ym ^ 2 ≤ y0 i * y0 i := by rw [sq]; exact mul_le_mul (hy0 i) (hy0 i) hYm (hz0 i)
    have s10 : Ym ^ 2 ≤ y1 i * y0 i := by rw [sq]; exact mul_le_mul (hy1 i) (hy0 i) hYm (hz1 i)
    have := mul_le_mul_of_nonneg_right s1 z1
    have := mul_le_mul_of_nonneg_right s0 z0
    have e : y0 i * y1 i = y1 i * y0 i := mul_comm _ _
    nlinarith
  calc Ym ^ 2 * (1 / expProb D a σ1 i + 1 / expProb D a σ0 i) ≤ T i := hdiag
    _ ≤ ∑ j, T j := Finset.single_le_sum (fun j _ => by
        by_cases hji : j = i
        · rw [hji]
          exact le_trans (mul_nonneg (sq_nonneg _) (add_nonneg
            (one_div_nonneg.mpr (p1 i).le) (one_div_nonneg.mpr (p0 i).le))) hdiag
        · exact hoff j hji) (Finset.mem_univ i)

end HT

end ExperimentLib
