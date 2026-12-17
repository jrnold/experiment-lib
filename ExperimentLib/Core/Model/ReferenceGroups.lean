/-
M21a: design-based estimators under arbitrary interference, reference groups, and what the
observed data can identify.

Paper-independent layer behind Basse & Airoldi (2018, Sociological Methodology 48(1);
arXiv:1705.05752), usable by any design-based interference result.

* A potential-outcome *schedule* is `μ : U → (U → Bool) → ℝ` (unit, full assignment), the
  convention of `Estimator.lean`. A design is any `FiniteDesign Ω` with a unit-level assignment
  map `a : Ω → U → Bool` (as in `Exposure.lean`). An *estimator* `T : Ω → (U → ℝ) → ℝ` sees the
  realized design point and the observed outcome vector `obs a μ ω = (μ i (a ω))ᵢ`, and nothing
  else; `estimate a T μ` is the resulting random variable. `UnbiasedOn D a 𝒮 θ T` is unbiasedness
  for the estimand `θ` *for every schedule in the class `𝒮`* (B&A Definition 1: "for all values of
  the potential outcomes").
* Identification: schedules that agree on every assignment the design can produce give the same
  law of the observed data (`E_obs_congr`), so no estimator is unbiased for an estimand that
  separates them (`not_unbiasedOn_of_agree`).
* Reference groups (B&A §4.2, after Manski 2013): `RespectsGroups G μ` says unit `i`'s outcome
  depends on the assignment only through `z` restricted to `G i`. `G i = {i}` is no interference,
  `G i` the `k`-hop ball is `k`-local interference (B&A Assumption 3), and `G i = univ` is
  arbitrary interference (every schedule qualifies, `respectsGroups_univ`).
* `grpExp G x i`: every unit of `G i` receives `x` (Ugander et al.'s full neighborhood exposure
  `fullExp` is the case `G i = G.cnbhd i`, `grpExp_cnbhd`). `htGrp` is the HT estimator for these
  two exposures, and `estimate_htGrp` identifies it with `htExp`.
* **`exists_unbiased_gate_iff`**: over the schedules that respect `G` and take values in any set
  with two points, *some* estimator is unbiased for the global effect `gate` iff every unit has
  positive probability of both group exposures. `⇐` is Aronow & Samii's / Ugander et al.'s HT
  (`E_htExp`); `⇒` is new: a unit whose group is never all-treated (or all-control) has an
  unidentified `Yᵢ(1)` (or `Yᵢ(0)`). With `G i = univ` this is B&A Theorem 1 for the GATE.
* `unbiasedOn_htEst_EATE`: under arbitrary interference and a Bernoulli design, Sävje, Aronow &
  Hudgens's HT estimator (Causalean `UnknownInterference.htEst`) is an estimator in this sense and
  is unbiased for the expected ATE over every schedule. Changing the estimand is how the
  impossibility is escaped.
-/
module

public import ExperimentLib.Statistics.DesignBased.Variance
public import ExperimentLib.Core.Exposure.Exposure
public import Causalean.Experimentation.UnknownInterference.Unbiased

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib

/-! ### Estimators that see the assignment and the observed outcomes -/

section Framework

variable {U : Type*} [Fintype U] {Ω : Type*} [Fintype Ω]

/-- The [observed outcome vector](goal) `(μ i (a ω))ᵢ` at [design point](hyp:ω) under
[the unit-level assignment map](hyp:a) and [the schedule](hyp:μ). -/
def obs (a : Ω → U → Bool) (μ : U → (U → Bool) → ℝ) (ω : Ω) : U → ℝ := fun i => μ i (a ω)

/-- The [value of the estimator `T`](goal) at [design point](hyp:ω): a design-based estimator
sees only the realized design point and [the observed outcomes](hyp:μ) under [the assignment
map](hyp:a). -/
def estimate (a : Ω → U → Bool) (T : Ω → (U → ℝ) → ℝ) (μ : U → (U → Bool) → ℝ) (ω : Ω) : ℝ :=
  T ω (obs a μ ω)

/-- [The estimator `T` is unbiased for `θ`](goal) under [the design](hyp:D) and [assignment
map](hyp:a) [for every schedule in the class](hyp:𝒮) (B&A Definition 1: the identity must hold
"for all values of the potential outcomes"). -/
def UnbiasedOn (D : FiniteDesign Ω) (a : Ω → U → Bool) (𝒮 : Set (U → (U → Bool) → ℝ))
    (θ : (U → (U → Bool) → ℝ) → ℝ) (T : Ω → (U → ℝ) → ℝ) : Prop :=
  ∀ μ ∈ 𝒮, D.E (estimate a T μ) = θ μ

/-- [Every potential outcome of the schedule](hyp:μ) [lies in the set](hyp:𝒴) ([the
condition](goal)); `𝒴 = Set.Ioo 0 M` is B&A Assumption 1. -/
def InSet (𝒴 : Set ℝ) (μ : U → (U → Bool) → ℝ) : Prop := ∀ i z, μ i z ∈ 𝒴

/-- An event of probability zero fails at every design point of positive probability. -/
lemma not_of_Pr_eq_zero (D : FiniteDesign Ω) (A : Ω → Prop) [DecidablePred A]
    (h : D.Pr A = 0) {ω : Ω} (hω : D.p ω ≠ 0) : ¬ A ω := by
  intro hA
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun ω _ =>
    mul_nonneg (D.p_nonneg ω) (FiniteDesign.ind_nonneg A ω))).mp h ω (Finset.mem_univ ω)
  unfold FiniteDesign.ind at hterm
  rw [if_pos hA, mul_one] at hterm
  exact hω hterm

omit [Fintype U] in
/-- **Identification.** If [two schedules agree at every assignment the design can
produce](hyp:h), then [every functional of the design point and the observed outcomes has the
same expectation under both](goal): the law of the observed data is the same. -/
theorem E_obs_congr (D : FiniteDesign Ω) (a : Ω → U → Bool) {μ μ' : U → (U → Bool) → ℝ}
    (h : ∀ ω, D.p ω ≠ 0 → ∀ i, μ i (a ω) = μ' i (a ω)) (F : Ω → (U → ℝ) → ℝ) :
    D.E (fun ω => F ω (obs a μ ω)) = D.E (fun ω => F ω (obs a μ' ω)) := by
  unfold FiniteDesign.E
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hω : D.p ω = 0
  · rw [hω, zero_mul, zero_mul]
  · have : obs a μ ω = obs a μ' ω := funext (h ω hω)
    simp only [this]

omit [Fintype U] in
/-- If [two schedules in the class](hyp:hμ,hμ') [agree at every assignment the design can
produce](hyp:h) but [the estimand separates them](hyp:hθ), then [no estimator is unbiased for it
over the class](goal). -/
theorem not_unbiasedOn_of_agree (D : FiniteDesign Ω) (a : Ω → U → Bool)
    {𝒮 : Set (U → (U → Bool) → ℝ)} {θ : (U → (U → Bool) → ℝ) → ℝ} {μ μ' : U → (U → Bool) → ℝ}
    (hμ : μ ∈ 𝒮) (hμ' : μ' ∈ 𝒮) (h : ∀ ω, D.p ω ≠ 0 → ∀ i, μ i (a ω) = μ' i (a ω))
    (hθ : θ μ ≠ θ μ') (T : Ω → (U → ℝ) → ℝ) : ¬ UnbiasedOn D a 𝒮 θ T := by
  intro hT
  apply hθ
  rw [← hT μ hμ, ← hT μ' hμ']
  exact E_obs_congr D a h T

end Framework

/-! ### Reference groups -/

section Groups

variable {U : Type*} [Fintype U] [DecidableEq U] {Ω : Type*} [Fintype Ω]

/-- [The schedule](hyp:μ) [respects the reference groups](hyp:G) ([the condition](goal)): unit
`i`'s outcome depends on the assignment only through its restriction to `G i` (B&A v1 eq. (4),
`Yᵢ(Z) = Yᵢ(Z_{Gᵢ})`). -/
def RespectsGroups (G : U → Finset U) (μ : U → (U → Bool) → ℝ) : Prop :=
  ∀ i z z', (∀ j ∈ G i, z j = z' j) → μ i z = μ i z'

omit [DecidableEq U] in
/-- Arbitrary interference: with `G i = univ` [every schedule respects the groups](goal). -/
theorem respectsGroups_univ (μ : U → (U → Bool) → ℝ) :
    RespectsGroups (fun _ => Finset.univ) μ := fun i z z' h => by
  rw [show z = z' from funext fun j => h j (Finset.mem_univ j)]

/-- [Group exposure](goal): every unit of [the reference group](hyp:G) of [unit `i`](hyp:i)
receives [condition `x`](hyp:x) under [the assignment](hyp:z); B&A's `𝒵ᵢ⁽ᵏ⁾(A)` and
`𝒵ᵢ⁽ᵏ⁾(B)` when `G i` is the `k`-hop ball. -/
def grpExp (G : U → Finset U) (x : Bool) (i : U) (z : U → Bool) : Prop := ∀ j ∈ G i, z j = x

instance (G : U → Finset U) (x : Bool) (i : U) : DecidablePred (grpExp G x i) :=
  fun _ => inferInstanceAs (Decidable (∀ j ∈ G i, _))

omit [Fintype U] in
/-- Ugander et al.'s full neighborhood exposure is group exposure for closed neighborhoods. -/
theorem grpExp_cnbhd (Gr : Graph U) (x : Bool) (i : U) (z : U → Bool) :
    grpExp Gr.cnbhd x i z ↔ fullExp Gr x i z := Iff.rfl

omit [Fintype U] [DecidableEq U] in
/-- A [schedule that respects the groups](hyp:hμ) [is properly specified for the two group
exposures](goal). -/
theorem exposureSpec_of_respects {G : U → Finset U} {μ : U → (U → Bool) → ℝ}
    (hμ : RespectsGroups G μ) : ExposureSpec (grpExp G true) (grpExp G false) μ :=
  fun i z => ⟨fun h => hμ i z _ fun j hj => h j hj, fun h => hμ i z _ fun j hj => h j hj⟩

/-- The [HT estimator for the two group exposures](goal), as a function of [the design
point](hyp:ω) and [the observed outcomes](hyp:y); it uses [the design](hyp:D), [the assignment
map](hyp:a) and [the groups](hyp:G), but no potential outcome. -/
noncomputable def htGrp (D : FiniteDesign Ω) (a : Ω → U → Bool) (G : U → Finset U) (ω : Ω)
    (y : U → ℝ) : ℝ :=
  (1 / (Fintype.card U : ℝ)) * ∑ i,
    (expInd a (grpExp G true) i ω / expProb D a (grpExp G true) i
      - expInd a (grpExp G false) i ω / expProb D a (grpExp G false) i) * y i

theorem estimate_htGrp (D : FiniteDesign Ω) (a : Ω → U → Bool) (G : U → Finset U)
    (μ : U → (U → Bool) → ℝ) :
    estimate a (htGrp D a G) μ = htExp D a (grpExp G true) (grpExp G false) μ := rfl

/-- The class of schedules that [respect the groups](hyp:G) and [take values in the
set](hyp:𝒴) ([the class](goal)). -/
def grpClass (G : U → Finset U) (𝒴 : Set ℝ) : Set (U → (U → Bool) → ℝ) :=
  {μ | RespectsGroups G μ ∧ InSet 𝒴 μ}

/-- **Positivity suffices** (Aronow & Samii; Ugander et al.'s `E_htExp`): if [every unit's group
is all-treated](hyp:h1) and [all-control](hyp:h0) with positive probability, [`htGrp` is unbiased
for the global effect over every schedule that respects the groups](goal). -/
theorem unbiasedOn_htGrp (D : FiniteDesign Ω) (a : Ω → U → Bool) (G : U → Finset U)
    (𝒴 : Set ℝ) (h1 : ∀ i, expProb D a (grpExp G true) i ≠ 0)
    (h0 : ∀ i, expProb D a (grpExp G false) i ≠ 0) :
    UnbiasedOn D a (grpClass G 𝒴) gate (htGrp D a G) := fun μ hμ => by
  rw [estimate_htGrp]
  exact E_htExp D a _ _ μ (exposureSpec_of_respects hμ.1) h1 h0

/-- The schedule equal to [`y₁`](hyp:y₁) for [unit `i`](hyp:i) on [the event `S`](hyp:S) and to
[`y₀`](hyp:y₀) everywhere else ([the schedule](goal)). -/
def bumpSched (i : U) (S : (U → Bool) → Prop) [DecidablePred S] (y₀ y₁ : ℝ) :
    U → (U → Bool) → ℝ :=
  fun k z => if k = i ∧ S z then y₁ else y₀

lemma respectsGroups_bump (G : U → Finset U) (i : U) (x : Bool) (y₀ y₁ : ℝ) :
    RespectsGroups G (bumpSched i (grpExp G x i) y₀ y₁) := by
  intro k z z' h
  unfold bumpSched
  by_cases hk : k = i
  · subst hk
    have : grpExp G x k z ↔ grpExp G x k z' :=
      ⟨fun hz j hj => (h j hj) ▸ hz j hj, fun hz j hj => (h j hj).symm ▸ hz j hj⟩
    simp only [true_and, this]
  · simp [hk]

omit [Fintype U] in
lemma inSet_bump {𝒴 : Set ℝ} {y₀ y₁ : ℝ} (h₀ : y₀ ∈ 𝒴) (h₁ : y₁ ∈ 𝒴) (i : U)
    (S : (U → Bool) → Prop) [DecidablePred S] : InSet 𝒴 (bumpSched i S y₀ y₁) := by
  intro k z; unfold bumpSched; split_ifs <;> assumption

/-- The global effect of the bump schedule on the event `grpExp G x i`. -/
lemma gate_bump (G : U → Finset U) (x : Bool) (i : U) (y₀ y₁ : ℝ)
    (hne : (G i).Nonempty) :
    gate (bumpSched i (grpExp G x i) y₀ y₁)
      = (1 / (Fintype.card U : ℝ)) * (if x then y₁ - y₀ else y₀ - y₁) := by
  unfold gate bumpSched
  congr 1
  rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (fun h => absurd (mem_univ i) h)]
  obtain ⟨j, hj⟩ := hne
  have hT : grpExp G x i (fun _ => x) := fun _ _ => rfl
  have hF : ¬ grpExp G x i (fun _ => !x) := fun h => by
    have := h j hj; cases x <;> simp at this
  cases x
  · simp only [true_and, Bool.false_eq_true, if_false]
    rw [if_neg (show ¬ grpExp G false i (fun _ => true) from by simpa using hF),
      if_pos (show grpExp G false i (fun _ => false) from hT)]
  · simp only [true_and, if_true]
    rw [if_pos (show grpExp G true i (fun _ => true) from hT),
      if_neg (show ¬ grpExp G true i (fun _ => false) from by simpa using hF)]

/-- **Positivity is necessary.** If [unit `i`'s group is never all-exposed to
`x`](hyp:h) (probability zero) and [the outcome set has two distinct points](hyp:h₀,h₁,hne),
then [no estimator is unbiased for the global effect over the schedules that respect the
groups](goal): `Yᵢ(x, …, x)` is never observed and can be moved freely. -/
theorem not_unbiasedOn_gate_of_expProb_eq_zero (D : FiniteDesign Ω) (a : Ω → U → Bool)
    (G : U → Finset U) {𝒴 : Set ℝ} {y₀ y₁ : ℝ} (h₀ : y₀ ∈ 𝒴) (h₁ : y₁ ∈ 𝒴) (hne : y₀ ≠ y₁)
    (x : Bool) (i : U) (h : expProb D a (grpExp G x) i = 0)
    (T : Ω → (U → ℝ) → ℝ) : ¬ UnbiasedOn D a (grpClass G 𝒴) gate T := by
  have hG : (G i).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hGe
    have : expProb D a (grpExp G x) i = 1 := by
      unfold expProb FiniteDesign.Pr FiniteDesign.E FiniteDesign.ind
      simp only [grpExp, hGe, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, if_true,
        mul_one]
      exact D.p_sum
    rw [this] at h
    exact one_ne_zero h
  refine not_unbiasedOn_of_agree D a (μ := fun _ _ => y₀)
    (μ' := bumpSched i (grpExp G x i) y₀ y₁)
    (show RespectsGroups G _ ∧ InSet 𝒴 _ from ⟨fun _ _ _ _ => rfl, fun _ _ => h₀⟩)
    (show RespectsGroups G _ ∧ InSet 𝒴 _ from
      ⟨respectsGroups_bump G i x y₀ y₁, inSet_bump h₀ h₁ i _⟩)
    (fun ω hω k => ?_) ?_ T
  · have := not_of_Pr_eq_zero D (fun ω => grpExp G x i (a ω)) h hω
    simp [bumpSched, this]
  · have hN : (Fintype.card U : ℝ) ≠ 0 := by
      have : 0 < Fintype.card U := Fintype.card_pos_iff.mpr ⟨i⟩
      positivity
    rw [gate_bump G x i y₀ y₁ hG]
    have hg0 : gate (fun (_ : U) (_ : U → Bool) => y₀) = 0 := by simp [gate]
    rw [hg0]
    have hd : (y₁ - y₀) ≠ 0 := sub_ne_zero.mpr hne.symm
    have hd' : (y₀ - y₁) ≠ 0 := sub_ne_zero.mpr hne
    cases x <;> simp [hN, hd, hd']

/-- **Unbiased estimation of the global effect under reference-group interference.** For [any
design](hyp:D), [assignment map](hyp:a), [reference groups](hyp:G) and [outcome set with two
distinct points](hyp:h₀,h₁,hne), [some estimator is unbiased for the global effect over all
schedules that respect the groups iff every unit's group is all-treated and all-control with
positive probability](goal); the HT estimator `htGrp` is then one. -/
theorem exists_unbiased_gate_iff (D : FiniteDesign Ω) (a : Ω → U → Bool) (G : U → Finset U)
    {𝒴 : Set ℝ} {y₀ y₁ : ℝ} (h₀ : y₀ ∈ 𝒴) (h₁ : y₁ ∈ 𝒴) (hne : y₀ ≠ y₁) :
    (∃ T, UnbiasedOn D a (grpClass G 𝒴) gate T) ↔
      ∀ i, expProb D a (grpExp G true) i ≠ 0 ∧ expProb D a (grpExp G false) i ≠ 0 := by
  constructor
  · rintro ⟨T, hT⟩ i
    exact ⟨fun h => not_unbiasedOn_gate_of_expProb_eq_zero D a G h₀ h₁ hne true i h T hT,
      fun h => not_unbiasedOn_gate_of_expProb_eq_zero D a G h₀ h₁ hne false i h T hT⟩
  · intro h
    exact ⟨htGrp D a G, unbiasedOn_htGrp D a G 𝒴 (fun i => (h i).1) (fun i => (h i).2)⟩

end Groups

/-! ### Changing the estimand: the expected ATE (Sävje, Aronow & Hudgens) -/

section EATE

open Causalean.Experimentation.UnknownInterference

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- **The EATE escapes the impossibility.** Under [a Bernoulli design with interior treatment
probabilities](hyp:hp0,hp1,hp0',hp1'), [Sävje, Aronow & Hudgens's HT estimator, which uses only
the assignment and the observed outcomes, is unbiased for the expected ATE over every schedule,
under arbitrary interference](goal) (Causalean `htEst_unbiased`). -/
theorem unbiasedOn_htEst_EATE (p : U → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (hp0' : ∀ i, p i ≠ 0) (hp1' : ∀ i, (1 : ℝ) - p i ≠ 0) :
    UnbiasedOn (Causalean.Experimentation.DesignBased.bernoulliDesign p hp0 hp1) (fun z => z)
      Set.univ
      (EATE (Causalean.Experimentation.DesignBased.bernoulliDesign p hp0 hp1))
      (fun z y => (∑ i, ((if z i then (1 : ℝ) else 0) * y i / p i
        - (if z i then (0 : ℝ) else 1) * y i / (1 - p i))) / (Fintype.card U : ℝ)) :=
  fun μ _ => htEst_unbiased p hp0 hp1 hp0' hp1' μ

end EATE

end ExperimentLib
