/-
Wang & Jetsupphasuk (arXiv:2106.15074v5): the paper's assumptions as predicates on a design, the
estimators of eqs. (8), (9) and (10), and Proposition 1 under Assumption 1 as displayed. See
`docs/notes/wang-jetsupphasuk-proof-check.md`.

A design is any law `D` on the joint treatment histories `U → Fin T → Bool`; the confounders
`L j t` and outcomes `y i` are functions of the joint history (eq. (1)), so everything is
conditional on the non-treatment factors, as in the paper.

* `CondIndep`, `condP`: conditional independence and conditional probability for a finite design.
* `SeqExchangeable` (Assumption 1, with the realized `A_{-j}` inside the potential outcome),
  `PositivityWith` (Assumption 2, ends in the usual order), `NoAnticipation` (Assumption 3), `ANI`
  (Assumption 4), `BoundedPO` (Assumption 5).
* `pscore` (the propensity `e_j(a; V_j)`), `stabW` (the stabilized weight).
* `ipw_eq_of_seqExchangeable`, `ipwAMR_pscore_eq_amr`: **Proposition 1** for `T` periods. Assumption
  1 is what the fifth equality of the paper's proof uses; no restriction on how the other units'
  treatments are assigned is needed beyond it.
* `thetaTilde`, `nbhdMoment`, `hPrinted`, `hIntended`, `kernelMoment`, `jSum`: the quantities in the
  conditions of Theorems 1 and 2.
* `gram`, `betaHat` (eq. (8)), `residY`, `hacUnif` (eq. (9)), `hacUnifPos` (eq. (10)).
-/
module

public import ExperimentLib.Papers.WangJetsupphasuk.WangJetsupphasukSeq
public import ExperimentLib.ForMathlib.LinearAlgebra.Matrix.PosPart
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

open scoped BigOperators Classical
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib
namespace WangJetsupphasuk

/-! ### Conditional probability and independence for a finite design -/

section Cond

variable {Ω ξ ζ ν : Type*} [Fintype Ω]

/-- The [indicator of a proposition](goal), as a real number. -/
noncomputable def pInd (P : Prop) : ℝ := if P then 1 else 0

@[simp] lemma pInd_true : pInd True = 1 := by simp [pInd]

@[simp] lemma pInd_false : pInd False = 0 := by simp [pInd]

lemma pInd_of {P : Prop} (h : P) : pInd P = 1 := by simp [pInd, h]

lemma pInd_not {P : Prop} (h : ¬ P) : pInd P = 0 := by simp [pInd, h]

lemma pInd_and (P Q : Prop) : pInd (P ∧ Q) = pInd Q * pInd P := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

/-- [`X ⊥ Z | V`](goal) under [a finite design](hyp:D), for [three
statistics](hyp:X,Z,V): `P(X = x, Z = z, V = v) P(V = v) = P(X = x, V = v) P(Z = z, V = v)` for
all values. -/
def CondIndep (D : FiniteDesign Ω) (X : Ω → ξ) (Z : Ω → ζ) (V : Ω → ν) : Prop :=
  ∀ x z v, D.Pr (fun ω => X ω = x ∧ Z ω = z ∧ V ω = v) * D.Pr (fun ω => V ω = v)
    = D.Pr (fun ω => X ω = x ∧ V ω = v) * D.Pr (fun ω => Z ω = z ∧ V ω = v)

/-- The [conditional probability `P(Z = z | V)`](goal) at [an outcome](hyp:ω), under [a finite
design](hyp:D), for [a statistic](hyp:Z), [a value](hyp:z), and [a conditioning
statistic](hyp:V). -/
noncomputable def condP (D : FiniteDesign Ω) (Z : Ω → ζ) (z : ζ) (V : Ω → ν) (ω : Ω) : ℝ :=
  D.Pr (fun ω' => Z ω' = z ∧ V ω' = V ω) / D.Pr (fun ω' => V ω' = V ω)

/-- The conditional probability depends on the outcome through `V` only. -/
lemma condP_congr (D : FiniteDesign Ω) (Z : Ω → ζ) (z : ζ) (V : Ω → ν) {ω ω' : Ω}
    (h : V ω = V ω') : condP D Z z V ω = condP D Z z V ω' := by
  unfold condP; rw [h]

lemma Pr_eq_pInd (D : FiniteDesign Ω) (A : Ω → Prop) [DecidablePred A] :
    D.Pr A = D.E (fun ω => pInd (A ω)) :=
  D.E_congr fun ω => by by_cases h : A ω <;> simp [FiniteDesign.ind, pInd, h]

lemma Pr_eq_sum (D : FiniteDesign Ω) (A : Ω → Prop) [DecidablePred A] :
    D.Pr A = ∑ ω, if A ω then D.p ω else 0 := by
  unfold FiniteDesign.Pr FiniteDesign.E FiniteDesign.ind
  exact Finset.sum_congr rfl fun ω _ => by split_ifs <;> simp

lemma Pr_pos_of (D : FiniteDesign Ω) (A : Ω → Prop) [DecidablePred A] {ω : Ω} (hA : A ω)
    (hp : D.p ω ≠ 0) :
    0 < D.Pr A := by
  rw [Pr_eq_sum]
  refine Finset.sum_pos' (fun w _ => ?_) ⟨ω, Finset.mem_univ _, ?_⟩
  · split_ifs
    · exact D.p_nonneg w
    · exact le_rfl
  · rw [ite_eq_left hA]; exact lt_of_le_of_ne (D.p_nonneg ω) (Ne.symm hp)

/-- **One step of the iterated expectation.** If [`X ⊥ Z | V`](hyp:h), [`φ` is a function of
`V`](hyp:hφ), and [`P(Z = z | V)` is nonzero on the support](hyp:hpos), then
[`E[φ 1{Z = z}/P(Z = z | V) · f(X)] = E[φ f(X)]`](goal). -/
theorem E_ipw_step (D : FiniteDesign Ω) {X : Ω → ξ} {Z : Ω → ζ} {V : Ω → ν}
    (h : CondIndep D X Z V) (z : ζ) (hpos : ∀ ω, D.p ω ≠ 0 → condP D Z z V ω ≠ 0)
    (φ : Ω → ℝ) (hφ : ∀ ω ω', V ω = V ω' → φ ω = φ ω') (f : ξ → ℝ) :
    D.E (fun ω => φ ω * ((if Z ω = z then (1 : ℝ) else 0) / condP D Z z V ω) * f (X ω))
      = D.E (fun ω => φ ω * f (X ω)) := by
  unfold FiniteDesign.E
  have hmaps : ∀ ω ∈ (univ : Finset Ω), (X ω, V ω) ∈ univ.image (fun ω => (X ω, V ω)) :=
    fun ω _ => Finset.mem_image_of_mem _ (Finset.mem_univ ω)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun y hy => ?_
  obtain ⟨ω₀, -, rfl⟩ := Finset.mem_image.mp hy
  have hfib : ∀ ω ∈ univ.filter (fun ω => (X ω, V ω) = (X ω₀, V ω₀)),
      X ω = X ω₀ ∧ V ω = V ω₀ := fun ω hω => by
    simpa [Prod.ext_iff] using (Finset.mem_filter.mp hω).2
  have hL : ∑ ω ∈ univ.filter (fun ω => (X ω, V ω) = (X ω₀, V ω₀)),
      D.p ω * (φ ω * ((if Z ω = z then (1 : ℝ) else 0) / condP D Z z V ω) * f (X ω))
      = φ ω₀ * f (X ω₀) / condP D Z z V ω₀
        * D.Pr (fun ω => X ω = X ω₀ ∧ Z ω = z ∧ V ω = V ω₀) := by
    rw [Pr_eq_sum, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hω : X ω = X ω₀ ∧ V ω = V ω₀
    · have hc : condP D Z z V ω = condP D Z z V ω₀ := by unfold condP; rw [hω.2]
      rw [ite_eq_left (Prod.ext hω.1 hω.2), hc, hφ ω ω₀ hω.2, hω.1]
      by_cases hz : Z ω = z
      · rw [ite_eq_left hz, ite_eq_left ⟨rfl, hz, hω.2⟩]; ring
      · rw [ite_eq_right hz, ite_eq_right (fun h' => hz h'.2.1)]; ring
    · rw [ite_eq_right (fun h' => hω ⟨congrArg Prod.fst h', congrArg Prod.snd h'⟩),
        ite_eq_right (fun h' => hω ⟨h'.1, h'.2.2⟩), mul_zero]
  have hR : ∑ ω ∈ univ.filter (fun ω => (X ω, V ω) = (X ω₀, V ω₀)), D.p ω * (φ ω * f (X ω))
      = φ ω₀ * f (X ω₀) * D.Pr (fun ω => X ω = X ω₀ ∧ V ω = V ω₀) := by
    rw [Pr_eq_sum, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hω : X ω = X ω₀ ∧ V ω = V ω₀
    · rw [ite_eq_left (Prod.ext hω.1 hω.2), ite_eq_left hω, hφ ω ω₀ hω.2, hω.1]; ring
    · rw [ite_eq_right (fun h' => hω ⟨congrArg Prod.fst h', congrArg Prod.snd h'⟩),
        ite_eq_right hω, mul_zero]
  rw [hL, hR]
  by_cases hsupp : ∃ ω, V ω = V ω₀ ∧ D.p ω ≠ 0
  · obtain ⟨ω₁, hV, hp⟩ := hsupp
    have hc : condP D Z z V ω₀ ≠ 0 := by
      have := hpos ω₁ hp
      unfold condP at this ⊢
      rwa [hV] at this
    have hci := h (X ω₀) z (V ω₀)
    unfold condP at hc ⊢
    have h1 : D.Pr (fun ω' => Z ω' = z ∧ V ω' = V ω₀) ≠ 0 := fun h0 => hc (by rw [h0, zero_div])
    have h2 : D.Pr (fun ω' => V ω' = V ω₀) ≠ 0 := fun h0 => hc (by rw [h0, div_zero])
    field_simp
    linear_combination (φ ω₀ * f (X ω₀)) * hci
  · push Not at hsupp
    have h1 : D.Pr (fun ω => X ω = X ω₀ ∧ Z ω = z ∧ V ω = V ω₀) = 0 := by
      rw [Pr_eq_sum]
      exact Finset.sum_eq_zero fun ω _ => by
        split_ifs with h'
        · exact hsupp ω h'.2.2
        · rfl
    have h2 : D.Pr (fun ω => X ω = X ω₀ ∧ V ω = V ω₀) = 0 := by
      rw [Pr_eq_sum]
      exact Finset.sum_eq_zero fun ω _ => by
        split_ifs with h'
        · exact hsupp ω h'.2
        · rfl
    rw [h1, h2, mul_zero, mul_zero]

/-- A sufficient condition for [conditional independence](goal): [given `V`, the value `Z = z`
has probability `k z V` whatever `X` is](hyp:h). -/
theorem condIndep_of_kernel (D : FiniteDesign Ω) (X : Ω → ξ) (Z : Ω → ζ) (V : Ω → ν)
    (k : ζ → ν → ℝ)
    (h : ∀ (g : ξ → ℝ) z v, D.E (fun ω => g (X ω) * pInd (V ω = v) * pInd (Z ω = z))
      = k z v * D.E (fun ω => g (X ω) * pInd (V ω = v))) :
    CondIndep D X Z V := by
  intro x z v
  have h1 := h (fun x' => pInd (x' = x)) z v
  have h2 := h (fun _ => 1) z v
  simp only [one_mul] at h2
  have e1 : ∀ ω, pInd (X ω = x ∧ Z ω = z ∧ V ω = v)
      = pInd (X ω = x) * pInd (V ω = v) * pInd (Z ω = z) := fun ω => by
    rw [pInd_and, pInd_and]; ring
  have e2 : ∀ ω, pInd (X ω = x ∧ V ω = v) = pInd (X ω = x) * pInd (V ω = v) := fun ω => by
    rw [pInd_and]; ring
  have e3 : ∀ ω, pInd (Z ω = z ∧ V ω = v) = pInd (V ω = v) * pInd (Z ω = z) := fun ω =>
    pInd_and _ _
  rw [Pr_eq_pInd, Pr_eq_pInd, Pr_eq_pInd, Pr_eq_pInd, D.E_congr e1, D.E_congr e2, D.E_congr e3,
    h1, h2]
  ring

/-- Under the same condition [the conditional probability is the kernel](goal), on the support. -/
theorem condP_eq_of_kernel (D : FiniteDesign Ω) (Z : Ω → ζ) (V : Ω → ν) (k : ζ → ν → ℝ)
    (h : ∀ z v, D.E (fun ω => pInd (V ω = v) * pInd (Z ω = z))
      = k z v * D.E (fun ω => pInd (V ω = v))) (z : ζ) {ω : Ω}
    (hp : D.p ω ≠ 0) : condP D Z z V ω = k z (V ω) := by
  have hV := (Pr_pos_of D (fun ω' => V ω' = V ω) (ω := ω) rfl hp).ne'
  have h' : D.Pr (fun ω' => Z ω' = z ∧ V ω' = V ω) = k z (V ω) * D.Pr (fun ω' => V ω' = V ω) := by
    rw [Pr_eq_pInd, Pr_eq_pInd, ← h, D.E_congr fun ω' => pInd_and _ _]
  unfold condP
  rw [h', mul_div_cancel_right₀ _ hV]

/-- [The conditional probabilities of the two treatment values sum to one](goal) on the support. -/
theorem condP_false_add_true (D : FiniteDesign Ω) (Z : Ω → Bool) (V : Ω → ν) {ω : Ω}
    (hp : D.p ω ≠ 0) : condP D Z false V ω + condP D Z true V ω = 1 := by
  unfold condP
  rw [← add_div]
  refine (div_eq_one_iff_eq (Pr_pos_of D (fun ω' => V ω' = V ω) (ω := ω) rfl hp).ne').2 ?_
  rw [Pr_eq_sum, Pr_eq_sum, Pr_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hw : V w = V ω <;> cases Z w <;> simp [hw]

end Cond

/-! ### The paper's assumptions -/

section Assumptions

variable {U ℓ : Type*} [Fintype U] [DecidableEq U] {T : ℕ}

/-- The [conditioning variables](goal) `V_j^{(t)} = (A_j^{(1:t−1)}, L_j^{(1:t)})` of [unit
`j`](hyp:j) in [period `t`](hyp:t), for [confounders](hyp:L), at [a joint history](hyp:ω). -/
def obsPast (L : U → Fin T → (U → Fin T → Bool) → ℓ) (j : U) (t : Fin T)
    (ω : U → Fin T → Bool) : ({s : Fin T // s < t} → Bool) × ({s : Fin T // s ≤ t} → ℓ) :=
  (fun s => ω j s, fun s => L j s ω)

/-- **Assumption 1 (sequential exchangeability)**, as displayed, with `A_{-j}` the treatments the
other units realize: for [all `i`, `j`, `t`, and `a`, the pair `Y_i(a, A_{-j})`,
`L_i^{(t+1)}(a, A_{-j})` is independent of `A_j^{(t)}` given `V_j^{(t)}`](goal). In the last period
there is no `L^{(t+1)}` and the condition concerns the outcome alone. -/
def SeqExchangeable (D : FiniteDesign (U → Fin T → Bool))
    (L : U → Fin T → (U → Fin T → Bool) → ℓ) (y : U → (U → Fin T → Bool) → ℝ) : Prop :=
  ∀ (i j : U) (t : Fin T) (a : Fin T → Bool), CondIndep D
    (fun ω => (y i (Function.update ω j a), if h : t.val + 1 < T then
      some (L i ⟨t.val + 1, h⟩ (Function.update ω j a)) else none))
    (fun ω => ω j t) (obsPast L j t)

/-- **Assumption 2 (positivity)**, with the ends of the interval in the usual order and [one
`η`](hyp:η) for all units and periods: [`η ≤ P(A_j^{(t)} = 1 | V_j^{(t)}) ≤ 1 − η`](goal) on the
support. -/
def PositivityWith (D : FiniteDesign (U → Fin T → Bool))
    (L : U → Fin T → (U → Fin T → Bool) → ℓ) (η : ℝ) : Prop :=
  ∀ j t ω, D.p ω ≠ 0 → η ≤ condP D (fun w => w j t) true (obsPast L j t) ω
    ∧ condP D (fun w => w j t) true (obsPast L j t) ω ≤ 1 - η

/-- **Assumption 3 (no anticipation)**: [period-`t` confounders depend only on treatments before
`t`](goal). -/
def NoAnticipation (L : U → Fin T → (U → Fin T → Bool) → ℓ) : Prop :=
  ∀ i t ω ω', (∀ k s, s < t → ω k s = ω' k s) → L i t ω = L i t ω'

/-- **Assumption 4 (approximate neighborhood interference)**: with `A_{i,p}` equal to the realized
histories within [proximity](hyp:dist) `p` of `i` and to an independent copy outside,
[`E|Y_i(A) − Y_i(A_{i,p})| ≤ θ_p`](goal) for every unit and every `p`. -/
def ANI (D : FiniteDesign (U → Fin T → Bool)) (y : U → (U → Fin T → Bool) → ℝ)
    (dist : U → U → ℕ) (θ : ℕ → ℝ) : Prop :=
  ∀ i p, D.E (fun ω => D.E (fun ω' =>
    |y i ω - y i (fun k => if dist i k ≤ p then ω k else ω' k)|)) ≤ θ p

/-- **Assumption 5 (bounded potential outcomes)**: [`|Y_i(a)| ≤ B` for every unit and
history](goal). -/
def BoundedPO (y : U → (U → Fin T → Bool) → ℝ) (B : ℝ) : Prop := ∀ i ω, |y i ω| ≤ B

/-- The [propensity score](goal) `e_j(a; V_j) = ∏_t P(A_j^{(t)} = a_t | V_j^{(t)})` of [a
history](hyp:a), at [a joint history](hyp:ω). -/
noncomputable def pscore (D : FiniteDesign (U → Fin T → Bool))
    (L : U → Fin T → (U → Fin T → Bool) → ℓ) (j : U) (a : Fin T → Bool)
    (ω : U → Fin T → Bool) : ℝ :=
  ∏ t, condP D (fun w => w j t) (a t) (obsPast L j t) ω

/-- The [stabilized weight](goal) of eq. (8),
`w_j = ∏_s P(A_j^{(s)} | A_j^{(1:s−1)})/e(A_j; V_j)`, at [a joint history](hyp:ω). -/
noncomputable def stabW (D : FiniteDesign (U → Fin T → Bool))
    (L : U → Fin T → (U → Fin T → Bool) → ℓ) (j : U) (ω : U → Fin T → Bool) : ℝ :=
  (∏ t, condP D (fun w => w j t) (ω j t) (fun w (s : {s : Fin T // s < t}) => w j s) ω)
    / pscore D L j (ω j) ω

/-! ### Proposition 1 -/

omit [Fintype U] [DecidableEq U] in
/-- `V_j^{(t)}` determines `V_j^{(s)}` for `s ≤ t`. -/
lemma obsPast_mono (L : U → Fin T → (U → Fin T → Bool) → ℓ) (j : U) {s t : Fin T} (hst : s ≤ t)
    {ω ω' : U → Fin T → Bool} (h : obsPast L j t ω = obsPast L j t ω') :
    obsPast L j s ω = obsPast L j s ω' := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  refine Prod.ext (funext fun r => ?_) (funext fun r => ?_)
  · exact congrFun h1 ⟨r.1, lt_of_lt_of_le r.2 hst⟩
  · exact congrFun h2 ⟨r.1, r.2.trans hst⟩

/-- **Proposition 1, one pair of units.** If [Assumption 1 holds as displayed](hyp:h) and [the
conditional probabilities of `a` are nonzero on the support](hyp:hpos), then [the IPW term
`E[1{A_j = a} Y_i/e_j(a; V_j)]` equals `E[Y_i(a, A_{-j})]`](goal), the paper's `μ_{i;j}(a)` with the
realized `A_{-j}`. The proof is the paper's: peel off one period at a time, from the last. -/
theorem ipw_eq_of_seqExchangeable (D : FiniteDesign (U → Fin T → Bool))
    (L : U → Fin T → (U → Fin T → Bool) → ℓ) (y : U → (U → Fin T → Bool) → ℝ)
    (h : SeqExchangeable D L y) (i j : U) (a : Fin T → Bool)
    (hpos : ∀ t ω, D.p ω ≠ 0 → condP D (fun w => w j t) (a t) (obsPast L j t) ω ≠ 0) :
    D.E (fun ω => (if ω j = a then (1 : ℝ) else 0) * y i ω / pscore D L j a ω)
      = D.E (fun ω => y i (Function.update ω j a)) := by
  set F : Fin T → (U → Fin T → Bool) → ℝ := fun t ω =>
    (if ω j t = a t then (1 : ℝ) else 0) / condP D (fun w => w j t) (a t) (obsPast L j t) ω
    with hF
  set W : ℕ → (U → Fin T → Bool) → ℝ := fun m ω => ∏ t, if t.val < m then F t ω else 1 with hW
  have hstep : ∀ m, m ≤ T → D.E (fun ω => W m ω * y i (Function.update ω j a))
      = D.E (fun ω => y i (Function.update ω j a)) := by
    intro m
    induction m with
    | zero => intro _; exact D.E_congr fun ω => by simp [hW]
    | succ m ih =>
      intro hm
      rw [← ih (Nat.le_of_succ_le hm)]
      have hmT : m < T := hm
      have hsucc : ∀ ω, W (m + 1) ω = W m ω * F ⟨m, hmT⟩ ω := by
        intro ω
        simp only [hW]
        rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ (⟨m, hmT⟩ : Fin T)),
          ← Finset.mul_prod_erase univ (fun t : Fin T => if t.val < m then F t ω else 1)
            (Finset.mem_univ (⟨m, hmT⟩ : Fin T))]
        simp only [Nat.lt_succ_self, ite_true, lt_irrefl, ite_false, one_mul]
        rw [mul_comm]
        congr 1
        refine Finset.prod_congr rfl fun t ht => ?_
        have hne : t.val ≠ m := fun h' => (Finset.ne_of_mem_erase ht) (Fin.ext h')
        have : t.val < m + 1 ↔ t.val < m := by omega
        simp only [this]
      have hmeas : ∀ ω ω', obsPast L j ⟨m, hmT⟩ ω = obsPast L j ⟨m, hmT⟩ ω' → W m ω = W m ω' := by
        intro ω ω' hV
        simp only [hW]
        refine Finset.prod_congr rfl fun t _ => ?_
        by_cases ht : t.val < m
        · have hlt : t < (⟨m, hmT⟩ : Fin T) := ht
          have h1 : ω j t = ω' j t := congrFun (congrArg Prod.fst hV) ⟨t, hlt⟩
          have h2 := obsPast_mono L j hlt.le hV
          simp only [ht, ite_true, hF, h1]
          rw [condP_congr D (fun w => w j t) (a t) (obsPast L j t) h2]
        · simp only [ht, ite_false]
      have := E_ipw_step D (h i j ⟨m, hmT⟩ a) (a ⟨m, hmT⟩) (hpos ⟨m, hmT⟩) (W m) hmeas Prod.fst
      rw [← this]
      exact D.E_congr fun ω => by
        rw [hsucc]; simp only [hF]; congr!
  rw [← hstep T le_rfl]
  refine D.E_congr fun ω => ?_
  have hWT : W T ω = (∏ t, if ω j t = a t then (1 : ℝ) else 0) / pscore D L j a ω := by
    simp only [hW, Fin.is_lt, ite_true, hF, pscore, Finset.prod_div_distrib]
  rw [hWT]
  by_cases hω : ω j = a
  · rw [ite_eq_left hω, Finset.prod_eq_one (fun t _ => by rw [ite_eq_left (congrFun hω t)]),
      show Function.update ω j a = ω by rw [← hω, Function.update_eq_self]]
    ring
  · obtain ⟨t, ht⟩ := Function.ne_iff.mp hω
    rw [ite_eq_right hω, Finset.prod_eq_zero (Finset.mem_univ t) (by rw [ite_eq_right ht])]
    ring

/-- **Proposition 1 (eq. (7)), `T` periods.** If [Assumption 1 holds as displayed, with the
realized `A_{-j}`](hyp:h), and [the conditional probabilities of `a` are nonzero on the
support](hyp:hpos) (Assumption 2), then
[`(1/N) ∑_j E[1{A_j = a} μ_j(d)/e_j(a; V_j)] = μ(a; d)`](goal) for [all proximity sets](hyp:Ω). -/
theorem ipwAMR_pscore_eq_amr (D : FiniteDesign (U → Fin T → Bool))
    (L : U → Fin T → (U → Fin T → Bool) → ℓ) (y : U → (U → Fin T → Bool) → ℝ)
    (h : SeqExchangeable D L y) (a : Fin T → Bool)
    (hpos : ∀ j t ω, D.p ω ≠ 0 → condP D (fun w => w j t) (a t) (obsPast L j t) ω ≠ 0)
    (Ω : U → Finset U) :
    (1 / (Fintype.card U : ℝ)) * ∑ j, D.E (fun ω =>
        (if ω j = a then (1 : ℝ) else 0) * transOutcome Ω y j ω / pscore D L j a ω)
      = amr D y Ω a := by
  unfold amr amrUnit
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hpt : ∀ ω, (if ω j = a then (1 : ℝ) else 0) * transOutcome Ω y j ω / pscore D L j a ω
      = proxAvg Ω (fun i => (if ω j = a then (1 : ℝ) else 0) * y i ω / pscore D L j a ω) j := by
    intro ω
    unfold transOutcome proxAvg
    rw [mul_div_assoc', div_right_comm, Finset.mul_sum, Finset.sum_div]
  rw [D.E_congr hpt, E_proxAvg D Ω
    (fun i ω => (if ω j = a then (1 : ℝ) else 0) * y i ω / pscore D L j a ω) j]
  unfold proxAvg margPO
  congr 1
  exact Finset.sum_congr rfl fun i _ => ipw_eq_of_seqExchangeable D L y h i j a (hpos j)

/-- Positivity for one `η` bounds the conditional probability of either treatment away from
zero, so it gives the hypothesis of Proposition 1. -/
theorem condP_ne_zero_of_positivity {D : FiniteDesign (U → Fin T → Bool)}
    {L : U → Fin T → (U → Fin T → Bool) → ℓ} {η : ℝ} (hη : 0 < η) (h : PositivityWith D L η)
    (j : U) (t : Fin T) (b : Bool) (ω : U → Fin T → Bool) (hp : D.p ω ≠ 0) :
    condP D (fun w => w j t) b (obsPast L j t) ω ≠ 0 := by
  obtain ⟨h1, h2⟩ := h j t ω hp
  cases b
  · have hsum := condP_false_add_true D (fun w => w j t) (obsPast L j t) hp
    linarith
  · linarith

end Assumptions

/-! ### The quantities in the conditions of Theorems 1 and 2 -/

section Conditions

variable {U : Type*} [Fintype U]

/-- The [paper's `θ̃_{N,p}(d)`](goal): `θ_{⌊p/2⌋}` for `p > 2d` and `1` for `p ≤ 2d`. -/
def thetaTilde (θ : ℕ → ℝ) (d p : ℕ) : ℝ := if 2 * d < p then θ (p / 2) else 1

/-- The [neighborhood moment](goal) `M_N(q, k) = (1/N) ∑_i |N(i, q)|^k` for [a proximity
metric](hyp:dist). -/
noncomputable def nbhdMoment (dist : U → U → ℕ) (q k : ℕ) : ℝ :=
  (1 / (Fintype.card U : ℝ)) * ∑ i, ((univ.filter fun j => dist i j ≤ q).card : ℝ) ^ k

/-- The [proximity of the pairs](goal) `{i, i'}` and `{j, j'}`. -/
def pairDist (dist : U → U → ℕ) (i j i' j' : U) : ℕ :=
  min (min (dist i j) (dist i j')) (min (dist i' j) (dist i' j'))

/-- The [size of the set `H_N(p, q)` as printed](goal): quadruples `(i, j, i', j')` with
`j' ∈ N(i, q)`, `j' ∈ N(j, q)`, and `d({i, i'}, {j, j'}) = p`; `i'` is otherwise free. -/
noncomputable def hPrinted (dist : U → U → ℕ) (p q : ℕ) : ℝ :=
  ∑ i, ∑ j, ∑ i', ∑ j', pInd ((dist i j' ≤ q ∧ dist j j' ≤ q) ∧ pairDist dist i j i' j' = p)

/-- The [size of `H_N(p, q)` with `i' ∈ N(i, q)`](goal), the definition in the source the paper
follows. -/
noncomputable def hIntended (dist : U → U → ℕ) (p q : ℕ) : ℝ :=
  ∑ i, ∑ j, ∑ i', ∑ j', pInd ((dist i i' ≤ q ∧ dist j j' ≤ q) ∧ pairDist dist i j i' j' = p)

/-- The [kernel moment](goal) `(1/N) ∑_i |∑_j K_ij|^k` of [a kernel matrix](hyp:K). -/
noncomputable def kernelMoment (K : Matrix U U ℝ) (k : ℕ) : ℝ :=
  (1 / (Fintype.card U : ℝ)) * ∑ i, |∑ j, K i j| ^ k

/-- The [quantity `J_N(p, d̄)`](goal): `∑_{i,j} 1{d_ij = p} ∑_k |K_ik| ∑_l |K_jl|`. -/
noncomputable def jSum (dist : U → U → ℕ) (K : Matrix U U ℝ) (p : ℕ) : ℝ :=
  ∑ i, ∑ j, pInd (dist i j = p) * ((∑ k, |K i k|) * ∑ l, |K j l|)

end Conditions

/-! ### The estimators of eqs. (8), (9) and (10) -/

section Estimators

variable {U κ : Type*} [Fintype U] [DecidableEq U] [Fintype κ] [DecidableEq κ]

/-- The [weighted Gram matrix](goal) `M'WM = ∑_j w_j m_j m_j'` for [weights](hyp:w) and
[regressors](hyp:m). -/
def gram (w : U → ℝ) (m : U → κ → ℝ) : Matrix κ κ ℝ :=
  Matrix.of fun k l => ∑ j, w j * m j k * m j l

/-- The [WLS estimator of eq. (8)](goal), `β̂ = (M'WM)⁻¹ M'W μ(d)`, for [weights](hyp:w),
[regressors](hyp:m), and [transformed outcomes](hyp:v). When `M'WM` is singular Lean's inverse is
`0` and so is `β̂`. -/
noncomputable def betaHat (w : U → ℝ) (m : U → κ → ℝ) (v : U → ℝ) : κ → ℝ :=
  (gram w m)⁻¹.mulVec fun k => ∑ j, w j * m j k * v j

/-- The [outcome-level residual](goal) `ε̂_{Yi}(d) = Z_i Y_i − ∑_k 1{i ∈ Ω_k} w_k m_k m_k'β̂/|Ω_k|`,
for [proximity sets](hyp:Ω), [weights](hyp:w), [regressors](hyp:m), [outcomes](hyp:Y), and
[coefficients](hyp:β); `Z_i = ∑_k 1{i ∈ Ω_k} w_k m_k/|Ω_k|`, the `i`-th column of `M'WD(d)`. -/
noncomputable def residY (Ω : U → Finset U) (w : U → ℝ) (m : U → κ → ℝ) (Y : U → ℝ) (β : κ → ℝ)
    (i : U) (l : κ) : ℝ :=
  (∑ k ∈ univ.filter (fun k => i ∈ Ω k), w k * m k l / ((Ω k).card : ℝ)) * Y i
    - ∑ k ∈ univ.filter (fun k => i ∈ Ω k), w k * m k l * (m k ⬝ᵥ β) / ((Ω k).card : ℝ)

/-- The [HAC covariance estimator](goal) `N (M'WM)⁻¹ (ε̂_Y' K ε̂_Y) (M'WM)⁻¹` of eq. (9), for [a
kernel matrix](hyp:K). With `K⁺` (`posPart`) in place of `K` it is eq. (10). -/
noncomputable def hacCov (K : Matrix U U ℝ) (Ω : U → Finset U) (w : U → ℝ) (m : U → κ → ℝ)
    (Y : U → ℝ) (β : κ → ℝ) : Matrix κ κ ℝ :=
  (Fintype.card U : ℝ) • ((gram w m)⁻¹
    * ((Matrix.of (residY Ω w m Y β)).transpose * K * Matrix.of (residY Ω w m Y β))
    * (gram w m)⁻¹)

/-- The [uniform kernel](goal) `K_ij = 1{d_ij ≤ b}` of [a proximity metric](hyp:dist) and [a
bandwidth](hyp:b). -/
def unifKernel (dist : U → U → ℕ) (b : ℕ) : Matrix U U ℝ :=
  Matrix.of fun i j => if dist i j ≤ b then 1 else 0

/-- [Eq. (9)](goal): the HAC estimator with the uniform kernel `K_ij = 1{d_ij ≤ d̄}`. -/
noncomputable def hacUnif (dist : U → U → ℕ) (b : ℕ) (Ω : U → Finset U) (w : U → ℝ)
    (m : U → κ → ℝ) (Y : U → ℝ) (β : κ → ℝ) : Matrix κ κ ℝ :=
  hacCov (unifKernel dist b) Ω w m Y β

/-- [Eq. (10)](goal): the HAC estimator with the positive part `K⁺` of the uniform kernel, which
is [symmetric](hyp:hK) for a symmetric proximity metric. -/
noncomputable def hacUnifPos (dist : U → U → ℕ) (b : ℕ) (hK : (unifKernel dist b).IsHermitian)
    (Ω : U → Finset U) (w : U → ℝ) (m : U → κ → ℝ) (Y : U → ℝ) (β : κ → ℝ) : Matrix κ κ ℝ :=
  hacCov (posPart hK) Ω w m Y β

end Estimators

end WangJetsupphasuk
end ExperimentLib
