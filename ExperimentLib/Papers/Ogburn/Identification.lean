/-
Ogburn et al., §3.1–§3.2: identification by the g-formula.

`BlockIndep` says the joint law of the pre-outcome errors `(ε_C, ε_X)` and the outcome errors
`ε_Y` is a product; it is implied by (A1), which makes all three error vectors independent, and
it is all identification uses. Under it the counterfactual mean of unit `i` under an intervention
`V*` is `∑_{v,w} h*ᵢ(v, w) mᵢ(v, w)` whenever positivity holds (`gFormula_unit`), and the average
over units is eq. (3) with a unit-specific regression (`gFormula`).

The paper writes eqs. (2), (3) and the §4.1 display with one regression `m` for every unit. The
pooled versions `hBar`, `qBar`, `mPool` and `psiPool` formalize that reading: `mPool` is what a
single regression fitted on the pooled sample `(Vᵢ, Wᵢ, Yᵢ)` estimates. It equals the causal
quantity when the units' outcome means agree (`gFormula_pooled`); `IdCounterexamples.lean` shows
that it can fail otherwise.
-/
module

public import ExperimentLib.Papers.Ogburn.Moments

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib
namespace Ogburn

/-! ### (A1) and the finite g-formula -/

section GFormula

variable {ΩA ΩY : Type*} [Fintype ΩA] [Fintype ΩY]
variable (P : FiniteDesign (ΩA × ΩY)) (PA : FiniteDesign ΩA) (PY : FiniteDesign ΩY)
variable {ι 𝒱 𝒲 : Type*} [Fintype ι] [Fintype 𝒱] [Fintype 𝒲] [DecidableEq 𝒱] [DecidableEq 𝒲]

/-- **Assumption (A1), in the form identification uses.** [The joint law `P` of the
pre-outcome randomness `a` (covariate errors, treatment errors and any intervention
randomization) and the outcome errors `b`](hyp:P) is [the product of a law `PA` of `a` and a law
`PY` of `b`](goal). Each factor is an arbitrary joint law, so the errors within each block may
be dependent at any range ("latent variable dependence"). -/
def BlockIndep : Prop := ∀ a b, P.p (a, b) = PA.p a * PY.p b

/-- Under [(A1)](hyp:h), [`E[F(a, b)] = E_a[E_b F(a, b)]`](goal). -/
lemma E_of_blockIndep (h : BlockIndep P PA PY) (F : ΩA → ΩY → ℝ) :
    P.E (fun ω => F ω.1 ω.2) = PA.E (fun a => PY.E (F a)) := by
  unfold FiniteDesign.E
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [h a b]; ring

/-- Under [(A1)](hyp:h), [a statistic of the pre-outcome randomness has the same mean under `P`
and `PA`](goal). -/
lemma E_fst_of_blockIndep (h : BlockIndep P PA PY) (G : ΩA → ℝ) :
    P.E (fun ω => G ω.1) = PA.E G := by
  rw [E_of_blockIndep P PA PY h (fun a _ => G a)]
  exact PA.E_congr fun a => PY.E_const _

/-- [A unit-indexed summary of the pre-outcome randomness, read on the joint sample](goal). -/
def liftA {β : Type*} (V : ι → ΩA → β) : ι → ΩA × ΩY → β := fun i ω => V i ω.1

/-- The [observed outcome](goal) `Yᵢ = Fᵢ(Vᵢ, Wᵢ, b)` of [an outcome model `F`](hyp:F) at [the
observed summaries](hyp:V,W). -/
def Yobs (F : ι → 𝒱 → 𝒲 → ΩY → ℝ) (V : ι → ΩA → 𝒱) (W : ι → ΩA → 𝒲) :
    ι → ΩA × ΩY → ℝ :=
  fun i ω => F i (V i ω.1) (W i ω.1) ω.2

/-- The [counterfactual outcome](goal) `Y*ᵢ = Fᵢ(V*ᵢ, Wᵢ, b)`: [the same outcome model and
outcome errors](hyp:F) at [the counterfactual summary `V*ᵢ`](hyp:Vs). -/
def Ycf (F : ι → 𝒱 → 𝒲 → ΩY → ℝ) (Vs : ι → ΩA → 𝒱) (W : ι → ΩA → 𝒲) :
    ι → ΩA × ΩY → ℝ :=
  fun i ω => F i (Vs i ω.1) (W i ω.1) ω.2

/-- The [outcome-error mean](goal) `μᵢ(v, w) = E[Fᵢ(v, w, b)]`. -/
noncomputable def muY (F : ι → 𝒱 → 𝒲 → ΩY → ℝ) (i : ι) (v : 𝒱) (w : 𝒲) : ℝ :=
  PY.E (F i v w)

omit [Fintype ι] [Fintype 𝒱] [Fintype 𝒲] in
/-- Under [(A1)](hyp:h), [`hᵢ(v, w) = PA(Vᵢ = v, Wᵢ = w)`](goal). -/
lemma hJoint_lift (h : BlockIndep P PA PY) (V : ι → ΩA → 𝒱) (W : ι → ΩA → 𝒲) (i : ι)
    (v : 𝒱) (w : 𝒲) :
    hJoint P (liftA V) (liftA W) i v w = hJoint PA V W i v w := by
  unfold hJoint FiniteDesign.Pr
  exact E_fst_of_blockIndep P PA PY h (FiniteDesign.ind fun a => V i a = v ∧ W i a = w)

omit [Fintype ι] [Fintype 𝒱] [Fintype 𝒲] in
/-- Under [(A1)](hyp:h), [`qᵢ(v, w) = hᵢ(v, w) μᵢ(v, w)`](goal): within the cell the outcome is
`Fᵢ(v, w, b)`, and `b` is independent of the cell. -/
lemma qJoint_Yobs (h : BlockIndep P PA PY) (F : ι → 𝒱 → 𝒲 → ΩY → ℝ) (V : ι → ΩA → 𝒱)
    (W : ι → ΩA → 𝒲) (i : ι) (v : 𝒱) (w : 𝒲) :
    qJoint P (Yobs F V W) (liftA V) (liftA W) i v w
      = hJoint P (liftA V) (liftA W) i v w * muY PY F i v w := by
  have hpt : ∀ ω : ΩA × ΩY, Yobs F V W i ω
        * FiniteDesign.ind (fun ω => liftA V i ω = v ∧ liftA W i ω = w) ω
      = FiniteDesign.ind (fun a => V i a = v ∧ W i a = w) ω.1 * F i v w ω.2 := by
    intro ω
    by_cases hc : V i ω.1 = v ∧ W i ω.1 = w
    · simp [FiniteDesign.ind, liftA, Yobs, hc.1, hc.2]
    · have hc' : ¬ (liftA V i ω = v ∧ liftA W i ω = w) := hc
      simp [FiniteDesign.ind, hc, hc']
  unfold qJoint
  have hE := E_of_blockIndep P PA PY h
    (fun a b => FiniteDesign.ind (fun a => V i a = v ∧ W i a = w) a * F i v w b)
  rw [P.E_congr hpt, hE, hJoint_lift P PA PY h]
  unfold muY hJoint FiniteDesign.Pr
  rw [← PA.E_mul_const]
  exact PA.E_congr fun a => PY.E_const_mul _ _

omit [Fintype ι] in
/-- Under [(A1)](hyp:h), [`E[Y*ᵢ] = ∑_{v,w} h*ᵢ(v, w) μᵢ(v, w)`](goal). -/
lemma E_Ycf (h : BlockIndep P PA PY) (F : ι → 𝒱 → 𝒲 → ΩY → ℝ) (Vs : ι → ΩA → 𝒱)
    (W : ι → ΩA → 𝒲) (i : ι) :
    P.E (Ycf F Vs W i)
      = ∑ v, ∑ w, hJoint P (liftA Vs) (liftA W) i v w * muY PY F i v w := by
  rw [sum_hJoint_mul P (liftA Vs) (liftA W) i (muY PY F i)]
  have h1 := E_of_blockIndep P PA PY h (fun a b => F i (Vs i a) (W i a) b)
  have h2 := E_fst_of_blockIndep P PA PY h (fun a => muY PY F i (Vs i a) (W i a))
  exact h1.trans h2.symm

/-- **The finite g-formula for one unit.** Under [(A1)](hyp:h) and [positivity in its
support-inclusion form, `h*ᵢ(v, w) ≠ 0 → hᵢ(v, w) ≠ 0`](hyp:hpos), [the counterfactual mean
`E[Y*ᵢ]` equals `∑_{v,w} h*ᵢ(v, w) mᵢ(v, w)`, with `mᵢ` the observed regression of `Yᵢ` on
`(Vᵢ, Wᵢ)`](goal). -/
theorem gFormula_unit (h : BlockIndep P PA PY) (F : ι → 𝒱 → 𝒲 → ΩY → ℝ)
    (V Vs : ι → ΩA → 𝒱) (W : ι → ΩA → 𝒲) (i : ι)
    (hpos : ∀ v w, hJoint P (liftA Vs) (liftA W) i v w ≠ 0 →
      hJoint P (liftA V) (liftA W) i v w ≠ 0) :
    P.E (Ycf F Vs W i)
      = ∑ v, ∑ w, hJoint P (liftA Vs) (liftA W) i v w
          * mReg P (Yobs F V W) (liftA V) (liftA W) i v w := by
  rw [E_Ycf P PA PY h]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
  by_cases hs : hJoint P (liftA Vs) (liftA W) i v w = 0
  · rw [hs, zero_mul, zero_mul]
  · have h0 := hpos v w hs
    unfold mReg
    rw [qJoint_Yobs P PA PY h, mul_div_cancel_left₀ _ h0]

/-- **The finite g-formula for the network average.** Under [(A1)](hyp:h) and
[positivity for every unit](hyp:hpos), [`E[Ȳ*] = (1/n) ∑ᵢ ∑_{v,w} h*ᵢ(v, w) mᵢ(v, w)`](goal). -/
theorem gFormula (h : BlockIndep P PA PY) (F : ι → 𝒱 → 𝒲 → ΩY → ℝ)
    (V Vs : ι → ΩA → 𝒱) (W : ι → ΩA → 𝒲)
    (hpos : ∀ i v w, hJoint P (liftA Vs) (liftA W) i v w ≠ 0 →
      hJoint P (liftA V) (liftA W) i v w ≠ 0) :
    P.E (fun ω => (1 / (Fintype.card ι : ℝ)) * ∑ i, Ycf F Vs W i ω)
      = (1 / (Fintype.card ι : ℝ)) * ∑ i, ∑ v, ∑ w, hJoint P (liftA Vs) (liftA W) i v w
          * mReg P (Yobs F V W) (liftA V) (liftA W) i v w := by
  rw [P.E_const_mul, P.E_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => gFormula_unit P PA PY h F V Vs W i (hpos i)

end GFormula

/-! ### The pooled regression and homogeneity -/

section Pooled

variable {Ω : Type*} [Fintype Ω] (P : FiniteDesign Ω)
variable {ι 𝒱 𝒲 : Type*} [Fintype ι] [Fintype 𝒱] [Fintype 𝒲] [DecidableEq 𝒱] [DecidableEq 𝒲]

/-- The [unit-averaged joint probability](goal) `h̄(v, w) = (1/n) ∑ᵢ hᵢ(v, w)` (the paper's
`h̄`, a mixture over units). -/
noncomputable def hBar (V : ι → Ω → 𝒱) (W : ι → Ω → 𝒲) (v : 𝒱) (w : 𝒲) : ℝ :=
  (1 / (Fintype.card ι : ℝ)) * ∑ i, hJoint P V W i v w

/-- The [unit-averaged joint moment](goal) `q̄(v, w) = (1/n) ∑ᵢ qᵢ(v, w)`. -/
noncomputable def qBar (Y : ι → Ω → ℝ) (V : ι → Ω → 𝒱) (W : ι → Ω → 𝒲) (v : 𝒱) (w : 𝒲) : ℝ :=
  (1 / (Fintype.card ι : ℝ)) * ∑ i, qJoint P Y V W i v w

/-- The [pooled regression](goal) `m(v, w) = q̄(v, w)/h̄(v, w)`: the regression of `Y` on
`(V, W)` fitted on the pooled sample `(Vᵢ, Wᵢ, Yᵢ)`, which is what a single `m` estimates. -/
noncomputable def mPool (Y : ι → Ω → ℝ) (V : ι → Ω → 𝒱) (W : ι → Ω → 𝒲) (v : 𝒱) (w : 𝒲) : ℝ :=
  qBar P Y V W v w / hBar P V W v w

/-- The [pooled identifying functional](goal) `ψ_pool = ∑_{v,w} h̄*(v, w) m(v, w)
= (1/n) ∑ᵢ ∑_{v,w} h*ᵢ(v, w) m(v, w)` (eq. 3 with a common `m`). -/
noncomputable def psiPool (Y : ι → Ω → ℝ) (V Vs : ι → Ω → 𝒱) (W : ι → Ω → 𝒲) : ℝ :=
  ∑ v, ∑ w, hBar P Vs W v w * mPool P Y V W v w

omit [Fintype 𝒱] [Fintype 𝒲] in
lemma hBar_nonneg (V : ι → Ω → 𝒱) (W : ι → Ω → 𝒲) (v : 𝒱) (w : 𝒲) : 0 ≤ hBar P V W v w :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hJoint_nonneg P V W i v w)

omit [Fintype 𝒱] [Fintype 𝒲] in
/-- [`q̄(v, w) = h̄(v, w) m(v, w)` on every cell](goal). -/
lemma qBar_eq_mul (Y : ι → Ω → ℝ) (V : ι → Ω → 𝒱) (W : ι → Ω → 𝒲) (v : 𝒱) (w : 𝒲) :
    qBar P Y V W v w = hBar P V W v w * mPool P Y V W v w := by
  by_cases h : hBar P V W v w = 0
  · rw [h, zero_mul]
    unfold hBar at h
    rcases mul_eq_zero.mp h with h1 | h1
    · unfold qBar; rw [h1, zero_mul]
    · have hz := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
        hJoint_nonneg P V W i v w).mp h1
      unfold qBar
      rw [Finset.sum_eq_zero fun i hi => qJoint_eq_zero P Y V W i v w (hz i hi), mul_zero]
  · unfold mPool; field_simp

omit [Fintype 𝒱] [Fintype 𝒲] in
/-- A unit with [a non-null cell](hyp:hi) makes [the pooled cell non-null](goal). -/
lemma hBar_ne_zero (V : ι → Ω → 𝒱) (W : ι → Ω → 𝒲) (i : ι) (v : 𝒱) (w : 𝒲)
    (hi : hJoint P V W i v w ≠ 0) : hBar P V W v w ≠ 0 := by
  have hpos : 0 < hJoint P V W i v w := lt_of_le_of_ne (hJoint_nonneg P V W i v w) (Ne.symm hi)
  have hn : (0 : ℝ) < Fintype.card ι := by
    have : Nonempty ι := ⟨i⟩
    exact_mod_cast Fintype.card_pos
  have hs : 0 < ∑ j, hJoint P V W j v w :=
    lt_of_lt_of_le hpos (Finset.single_le_sum (fun j _ => hJoint_nonneg P V W j v w)
      (Finset.mem_univ i))
  unfold hBar
  positivity

/-- **The pooled average of h\*.** [`(1/n) ∑ᵢ ∑_{v,w} h*ᵢ(v, w) g(v, w) = ∑_{v,w} h̄*(v, w)
g(v, w)`](goal). -/
lemma avg_sum_hJoint (Vs : ι → Ω → 𝒱) (W : ι → Ω → 𝒲) (g : 𝒱 → 𝒲 → ℝ) :
    (1 / (Fintype.card ι : ℝ)) * ∑ i, ∑ v, ∑ w, hJoint P Vs W i v w * g v w
      = ∑ v, ∑ w, hBar P Vs W v w * g v w := by
  unfold hBar
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  exact Finset.sum_congr rfl fun i _ => by ring

end Pooled

section PooledSEM

variable {ΩA ΩY : Type*} [Fintype ΩA] [Fintype ΩY]
variable (P : FiniteDesign (ΩA × ΩY)) (PA : FiniteDesign ΩA) (PY : FiniteDesign ΩY)
variable {ι 𝒱 𝒲 : Type*} [Fintype ι] [Fintype 𝒱] [Fintype 𝒲] [DecidableEq 𝒱] [DecidableEq 𝒲]

omit [Fintype 𝒱] [Fintype 𝒲] in
/-- Under [(A1)](hyp:h) and [homogeneity, `μᵢ = μⱼ` for all units](hyp:hhom), [each unit's
regression equals the pooled one on its support](goal): `mᵢ(v, w) = m(v, w)` whenever
`hᵢ(v, w) ≠ 0`. -/
theorem mReg_eq_mPool (h : BlockIndep P PA PY) (F : ι → 𝒱 → 𝒲 → ΩY → ℝ)
    (V : ι → ΩA → 𝒱) (W : ι → ΩA → 𝒲)
    (hhom : ∀ i j v w, muY PY F i v w = muY PY F j v w) (i : ι) (v : 𝒱) (w : 𝒲)
    (hi : hJoint P (liftA V) (liftA W) i v w ≠ 0) :
    mReg P (Yobs F V W) (liftA V) (liftA W) i v w
      = mPool P (Yobs F V W) (liftA V) (liftA W) v w := by
  have hb := hBar_ne_zero P (liftA V) (liftA W) i v w hi
  unfold mReg mPool qBar
  rw [qJoint_Yobs P PA PY h, mul_div_cancel_left₀ _ hi]
  simp_rw [qJoint_Yobs P PA PY h, hhom _ i v w]
  rw [← Finset.sum_mul, ← mul_assoc]
  change _ = hBar P (liftA V) (liftA W) v w * muY PY F i v w / hBar P (liftA V) (liftA W) v w
  field_simp

/-- **The g-formula with a common regression.** Under [(A1)](hyp:h), [homogeneity](hyp:hhom)
and [pooled positivity, `h*ᵢ(v, w) ≠ 0 → h̄(v, w) ≠ 0`](hyp:hpos),
[`E[Ȳ*] = (1/n) ∑ᵢ ∑_{v,w} h*ᵢ(v, w) m(v, w) = ψ_pool`](goal) with `m` the pooled regression.
Per-unit positivity is not needed. -/
theorem gFormula_pooled (h : BlockIndep P PA PY) (F : ι → 𝒱 → 𝒲 → ΩY → ℝ)
    (V Vs : ι → ΩA → 𝒱) (W : ι → ΩA → 𝒲)
    (hhom : ∀ i j v w, muY PY F i v w = muY PY F j v w)
    (hpos : ∀ i v w, hJoint P (liftA Vs) (liftA W) i v w ≠ 0 →
      hBar P (liftA V) (liftA W) v w ≠ 0) :
    P.E (fun ω => (1 / (Fintype.card ι : ℝ)) * ∑ i, Ycf F Vs W i ω)
      = psiPool P (Yobs F V W) (liftA V) (liftA Vs) (liftA W) := by
  rw [P.E_const_mul, P.E_sum]
  unfold psiPool
  rw [← avg_sum_hJoint]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [E_Ycf P PA PY h]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
  by_cases hs : hJoint P (liftA Vs) (liftA W) i v w = 0
  · rw [hs, zero_mul, zero_mul]
  · congr 1
    have hb := hpos i v w hs
    unfold mPool qBar
    simp_rw [qJoint_Yobs P PA PY h, hhom _ i v w]
    rw [← Finset.sum_mul, ← mul_assoc]
    change _ = hBar P (liftA V) (liftA W) v w * muY PY F i v w / hBar P (liftA V) (liftA W) v w
    field_simp

end PooledSEM

end Ogburn
end ExperimentLib
