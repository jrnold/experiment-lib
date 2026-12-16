module

public import ExperimentLib.Papers.Kurennoy.Unbiased
public import Causalean.Stat.FiniteDesign.ProductMeasure
public import Causalean.Stat.FiniteDesign.MeasureBridge

/-!
# A canonical model satisfying Assumption A1

The sample space is `R ⊕ R → Bool`: the left copy of `R` carries the allocation indicators and
the right copy the assignment indicators, all independent, `Bernoulli(q)` on the left and
`Bernoulli(p)` on the right. This model witnesses that A1 is satisfiable for every
`q, p ∈ (0, 1)`, and carries the outcome models used as witnesses elsewhere (outcomes that are
functions of the configuration).

## Main definitions

* `bernD`, `witnessDesign`, `Ω₀`, `P₀`, `S₀`, `Z₀`: the model.

## Main results

* `assumption1_witness`: the model satisfies Assumption A1.
* `condMean_comp_cfg`: for an outcome `Y = g(S, Z)`, `E[Y | S, Z] = g`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib.Kurennoy

open Bipartite (ind)

variable {R A : Type*} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A]

/-- The `Bernoulli(x)` design on `Bool`. -/
def bernD (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : FiniteDesign Bool where
  p := bw x
  p_nonneg := bw_nonneg hx0 hx1
  p_sum := by simp [bw]

/-- The sample space of the canonical model. -/
abbrev Ω₀ (R : Type*) := R ⊕ R → Bool

/-- The canonical design: independent `Bernoulli(q)` allocations (left) and `Bernoulli(p)`
assignments (right). -/
def witnessDesign (q p : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    FiniteDesign (Ω₀ R) :=
  prodDesign fun i => match i with
    | Sum.inl _ => bernD q hq0 hq1
    | Sum.inr _ => bernD p hp0 hp1

/-- The canonical probability measure. -/
noncomputable def P₀ (q p : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Measure (Ω₀ R) :=
  (witnessDesign q p hq0 hq1 hp0 hp1).toMeasure

instance (q p : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (P₀ (R := R) q p hq0 hq1 hp0 hp1) := by
  unfold P₀; infer_instance

/-- The allocation indicators of the canonical model. -/
def S₀ (w : Ω₀ R) (r : R) : Bool := w (Sum.inl r)

/-- The assignment indicators of the canonical model. -/
def Z₀ (w : Ω₀ R) (r : R) : Bool := w (Sum.inr r)

lemma witness_prob (q p : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (i : R ⊕ R) :
    (P₀ q p hq0 hq1 hp0 hp1).real {w : Ω₀ R | w i = true} =
      match i with | Sum.inl _ => q | Sum.inr _ => p := by
  rw [P₀, ← FiniteDesign.Pr_eq_measureReal, FiniteDesign.Pr, witnessDesign]
  rw [show (FiniteDesign.ind fun w : Ω₀ R => w i = true) = fun w => (fun b : Bool =>
    if b = true then (1 : ℝ) else 0) (w i) from rfl]
  erw [FiniteDesign.E_prod_apply (α := fun _ : R ⊕ R => Bool) (fun i : R ⊕ R => match i with
    | Sum.inl _ => bernD q hq0 hq1 | Sum.inr _ => bernD p hp0 hp1) i
    (fun b : Bool => if b = true then (1 : ℝ) else 0)]
  cases i <;> simp [FiniteDesign.E, bernD, bw]

/-- **The canonical model satisfies Assumption A1** for every `q, p ∈ (0, 1)`. -/
theorem assumption1_witness {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 < p) (hp1 : p < 1) :
    Assumption1 q p (P₀ (R := R) q p hq0.le hq1.le hp0.le hp1.le) S₀ Z₀ where
  q_pos := hq0
  q_lt_one := hq1
  p_pos := hp0
  p_lt_one := hp1
  measS r := measurable_pi_apply _
  measZ r := measurable_pi_apply _
  iIndepS := (iIndepFun_prodDesign_eval _).precomp Sum.inl_injective
  iIndepZ := (iIndepFun_prodDesign_eval _).precomp Sum.inr_injective
  probS r := witness_prob q p hq0.le hq1.le hp0.le hp1.le (Sum.inl r)
  probZ r := witness_prob q p hq0.le hq1.le hp0.le hp1.le (Sum.inr r)
  indepSZ := by
    refine indepFun_prodDesign_of_depends_on_disjoint_blocks _
      (S := univ.map ⟨Sum.inl, Sum.inl_injective⟩) (T := univ.map ⟨Sum.inr, Sum.inr_injective⟩)
      ?_ _ _ ?_ ?_
    · rw [Finset.disjoint_left]; simp
    · intro w w' h; funext r; exact h _ (by simp)
    · intro w w' h; funext r; exact h _ (by simp)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {q p : ℝ} {S Z : Ω → R → Bool}

/-- Under A1, the conditional mean of `g(S, Z)` given `(S, Z) = c` is `g(c)`. -/
lemma condMean_comp_cfg (h : Assumption1 q p P S Z) (g : Cfg R → ℝ) (c : Cfg R) :
    condMean P S Z (fun ω => g (cfg S Z ω)) c = g c := by
  have hpos : P (cfg S Z ⁻¹' {c}) ≠ 0 := by
    intro h0
    have := h.measureReal_cfg_preimage c
    rw [Measure.real, h0] at this
    exact (wt_pos h.q_pos h.q_lt_one h.p_pos h.p_lt_one c).ne' (by simpa using this.symm)
  have := setAverage_comp_mul_fiber (μ := P) h.measurable_cfg g (fun _ => 1) c
  simp only [mul_one] at this
  rw [condMean, this, setAverage_const hpos (measure_ne_top _ _), mul_one]

end ExperimentLib.Kurennoy
