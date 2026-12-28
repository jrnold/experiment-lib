/-
Faridani & Leung (arXiv 2609.08335 v1), §2.1 and §3: units, outcomes, and the assumptions on them.

Units sit at the points of a space `E` (the paper's `ℝᵈ`) and are distributed by a measure `η`. An
outcome model `Y x S` is a real number for every point `x` and every finite set `S` of treated
points, as in the paper.

* `PtSpillover`: Assumption 1, for given constants `c` and `γ`.
* `annulus`, `siteMean`, `siteEffect`: the annulus around a site `s`, the mean outcome `μ(s, S)`
  over
  it, and the site effect `τ(s) = μ(s, {s}) − μ(s, ∅)`.
* `BoundedResponse`: Assumption 2 as printed, for given constants `c₀` and `M`. The bound `M` is
  uniform over all bounded sets `B`, which the proofs do not need (the proof-check note, finding 9).
* `ScaledSiteMeans`: Assumption 5, that `μ(λₙx, {λₙx})` and `μ(λₙx, ∅)` do not depend on `n`.
* `abs_siteMean_sub_le`: outcomes that differ by at most `ε` on the annulus have means that differ
  by at most `ε`.

See `docs/notes/faridani-leung-proof-check.md`.
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

open MeasureTheory Set

namespace ExperimentLib.FaridaniLeung

variable {E : Type*} [PseudoMetricSpace E]

/-- **Assumption 1** (spillovers): for [outcomes](hyp:Y) and [constants](hyp:c,γ), [if two finite
treatment sets agree on `B(x, s)`, unit `x`'s outcomes differ by at most `c·s^{−γ}`](goal). -/
def PtSpillover (Y : E → Finset E → ℝ) (c γ : ℝ) : Prop :=
  ∀ x (s : ℝ), 0 < s → ∀ S S' : Finset E,
    (∀ y, dist x y ≤ s → (y ∈ S ↔ y ∈ S')) → |Y x S - Y x S'| ≤ c * s ^ (-γ)

/-- [The annulus `{x : ‖x − s‖ ∈ Δ}`](goal) of [distances](hyp:Δ) around [a site](hyp:s). -/
def annulus (Δ : Set ℝ) (s : E) : Set E := {x | dist x s ∈ Δ}

lemma isBounded_annulus {Δ : Set ℝ} {δ : ℝ} (hΔ : ∀ t ∈ Δ, t ≤ δ) (s : E) :
    Bornology.IsBounded (annulus Δ s) :=
  Metric.isBounded_closedBall.subset fun _ hx => Metric.mem_closedBall.mpr (hΔ _ hx)

variable [MeasurableSpace E]

/-- [`μ(s, S)`](goal): the `η`-mean of [the outcomes](hyp:Y) over the annulus around [the
site `s`](hyp:s) when [the points `S`](hyp:S) are treated, for [the unit measure](hyp:η) and [the
distances](hyp:Δ), with `0/0 = 0`. -/
noncomputable def siteMean (η : Measure E) (Δ : Set ℝ) (Y : E → Finset E → ℝ) (s : E)
    (S : Finset E) : ℝ :=
  (∫ x in annulus Δ s, Y x S ∂η) / η.real (annulus Δ s)

/-- [The site effect `τ(s) = μ(s, {s}) − μ(s, ∅)`](goal) for [the unit measure](hyp:η), [the
distances](hyp:Δ), [the outcomes](hyp:Y), and [a site](hyp:s). -/
noncomputable def siteEffect (η : Measure E) (Δ : Set ℝ) (Y : E → Finset E → ℝ) (s : E) : ℝ :=
  siteMean η Δ Y s {s} - siteMean η Δ Y s ∅

/-- **Assumption 2** (bounded response), as printed, for [the unit measure](hyp:η), [the
distances](hyp:Δ), [the region](hyp:R), [outcomes](hyp:Y), and [constants](hyp:c₀,M): [every annulus
has `η`-mass above `c₀ > 0`, and `∫_B |Yₓ(S)| dη < M` for every bounded `B` and every finite
`S ⊆ R`](goal). The outcomes are measurable, which the integral presupposes. -/
structure BoundedResponse (η : Measure E) (Δ : Set ℝ) (R : Set E) (Y : E → Finset E → ℝ)
    (c₀ M : ℝ) : Prop where
  pos : 0 < c₀
  mass : ∀ s, ENNReal.ofReal c₀ < η (annulus Δ s)
  meas : ∀ S : Finset E, (S : Set E) ⊆ R → AEStronglyMeasurable (fun x => Y x S) η
  bound : ∀ B : Set E, Bornology.IsBounded B → ∀ S : Finset E, (S : Set E) ⊆ R →
    ∫⁻ x in B, ‖Y x S‖ₑ ∂η < ENNReal.ofReal M

/-- **Assumption 5**, for [the unit measure](hyp:η), [the distances](hyp:Δ), [a sequence of outcome
models](hyp:Y), [the scales `λₙ`](hyp:lam), and [the law of a rescaled proto-site `X̃₁`](hyp:F₀):
[there are functions `μ¹`, `μ⁰`, continuous on the support and free of `n`, with
`μ(λₙX̃₁, {λₙX̃₁}) = μ¹(X̃₁)` and `μ(λₙX̃₁, ∅) = μ⁰(X̃₁)` almost surely for every `n`](goal). -/
def ScaledSiteMeans [SMul ℝ E] (η : Measure E) (Δ : Set ℝ) (Y : ℕ → E → Finset E → ℝ)
    (lam : ℕ → ℝ) (F₀ : Measure E) : Prop :=
  ∃ m₁ m₀ : E → ℝ, ContinuousOn m₁ F₀.support ∧ ContinuousOn m₀ F₀.support ∧
    ∀ n, ∀ᵐ x ∂F₀, siteMean η Δ (Y n) (lam n • x) {lam n • x} = m₁ x ∧
      siteMean η Δ (Y n) (lam n • x) ∅ = m₀ x

variable {η : Measure E} {Δ : Set ℝ} {Y : E → Finset E → ℝ}

lemma BoundedResponse.integrableOn {R : Set E} {c₀ M : ℝ} (h : BoundedResponse η Δ R Y c₀ M)
    {B : Set E} (hB : Bornology.IsBounded B) {S : Finset E} (hS : (S : Set E) ⊆ R) :
    IntegrableOn (fun x => Y x S) B η :=
  ⟨(h.meas S hS).restrict, (h.bound B hB S hS).trans ENNReal.ofReal_lt_top⟩

omit [PseudoMetricSpace E] in
/-- Two functions within `ε` of each other on `A` have `A`-averages within `ε`. -/
lemma abs_average_sub_le {A : Set E} {f g : E → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hf : IntegrableOn f A η) (hg : IntegrableOn g A η) (h : ∀ x ∈ A, |f x - g x| ≤ ε) :
    |(∫ x in A, f x ∂η) / η.real A - (∫ x in A, g x ∂η) / η.real A| ≤ ε := by
  rw [← sub_div, ← integral_sub hf hg]
  rcases (measureReal_nonneg (μ := η) (s := A)).eq_or_lt with hW | hW
  · rw [← hW, div_zero, abs_zero]; exact hε
  · have hfin : η A < ⊤ := by
      by_contra hc
      rw [not_lt, top_le_iff] at hc
      simp [Measure.real, hc] at hW
    rw [abs_div, abs_of_pos hW, div_le_iff₀ hW]
    have := norm_setIntegral_le_of_norm_le_const (μ := η) (f := fun x => f x - g x) (C := ε) hfin
      (fun x hx => by rw [Real.norm_eq_abs]; exact h x hx)
    rwa [Real.norm_eq_abs] at this

/-- If [the outcomes under `S` and `S'`](hyp:h) differ by at most `ε` on the annulus around `s`,
then [`μ(s, S)` and `μ(s, S')` differ by at most `ε`](goal). -/
lemma abs_siteMean_sub_le {ε : ℝ} (hε : 0 ≤ ε) {s : E} {S S' : Finset E}
    (hS : IntegrableOn (fun x => Y x S) (annulus Δ s) η)
    (hS' : IntegrableOn (fun x => Y x S') (annulus Δ s) η)
    (h : ∀ x ∈ annulus Δ s, |Y x S - Y x S'| ≤ ε) :
    |siteMean η Δ Y s S - siteMean η Δ Y s S'| ≤ ε :=
  abs_average_sub_le hε hS hS' h

end ExperimentLib.FaridaniLeung
