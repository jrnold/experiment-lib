/-
Deng, Lu & Chen (arXiv:1602.05549v1), Theorem 1: the Bayes factor and the posterior odds stay
calibrated under optional stopping.

The setting is a finite sample space `Ω` of whole data paths, with the laws `μ₀` (under `H₀`) and
`μ₁` (under `H₁`) given as nonnegative weights. What has been observed by time `t` is
`obs t ω : β t`; nothing is assumed about how the `obs t` relate across `t` (no i.i.d. data, no
nesting), matching the paper's "Important Remark". On a path space `Fin N → α` the natural choice is
`prefixObs`, the first `t` coordinates.

* `cyl obs μ t ω`: the mass `μ{ω' : obs t ω' = obs t ω}` of the data seen at `t`.
* `bf`: the Bayes factor at `t`, `BF_t = P(𝐗_t | H₁)/P(𝐗_t | H₀)`, and `bfStop` the Bayes factor at
  the random time `τ`.
* `IsStoppingTime obs τ`: `{τ = t}` is decided by `obs t` (a "proper stopping rule");
  `ObsAt obs τ f`: `f` is a function of what has been seen at `τ` (`f` is `ℱ_τ`-measurable).
* `calib` (**Theorem 1, general form**): if `μ₁ ≪ μ₀` and `τ` is a stopping time, then for every
  `ℱ_τ`-measurable `f`, `E₁[f] = E₀[f · BF_τ]`. No bound on `τ` is used beyond finiteness of `Ω`.
* `calib_atom` (**Eq. (bfeq)**): `P(BF_τ = K | H₁) = K P(BF_τ = K | H₀)`.
* `post_calib`, `post_atom`, `post_cond` (**Eq. (main)**): with prior `ρ`, the posterior odds at `τ`
  satisfy `P(H₁, PostOdds_τ = K) = K P(H₀, PostOdds_τ = K)`, so `P(H₁ | PostOdds_τ = K) = K/(1+K)`.
* `fdr_bound`: rejecting `H₀` when `PostOdds_τ ≥ K` has false discovery rate at most `1/(1+K)`.
* `hitTime_isStoppingTime`: the first time an adapted event happens (capped at `N`) is a stopping
  time when observation sets grow (Example 1, optional stopping).
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section

open scoped BigOperators
open Finset

set_option linter.unusedSectionVars false

namespace ExperimentLib
namespace DengLuChen

variable {Ω : Type*} [Fintype Ω] {β : ℕ → Type*} [∀ t, DecidableEq (β t)]

/-- The [mass of the data seen at time `t`](goal): `μ{ω' : obs t ω' = obs t ω}`. -/
noncomputable def cyl (obs : ∀ t, Ω → β t) (μ : Ω → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  ∑ ω' ∈ univ.filter (fun ω' => obs t ω' = obs t ω), μ ω'

/-- The [Bayes factor at time `t`](goal), `BF_t = P(𝐗_t | H₁)/P(𝐗_t | H₀)`. -/
noncomputable def bf (obs : ∀ t, Ω → β t) (μ₀ μ₁ : Ω → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  cyl obs μ₁ t ω / cyl obs μ₀ t ω

/-- The [Bayes factor at the stopping time](goal) `τ`, `BF_τ`. -/
noncomputable def bfStop (obs : ∀ t, Ω → β t) (μ₀ μ₁ : Ω → ℝ) (τ : Ω → ℕ) (ω : Ω) : ℝ :=
  bf obs μ₀ μ₁ (τ ω) ω

/-- A [proper stopping rule](goal): whether to stop at `t` is decided by what was seen by `t`
(`{τ = t} ∈ ℱ_t`). -/
def IsStoppingTime (obs : ∀ t, Ω → β t) (τ : Ω → ℕ) : Prop :=
  ∀ ω ω', obs (τ ω) ω' = obs (τ ω) ω → τ ω' = τ ω

/-- `f` is [a function of the data seen at `τ`](goal) (`f` is `ℱ_τ`-measurable). -/
def ObsAt {γ : Type*} (obs : ∀ t, Ω → β t) (τ : Ω → ℕ) (f : Ω → γ) : Prop :=
  ∀ ω ω', obs (τ ω) ω' = obs (τ ω) ω → f ω' = f ω

section Basic

variable {obs : ∀ t, Ω → β t} {τ : Ω → ℕ}

lemma rel_symm (hτ : IsStoppingTime obs τ) {ω ω' : Ω} (h : obs (τ ω) ω' = obs (τ ω) ω) :
    obs (τ ω') ω = obs (τ ω') ω' := by
  have ht : τ ω' = τ ω := hτ ω ω' h
  rw [ht]; exact h.symm

lemma cyl_congr (μ : Ω → ℝ) (t : ℕ) {ω ω' : Ω} (h : obs t ω' = obs t ω) :
    cyl obs μ t ω' = cyl obs μ t ω := by
  unfold cyl; rw [h]

lemma cyl_stop_congr (hτ : IsStoppingTime obs τ) (μ : Ω → ℝ) {ω ω' : Ω}
    (h : obs (τ ω) ω' = obs (τ ω) ω) : cyl obs μ (τ ω') ω' = cyl obs μ (τ ω) ω := by
  rw [hτ ω ω' h]; exact cyl_congr μ _ h

/-- `BF_τ` is a function of the data seen at `τ`. -/
lemma obsAt_bfStop (hτ : IsStoppingTime obs τ) (μ₀ μ₁ : Ω → ℝ) :
    ObsAt obs τ (bfStop obs μ₀ μ₁ τ) := by
  intro ω ω' h
  unfold bfStop bf
  rw [cyl_stop_congr hτ μ₁ h, cyl_stop_congr hτ μ₀ h]

lemma obsAt_comp {γ δ : Type*} {f : Ω → γ} (hf : ObsAt obs τ f) (g : γ → δ) :
    ObsAt obs τ (fun ω => g (f ω)) := by
  intro ω ω' h; simp only [hf ω ω' h]

lemma obsAt_mul {f g : Ω → ℝ} (hf : ObsAt obs τ f) (hg : ObsAt obs τ g) :
    ObsAt obs τ (fun ω => f ω * g ω) := by
  intro ω ω' h; simp only [hf ω ω' h, hg ω ω' h]

/-- A constant time is a stopping time (the fixed-horizon test). -/
lemma isStoppingTime_const (t : ℕ) : IsStoppingTime obs (fun _ : Ω => t) := fun _ _ _ => rfl

end Basic

/-- **Theorem 1, general form.** If `μ₁ ≪ μ₀` and `τ` is a stopping time, then for every
`ℱ_τ`-measurable `f`, `E₁[f] = E₀[f · BF_τ]`: `BF_τ` is the likelihood ratio of `μ₁` to `μ₀` on
`ℱ_τ`. -/
theorem calib {obs : ∀ t, Ω → β t} {τ : Ω → ℕ} {μ₀ μ₁ : Ω → ℝ} (hμ₀ : ∀ ω, 0 ≤ μ₀ ω)
    (hac : ∀ ω, μ₀ ω = 0 → μ₁ ω = 0) (hτ : IsStoppingTime obs τ) (f : Ω → ℝ)
    (hf : ObsAt obs τ f) :
    ∑ ω, f ω * μ₁ ω = ∑ ω, f ω * bfStop obs μ₀ μ₁ τ ω * μ₀ ω := by
  classical
  set R : Ω → Ω → Prop := fun ω ω' => obs (τ ω) ω' = obs (τ ω) ω with hR
  set c : Ω → ℝ := fun ω => cyl obs μ₀ (τ ω) ω with hc
  -- Step 1: `μ₁ ω = ∑_{ω' ~ ω} μ₁ ω μ₀ ω' / c ω`.
  have step1 : ∀ ω, μ₁ ω = ∑ ω', if R ω ω' then μ₁ ω * μ₀ ω' / c ω else 0 := by
    intro ω
    rw [← Finset.sum_filter]
    have hsum : ∑ ω' ∈ univ.filter (R ω), μ₁ ω * μ₀ ω' / c ω
        = μ₁ ω * c ω / c ω := by
      rw [← Finset.sum_div, ← Finset.mul_sum]; rfl
    rw [hsum]
    by_cases h0 : c ω = 0
    · have hall : ∀ ω' ∈ univ.filter (R ω), μ₀ ω' = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun ω' _ => hμ₀ ω')).1 h0
      have : μ₀ ω = 0 := hall ω (by simp [hR])
      rw [hac ω this]; simp
    · field_simp
  -- Step 2: swap the double sum.
  have key : ∀ ω ω', (if R ω ω' then f ω * (μ₁ ω * μ₀ ω' / c ω) else 0)
      = (if R ω' ω then f ω' * μ₀ ω' / c ω' * μ₁ ω else 0) := by
    intro ω ω'
    by_cases h : R ω ω'
    · have h' : R ω' ω := rel_symm hτ h
      simp only [h, h', ↓reduceIte]
      have hfe : f ω' = f ω := hf ω ω' h
      have hce : c ω' = c ω := cyl_stop_congr hτ μ₀ h
      rw [hfe, hce]; ring
    · have h' : ¬ R ω' ω := fun h' => h (rel_symm hτ h')
      simp only [h, h', ↓reduceIte]
  calc ∑ ω, f ω * μ₁ ω
      = ∑ ω, ∑ ω', (if R ω ω' then f ω * (μ₁ ω * μ₀ ω' / c ω) else 0) := by
        refine Finset.sum_congr rfl fun ω _ => ?_
        conv_lhs => rw [step1 ω]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω' _ => ?_
        split_ifs <;> simp
    _ = ∑ ω, ∑ ω', (if R ω' ω then f ω' * μ₀ ω' / c ω' * μ₁ ω else 0) := by
        refine Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun ω' _ => key ω ω'
    _ = ∑ ω', ∑ ω, (if R ω' ω then f ω' * μ₀ ω' / c ω' * μ₁ ω else 0) := Finset.sum_comm
    _ = ∑ ω', f ω' * μ₀ ω' / c ω' * cyl obs μ₁ (τ ω') ω' := by
        refine Finset.sum_congr rfl fun ω' _ => ?_
        rw [← Finset.sum_filter, ← Finset.mul_sum]
        rfl
    _ = ∑ ω, f ω * bfStop obs μ₀ μ₁ τ ω * μ₀ ω := by
        refine Finset.sum_congr rfl fun ω _ => ?_
        simp only [bfStop, bf, hc]
        ring

/-- **Eq. (bfeq).** `P(BF_τ = K | H₁) = K P(BF_τ = K | H₀)` for every `K`. -/
theorem calib_atom {obs : ∀ t, Ω → β t} {τ : Ω → ℕ} {μ₀ μ₁ : Ω → ℝ} (hμ₀ : ∀ ω, 0 ≤ μ₀ ω)
    (hac : ∀ ω, μ₀ ω = 0 → μ₁ ω = 0) (hτ : IsStoppingTime obs τ) (K : ℝ) :
    ∑ ω ∈ univ.filter (fun ω => bfStop obs μ₀ μ₁ τ ω = K), μ₁ ω
      = K * ∑ ω ∈ univ.filter (fun ω => bfStop obs μ₀ μ₁ τ ω = K), μ₀ ω := by
  classical
  have h := calib hμ₀ hac hτ (fun ω => if bfStop obs μ₀ μ₁ τ ω = K then 1 else 0)
    (obsAt_comp (obsAt_bfStop hτ μ₀ μ₁) (fun b => if b = K then (1 : ℝ) else 0))
  simp only [ite_mul, one_mul, zero_mul] at h
  rw [Finset.sum_filter, h, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  split_ifs with hK
  · rw [hK]
  · simp

/-- `τ` itself is a function of the data seen at `τ`. -/
lemma obsAt_tau {obs : ∀ t, Ω → β t} {τ : Ω → ℕ} (hτ : IsStoppingTime obs τ) : ObsAt obs τ τ :=
  fun ω ω' h => hτ ω ω' h

/-- **Eq. (7)–(8).** For each `t`, `P(BF_τ = K, τ = t | H₁) = K P(BF_τ = K, τ = t | H₀)`. -/
theorem calib_time {obs : ∀ t, Ω → β t} {τ : Ω → ℕ} {μ₀ μ₁ : Ω → ℝ} (hμ₀ : ∀ ω, 0 ≤ μ₀ ω)
    (hac : ∀ ω, μ₀ ω = 0 → μ₁ ω = 0) (hτ : IsStoppingTime obs τ) (t : ℕ) (K : ℝ) :
    ∑ ω ∈ univ.filter (fun ω => τ ω = t ∧ bfStop obs μ₀ μ₁ τ ω = K), μ₁ ω
      = K * ∑ ω ∈ univ.filter (fun ω => τ ω = t ∧ bfStop obs μ₀ μ₁ τ ω = K), μ₀ ω := by
  classical
  have hf : ObsAt obs τ (fun ω => if τ ω = t ∧ bfStop obs μ₀ μ₁ τ ω = K then (1 : ℝ) else 0) := by
    intro ω ω' h
    simp only [obsAt_tau hτ ω ω' h, obsAt_bfStop hτ μ₀ μ₁ ω ω' h]
  have h := calib hμ₀ hac hτ _ hf
  simp only [ite_mul, one_mul, zero_mul] at h
  rw [Finset.sum_filter, h, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  split_ifs with hK
  · rw [hK.2]
  · simp

/-- **Eq. (6), fixed horizon.** `P(BF_t = K | H₁) = K P(BF_t = K | H₀)` for a fixed `t`. -/
theorem calib_fixed {obs : ∀ t, Ω → β t} {μ₀ μ₁ : Ω → ℝ} (hμ₀ : ∀ ω, 0 ≤ μ₀ ω)
    (hac : ∀ ω, μ₀ ω = 0 → μ₁ ω = 0) (t : ℕ) (K : ℝ) :
    ∑ ω ∈ univ.filter (fun ω => bf obs μ₀ μ₁ t ω = K), μ₁ ω
      = K * ∑ ω ∈ univ.filter (fun ω => bf obs μ₀ μ₁ t ω = K), μ₀ ω :=
  calib_atom (τ := fun _ => t) hμ₀ hac (isStoppingTime_const t) K

/-! ### Posterior odds -/

/-- The [posterior odds at `τ`](goal) with prior `P(H₁) = ρ`:
`PostOdds_τ = ρ/(1 − ρ) · BF_τ`. -/
noncomputable def postOdds (obs : ∀ t, Ω → β t) (μ₀ μ₁ : Ω → ℝ) (τ : Ω → ℕ) (ρ : ℝ) (ω : Ω) : ℝ :=
  ρ / (1 - ρ) * bfStop obs μ₀ μ₁ τ ω

/-- The posterior odds are a function of the data seen at `τ`. -/
lemma obsAt_postOdds {obs : ∀ t, Ω → β t} {τ : Ω → ℕ} (hτ : IsStoppingTime obs τ)
    (μ₀ μ₁ : Ω → ℝ) (ρ : ℝ) : ObsAt obs τ (postOdds obs μ₀ μ₁ τ ρ) :=
  obsAt_comp (obsAt_bfStop hτ μ₀ μ₁) (fun b => ρ / (1 - ρ) * b)

/-- **Eq. (main), general form.** With joint law `P(H₁, ω) = ρ μ₁ ω` and `P(H₀, ω) = (1 − ρ) μ₀ ω`,
for every `ℱ_τ`-measurable `f`, `E[f; H₁] = E[f · PostOdds_τ; H₀]`. -/
theorem post_calib {obs : ∀ t, Ω → β t} {τ : Ω → ℕ} {μ₀ μ₁ : Ω → ℝ} {ρ : ℝ} (hρ : ρ < 1)
    (hμ₀ : ∀ ω, 0 ≤ μ₀ ω) (hac : ∀ ω, μ₀ ω = 0 → μ₁ ω = 0) (hτ : IsStoppingTime obs τ)
    (f : Ω → ℝ) (hf : ObsAt obs τ f) :
    ∑ ω, f ω * (ρ * μ₁ ω) = ∑ ω, f ω * postOdds obs μ₀ μ₁ τ ρ ω * ((1 - ρ) * μ₀ ω) := by
  have h1 : (1 - ρ) ≠ 0 := by linarith
  have h := calib hμ₀ hac hτ f hf
  calc ∑ ω, f ω * (ρ * μ₁ ω) = ρ * ∑ ω, f ω * μ₁ ω := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ρ * ∑ ω, f ω * bfStop obs μ₀ μ₁ τ ω * μ₀ ω := by rw [h]
    _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω _ => ?_
        unfold postOdds; field_simp

/-- **Eq. (main).** `P(H₁, PostOdds_τ = K) = K · P(H₀, PostOdds_τ = K)`. -/
theorem post_atom {obs : ∀ t, Ω → β t} {τ : Ω → ℕ} {μ₀ μ₁ : Ω → ℝ} {ρ : ℝ} (hρ : ρ < 1)
    (hμ₀ : ∀ ω, 0 ≤ μ₀ ω) (hac : ∀ ω, μ₀ ω = 0 → μ₁ ω = 0) (hτ : IsStoppingTime obs τ)
    (K : ℝ) :
    ∑ ω ∈ univ.filter (fun ω => postOdds obs μ₀ μ₁ τ ρ ω = K), ρ * μ₁ ω
      = K * ∑ ω ∈ univ.filter (fun ω => postOdds obs μ₀ μ₁ τ ρ ω = K), (1 - ρ) * μ₀ ω := by
  classical
  have h := post_calib hρ hμ₀ hac hτ (fun ω => if postOdds obs μ₀ μ₁ τ ρ ω = K then 1 else 0)
    (obsAt_comp (obsAt_postOdds hτ μ₀ μ₁ ρ) (fun b => if b = K then (1 : ℝ) else 0))
  simp only [ite_mul, one_mul, zero_mul] at h
  rw [Finset.sum_filter, h, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  split_ifs with hK
  · rw [hK]
  · simp

/-- **Eq. (main), conditional form.** If `P(PostOdds_τ = K) > 0` then
`P(H₁ | PostOdds_τ = K) = K/(1 + K)`, i.e. the conditional odds equal `K`. -/
theorem post_cond {obs : ∀ t, Ω → β t} {τ : Ω → ℕ} {μ₀ μ₁ : Ω → ℝ} {ρ : ℝ} (hρ : ρ < 1)
    (hμ₀ : ∀ ω, 0 ≤ μ₀ ω) (hac : ∀ ω, μ₀ ω = 0 → μ₁ ω = 0) (hτ : IsStoppingTime obs τ)
    (K : ℝ)
    (hpos : 0 < ∑ ω ∈ univ.filter (fun ω => postOdds obs μ₀ μ₁ τ ρ ω = K),
      (ρ * μ₁ ω + (1 - ρ) * μ₀ ω)) :
    (∑ ω ∈ univ.filter (fun ω => postOdds obs μ₀ μ₁ τ ρ ω = K), ρ * μ₁ ω)
      / (∑ ω ∈ univ.filter (fun ω => postOdds obs μ₀ μ₁ τ ρ ω = K),
          (ρ * μ₁ ω + (1 - ρ) * μ₀ ω)) = K / (1 + K) := by
  have h := post_atom hρ hμ₀ hac hτ K
  rw [Finset.sum_add_distrib, h] at hpos ⊢
  set S := ∑ ω ∈ univ.filter (fun ω => postOdds obs μ₀ μ₁ τ ρ ω = K), (1 - ρ) * μ₀ ω
  have hS : (1 + K) * S ≠ 0 := by
    have : K * S + S = (1 + K) * S := by ring
    rw [← this]; exact hpos.ne'
  have hK1 : 1 + K ≠ 0 := left_ne_zero_of_mul hS
  have hden : K * S + S ≠ 0 := hpos.ne'
  rw [div_eq_div_iff hden hK1]; ring

/-- **False discovery rate.** Rejecting `H₀` when `PostOdds_τ ≥ K` (with `K ≥ 0`):
`(1 + K) P(H₀, PostOdds_τ ≥ K) ≤ P(PostOdds_τ ≥ K)`, so `P(H₀ | reject) ≤ 1/(1 + K)`. -/
theorem fdr_bound {obs : ∀ t, Ω → β t} {τ : Ω → ℕ} {μ₀ μ₁ : Ω → ℝ} {ρ : ℝ}
    (hρ : ρ < 1) (hμ₀ : ∀ ω, 0 ≤ μ₀ ω) (hac : ∀ ω, μ₀ ω = 0 → μ₁ ω = 0)
    (hτ : IsStoppingTime obs τ) (K : ℝ) :
    (1 + K) * ∑ ω ∈ univ.filter (fun ω => K ≤ postOdds obs μ₀ μ₁ τ ρ ω), (1 - ρ) * μ₀ ω
      ≤ ∑ ω ∈ univ.filter (fun ω => K ≤ postOdds obs μ₀ μ₁ τ ρ ω),
          (ρ * μ₁ ω + (1 - ρ) * μ₀ ω) := by
  classical
  have h := post_calib hρ hμ₀ hac hτ (fun ω => if K ≤ postOdds obs μ₀ μ₁ τ ρ ω then 1 else 0)
    (obsAt_comp (obsAt_postOdds hτ μ₀ μ₁ ρ) (fun b => if K ≤ b then (1 : ℝ) else 0))
  simp only [ite_mul, one_mul, zero_mul] at h
  set A := univ.filter (fun ω => K ≤ postOdds obs μ₀ μ₁ τ ρ ω) with hA
  have h1 : ∑ ω ∈ A, ρ * μ₁ ω = ∑ ω ∈ A, postOdds obs μ₀ μ₁ τ ρ ω * ((1 - ρ) * μ₀ ω) := by
    rw [hA, Finset.sum_filter, Finset.sum_filter]; exact h
  have h2 : K * ∑ ω ∈ A, (1 - ρ) * μ₀ ω ≤ ∑ ω ∈ A, ρ * μ₁ ω := by
    rw [h1, Finset.mul_sum]
    refine Finset.sum_le_sum fun ω hω => ?_
    have hK : K ≤ postOdds obs μ₀ μ₁ τ ρ ω := (Finset.mem_filter.1 hω).2
    exact mul_le_mul_of_nonneg_right hK (mul_nonneg (by linarith) (hμ₀ ω))
  rw [Finset.sum_add_distrib]
  linarith

/-! ### Path spaces and hitting times -/

/-- The [prefix observation](goal) on the path space `Fin N → α`: the first `t` coordinates. -/
def prefixObs {α : Type*} {N : ℕ} (t : ℕ) (ω : Fin N → α) : Fin N → Option α :=
  fun i => if (i : ℕ) < t then some (ω i) else none

lemma prefixObs_mono {α : Type*} {N : ℕ} {s t : ℕ} (hst : s ≤ t) {ω ω' : Fin N → α}
    (h : prefixObs t ω = prefixObs t ω') : prefixObs s ω = prefixObs s ω' := by
  funext i
  have hi := congrFun h i
  unfold prefixObs at hi ⊢
  by_cases hs : (i : ℕ) < s
  · have ht : (i : ℕ) < t := lt_of_lt_of_le hs hst
    simp only [hs, ht, ite_true] at hi ⊢; exact hi
  · simp [hs]

/-- The [hitting time](goal) of an event `P t`, capped at `N`: the first `t` with `P t ω`, or `N`
(Example 1, optional stopping). -/
noncomputable def hitTime (P : ℕ → Ω → Prop) (N : ℕ) (ω : Ω) : ℕ := by
  classical
  exact Nat.find (⟨N, Or.inr le_rfl⟩ : ∃ t, P t ω ∨ N ≤ t)

/-- **Example 1.** If observation sets grow and each `P t` is decided by `obs t`, the capped
hitting time of `P` is a stopping time. -/
theorem hitTime_isStoppingTime {obs : ∀ t, Ω → β t}
    (hmono : ∀ s t ω ω', s ≤ t → obs t ω = obs t ω' → obs s ω = obs s ω')
    (P : ℕ → Ω → Prop) (hP : ∀ t ω ω', obs t ω = obs t ω' → (P t ω ↔ P t ω')) (N : ℕ) :
    IsStoppingTime obs (hitTime P N) := by
  classical
  intro ω ω' h
  set T := hitTime P N ω with hT
  have hagree : ∀ s ≤ T, (P s ω' ∨ N ≤ s ↔ P s ω ∨ N ≤ s) := by
    intro s hs
    rw [hP s ω' ω (hmono s T ω' ω hs h)]
  have hspec : P T ω ∨ N ≤ T := by
    have := Nat.find_spec (⟨N, Or.inr le_rfl⟩ : ∃ t, P t ω ∨ N ≤ t)
    simpa [hT, hitTime] using this
  have hmin : ∀ s < T, ¬ (P s ω ∨ N ≤ s) := by
    intro s hs
    have := Nat.find_min (⟨N, Or.inr le_rfl⟩ : ∃ t, P t ω ∨ N ≤ t) (m := s)
    exact this (by simpa [hT, hitTime] using hs)
  unfold hitTime
  rw [Nat.find_eq_iff]
  refine ⟨(hagree T le_rfl).2 hspec, fun s hs => ?_⟩
  rw [hagree s hs.le]; exact hmin s hs

end DengLuChen
end ExperimentLib
