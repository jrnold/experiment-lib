/-
Vacuity sweep (M21). `no_consistent_gate_estimator` was vacuous as first stated, and has been
repaired (2026-10-04). See `docs/notes/vacuity-sweep.md`.

The original theorem indexed the units by `Fin (n + 1)` and assumed
`Pr(Z = A) + Pr(Z = B) ≤ 1/2` for **every** `n`. At `n = 0` there is one unit, so every
assignment is either all-`A` or all-`B`, the two probabilities sum to one, and `hq 0` fails
(`no_consistent_gate_estimator_hyp_false`). The docstring's examples (complete randomization, the
Bernoulli design) do not satisfy it on one unit either.

The `n = 0` conclusion is false as well, not just unproved: on one unit the estimator
`Y − M/2` (under `A`) or `M/2 − Y` (under `B`) has error `< M/2` at every assignment
(`one_unit_error_lt`), so for `δ ≤ M/2` the error event has probability `0 < 1/4`.

Repair (applied in `BasseAiroldi.lean`): index the units by `Fin (n + 2)`, at least two units. The
repaired hypothesis holds for the Bernoulli design (`hq_repaired_bd`, `2·2^{-(n+2)} ≤ 1/2`), and
`no_consistent_gate_estimator_witness` instantiates the repaired theorem. The two lemmas below are
kept as the evidence for the repair: they are stated for the old one-unit indexing directly.

The file also checks Theorems 1 and 2, whose hypotheses (a non-constant estimand; an estimand onto
`[0, M]` from outcomes in `(0, M)`) are satisfiable on two units: `not_unbiasedOn_crd_witness`,
`exists_mse_ge_bd_witness`.
-/
module

public import ExperimentLib.Papers.BasseAiroldi.BasseAiroldi
@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib.Witness.BasseAiroldi

/-- **The original hypotheses of `no_consistent_gate_estimator` were inconsistent.** For [any
designs on `n + 1` units](hyp:D,a), [`Pr(Z = A) + Pr(Z = B) ≤ 1/2` for every `n`](hyp:hq) is
[false](goal): at `n = 0` the single unit makes the two events complementary. -/
theorem no_consistent_gate_estimator_hyp_false {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)]
    (D : ∀ n, FiniteDesign (Ω n)) (a : ∀ n, Ω n → Fin (n + 1) → Bool)
    (hq : ∀ n, (D n).Pr (fun ω => a n ω = fun _ => true)
      + (D n).Pr (fun ω => a n ω = fun _ => false) ≤ 1 / 2) : False := by
  have hpt : ∀ ω, FiniteDesign.ind (fun ω => a 0 ω = fun _ => true) ω
      + FiniteDesign.ind (fun ω => a 0 ω = fun _ => false) ω = 1 := by
    intro ω
    unfold FiniteDesign.ind
    have hall : ∀ b : Bool, a 0 ω 0 = b → a 0 ω = fun _ => b := fun b hb =>
      funext fun k => by rw [Fin.fin_one_eq_zero k, hb]
    cases h0 : a 0 ω 0
    · have hne : ¬ a 0 ω = fun _ => true := fun h => by rw [h] at h0; exact Bool.noConfusion h0
      rw [if_neg hne, if_pos (hall false h0)]; norm_num
    · have hne : ¬ a 0 ω = fun _ => false := fun h => by rw [h] at h0; exact Bool.noConfusion h0
      rw [if_pos (hall true h0), if_neg hne]; norm_num
  have hsum : (D 0).Pr (fun ω => a 0 ω = fun _ => true)
      + (D 0).Pr (fun ω => a 0 ω = fun _ => false) = 1 := by
    unfold FiniteDesign.Pr
    rw [← FiniteDesign.E_add, (D 0).E_congr hpt, FiniteDesign.E_const]
  linarith [hq 0]

/-- **On one unit the error can be kept below `M/2`.** For [any design on one unit](hyp:D,a), the
estimator `Y − M/2` (under `A`) or `M/2 − Y` (under `B`) has [`Pr(|θ̂ − τ| ≥ M − δ) = 0` for every
schedule with outcomes in `(0, M)`](goal) when [`δ ≤ M/2`](hyp:hδM). So the one-unit case of
the original `no_consistent_gate_estimator`'s conclusion fails, and the repair had to drop it. -/
theorem one_unit_error_lt {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω) (a : Ω → Fin 1 → Bool)
    {M δ : ℝ} (hδM : δ ≤ M / 2) :
    ∃ T : Ω → (Fin 1 → ℝ) → ℝ, ∀ μ, InSet (Set.Ioo 0 M) μ →
      D.Pr (fun ω => M - δ ≤ |estimate a T μ ω - gate μ|) = 0 := by
  refine ⟨fun ω y => if a ω 0 then y 0 - M / 2 else M / 2 - y 0, fun μ hμ => ?_⟩
  refine Pr_eq_zero_of_forall_not D _ fun ω h => ?_
  have hall : ∀ b : Bool, a ω 0 = b → a ω = fun _ => b := fun b hb =>
    funext fun k => by rw [Fin.fin_one_eq_zero k, hb]
  have hg : gate μ = μ 0 (fun _ => true) - μ 0 (fun _ => false) := by
    simp [gate]
  have hlt : |estimate a (fun ω y => if a ω 0 then y 0 - M / 2 else M / 2 - y 0) μ ω - gate μ|
      < M / 2 := by
    unfold estimate obs
    rw [hg, abs_lt]
    cases h0 : a ω 0
    · simp only [h0, Bool.false_eq_true, if_false]
      rw [hall false h0]
      have := hμ 0 (fun _ => true)
      constructor <;> linarith [this.1, this.2]
    · simp only [h0, if_true]
      rw [hall true h0]
      have := hμ 0 (fun _ => false)
      constructor <;> linarith [this.1, this.2]
  linarith

/-- The repaired hypothesis (units `Fin (n + 2)`) [holds for the Bernoulli design](goal):
`Pr(Z = A) + Pr(Z = B) = 2·2^{-(n+2)} ≤ 1/2`. -/
theorem hq_repaired_bd (n : ℕ) :
    (bd (Fin (n + 2))).Pr (fun z => z = fun _ => true)
      + (bd (Fin (n + 2))).Pr (fun z => z = fun _ => false) ≤ 1 / 2 := by
  rw [bd_Pr_eq, bd_Pr_eq, Fintype.card_fin]
  have h : (1 / 2 : ℝ) ^ (n + 2) ≤ (1 / 2) ^ 2 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  linarith

/-- **`no_consistent_gate_estimator` (repaired) is not vacuous**: its hypothesis holds for the
Bernoulli designs. -/
theorem no_consistent_gate_estimator_witness {M δ : ℝ} (hδ : 0 < δ) (hδM : δ < M)
    (T : ∀ n, (Fin (n + 2) → Bool) → (Fin (n + 2) → ℝ) → ℝ) :
    ∃ μ : ∀ n, Fin (n + 2) → (Fin (n + 2) → Bool) → ℝ, (∀ n, InSet (Set.Ioo 0 M) (μ n)) ∧
      ∀ n, 1 / 4 ≤ (bd (Fin (n + 2))).Pr
        (fun z => M - δ ≤ |estimate (fun z => z) (T n) (μ n) z - gate (μ n)|) :=
  no_consistent_gate_estimator (fun n => bd (Fin (n + 2))) (fun _ z => z) hq_repaired_bd
    hδ hδM T

/-- **`not_unbiasedOn_crd` is not vacuous**: on two units with one treated, the estimand
`g(Y(A), Y(B)) = Y₀(A)` is non-constant on outcomes in `(0, 1)`. -/
theorem not_unbiasedOn_crd_witness (T : {S : Finset (Fin 2) // S.card = 1} → (Fin 2 → ℝ) → ℝ) :
    ¬ UnbiasedOn (completeRandomization (V := Fin 2) 1 (by simp)) (crdAssign 1)
      {μ | InSet (Set.Ioo 0 1) μ} (abEstimand fun ya _ => ya 0) T :=
  not_unbiasedOn_crd 1 one_pos (by simp) (𝒴 := Set.Ioo 0 1) (fun ya _ => ya 0)
    ⟨fun _ => 1 / 4, fun _ => 1 / 4, fun _ => 1 / 2, fun _ => 1 / 4,
      fun _ => ⟨by norm_num, by norm_num⟩, fun _ => ⟨by norm_num, by norm_num⟩,
      fun _ => ⟨by norm_num, by norm_num⟩, fun _ => ⟨by norm_num, by norm_num⟩, by norm_num⟩ T

/-- On two units [the estimand `clampTwo M (Y₀(A))` is onto `[0, M]` from outcomes in
`(0, M)`](goal), for [`M > 0`](hyp:hM). -/
lemma ontoIcc_w {M : ℝ} (hM : 0 < M) :
    OntoIcc (Set.Ioo 0 M) (fun (ya _ : Fin 2 → ℝ) => clampTwo M (ya 0)) M := by
  intro x hx
  refine ⟨fun _ => (x + M / 2) / 2, fun _ => (x + M / 2) / 2,
    fun _ => ⟨by linarith [hx.1], by linarith [hx.2]⟩,
    fun _ => ⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩
  show clampTwo M ((x + M / 2) / 2) = x
  unfold clampTwo
  rw [show 2 * ((x + M / 2) / 2) - M / 2 = x by ring, min_eq_right hx.2, max_eq_right hx.1]

/-- **`exists_mse_ge_bd` is not vacuous** (two units, `M = 1`, `g = clampTwo 1 (Y₀(A))`). -/
theorem exists_mse_ge_bd_witness (T : (Fin 2 → Bool) → (Fin 2 → ℝ) → ℝ) :
    ∃ μ, InSet (Set.Ioo 0 1) μ ∧
      (1 : ℝ) ^ 2 / 8 ≤ (bd (Fin 2)).E (fun z => (estimate (fun z => z) T μ z
        - abEstimand (fun (ya _ : Fin 2 → ℝ) => clampTwo 1 (ya 0)) μ) ^ 2) :=
  exists_mse_ge_bd (by simp) zero_le_one _ (ontoIcc_w one_pos) T

end ExperimentLib.Witness.BasseAiroldi

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.Witness.BasseAiroldi

@[deprecated (since := "2026-12-13")] alias theorem1_crd_witness := not_unbiasedOn_crd_witness
@[deprecated (since := "2026-12-13")]
alias basse_airoldi_theorem2_bd_witness := exists_mse_ge_bd_witness

end ExperimentLib.Witness.BasseAiroldi
