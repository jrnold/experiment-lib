/-
Vacuity sweep (M34): the hypotheses of the conditional CLT `clt_dim_spill_bounded` (and so of
`clt_dim_spill_cond`, which it calls) and of the joint CLT `clt_dim_spill_mix` have a model. See
`docs/notes/spillover-heterogeneity-proof-check.md`.

The model at stage `n` has `N = 2(n + 1)` units `Fin (n + 1) × Bool`, each its own cluster, and
the assignment that treats exactly the units with second coordinate `true`, so `n_T = n_C = N/2`.
Every unit sends the message `1`. Only the diagonal weights `Mᵢᵢ` are random, each an independent
fair `±1` coin; the off-diagonal weights are `0`. So `|supp| = N`, the weights are bounded by `1`,
each diagonal weight has variance `1`, and the total spillover noise is `N`. The constants are
`α = 1/2`, `W = Ḡ = Δ = η = 1`.

* `clt_bounded_witness`: `clt_dim_spill_bounded` holds on this model.
* `clt_mix_witness`: `clt_dim_spill_mix` holds with the point-mass design on that assignment.
* `unit_noise_witness`, `var_unit_spill_witness`: on the same units, with messages `1` and dense
  two-point weights of variance `1/N`, the per-unit noise tends to `1`.
* `outcomePath_example`: a path of eq. (3.2) that grows by one each period.
* `var_dim_simulation`, `networkNoise_simulation`: the paper's simulated model (`g = w`,
  `h = 1 − 1.2 w`) meets the condition of eqs. (4.6) and (4.7) at every period.
-/
module

public import ExperimentLib.Statistics.DesignBased.Designs
public import ExperimentLib.Papers.SpilloverHeterogeneity.Dynamic
public import ExperimentLib.Papers.SpilloverHeterogeneity.SpilloverHeterogeneityCLT
@[expose] public section

open scoped BigOperators
open Finset Filter Topology
open Causalean.Experimentation.DesignBased

namespace ExperimentLib.Witness.SpilloverHeterogeneity

/-- The [units at stage `n`](goal): `Fin (n + 1) × Bool`, `2(n + 1)` of them. -/
abbrev WU (n : ℕ) := Fin (n + 1) × Bool

/-- The [assignment](goal) that treats the units whose second coordinate is `true`. -/
def wz (n : ℕ) : WU n → Bool := fun p => p.2

/-- The [entry designs](goal): a fair coin for every entry. -/
noncomputable def wDe (n : ℕ) : WU n × WU n → FiniteDesign Bool :=
  fun _ => coinDesign (1 / 2) (by norm_num) (by norm_num)

/-- The [entry values](goal): `±1` on the diagonal, `0` off it. -/
noncomputable def ww (n : ℕ) : WU n × WU n → Bool → ℝ :=
  fun p e => if p.1 = p.2 then (if e then 1 else -1) else 0

/-- The [random entries](goal): the diagonal. -/
def wsupp (n : ℕ) : Finset (WU n × WU n) := univ.filter fun p => p.1 = p.2

-- The point-mass design lives in Foundations.
open ExperimentLib.Statistics.DesignBased (pointDesign)

lemma card_WU (n : ℕ) : (Fintype.card (WU n) : ℝ) = 2 * ((n : ℝ) + 1) := by
  simp [Fintype.card_prod]; ring

lemma var_ww (n : ℕ) (p : WU n × WU n) :
    (wDe n p).Var (ww n p) = if p.1 = p.2 then 1 else 0 := by
  unfold FiniteDesign.Var wDe ww
  by_cases h : p.1 = p.2
  · simp only [h, if_true, coinDesign_E]; norm_num
  · simp only [h, if_false, coinDesign_E]; norm_num

lemma abs_ww_le (n : ℕ) (p : WU n × WU n) (e : Bool) : |ww n p e| ≤ 1 := by
  unfold ww; split_ifs <;> norm_num

lemma ww_const (n : ℕ) (p : WU n × WU n) (hp : p ∉ wsupp n) (e e' : Bool) :
    ww n p e = ww n p e' := by
  have : ¬ p.1 = p.2 := by simpa [wsupp] using hp
  simp [ww, this]

lemma card_wsupp (n : ℕ) : ((wsupp n).card : ℝ) ≤ 1 * Fintype.card (WU n) := by
  have : (wsupp n).card = Fintype.card (WU n) := by
    rw [wsupp, ← Finset.card_univ (α := WU n)]
    refine Finset.card_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro p hp q hq h
      have hp' := (Finset.mem_filter.mp hp).2
      have hq' := (Finset.mem_filter.mp hq).2
      exact Prod.ext h (by rw [← hp', ← hq', h])
    · intro i _; exact ⟨(i, i), by simp, rfl⟩
  rw [this, one_mul]

lemma bothArms_wz (n : ℕ) : BothArms (id : WU n → WU n) (wz n) :=
  ⟨⟨(0, true), rfl⟩, ⟨(0, false), rfl⟩⟩

lemma nTreated_wz (n : ℕ) : nTreated (id : WU n → WU n) (wz n) = (n : ℝ) + 1 := by
  unfold nTreated unitTreatInd treatInd wz
  rw [Fintype.sum_prod_type]
  simp

lemma nControl_wz (n : ℕ) : nControl (id : WU n → WU n) (wz n) = (n : ℝ) + 1 := by
  unfold nControl unitTreatInd treatInd wz
  rw [Fintype.sum_prod_type]
  simp
  ring

lemma totNoise_wz (n : ℕ) :
    1 * (Fintype.card (WU n) : ℝ)
      ≤ totNoise (fun i k => (wDe n (i, k)).Var (ww n (i, k))) (fun _ _ => (1 : ℝ))
          (lift (id : WU n → WU n) (wz n)) := by
  unfold totNoise
  simp only [var_ww, one_pow, one_mul]
  simp

/-- **`clt_dim_spill_bounded` is not vacuous.** -/
theorem clt_bounded_witness (x : ℝ) :
    Tendsto (fun n => (entryDesign (wDe n)).Pr (fun ξ =>
        (dim (id : WU n → WU n) (spillOutcome (entryWeights (ww n) ξ) (fun _ _ => 1)
            (fun _ _ => 0)) (wz n)
          - (entryDesign (wDe n)).E
            (fun ξ => dim (id : WU n → WU n) (spillOutcome (entryWeights (ww n) ξ)
              (fun _ _ => 1) (fun _ _ => 0)) (wz n)))
        / Real.sqrt ((entryDesign (wDe n)).Var
            (fun ξ => dim (id : WU n → WU n) (spillOutcome (entryWeights (ww n) ξ)
              (fun _ _ => 1) (fun _ _ => 0)) (wz n)))
          ≤ x)) atTop (𝓝 (ProbabilityTheory.stdNormalCDF x)) := by
  have hN : Tendsto (fun n => (Fintype.card (WU n) : ℝ)) atTop atTop := by
    simp only [card_WU]
    refine Tendsto.const_mul_atTop (by norm_num) ?_
    exact tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hα : ∀ n, (1 / 2 : ℝ) * Fintype.card (WU n) = (n : ℝ) + 1 := fun n => by
    rw [card_WU]; ring
  exact clt_dim_spill_bounded (fun n => (id : WU n → WU n)) wz wDe ww (fun _ _ _ => 1)
    (fun _ _ _ => 0) wsupp ww_const bothArms_wz (1 / 2) (by norm_num)
    (fun n => by rw [hα, nTreated_wz]) (fun n => by rw [hα, nControl_wz])
    1 1 (by norm_num) (by norm_num) abs_ww_le (fun _ _ => by norm_num)
    1 card_wsupp 1 one_pos totNoise_wz hN x

/-- **`clt_dim_spill_mix` is not vacuous**, with the point-mass design on `wz`. -/
theorem clt_mix_witness (x : ℝ) :
    Tendsto (fun n => (mixDesign (pointDesign (wz n)) (fun _ => entryDesign (wDe n))).Pr
        (fun ω => studDim (id : WU n → WU n) (wDe n) (ww n) (fun _ _ => 1) (fun _ _ => 0)
          ω.1 ω.2 ≤ x)) atTop (𝓝 (ProbabilityTheory.stdNormalCDF x)) := by
  have hN : Tendsto (fun n => (Fintype.card (WU n) : ℝ)) atTop atTop := by
    simp only [card_WU]
    refine Tendsto.const_mul_atTop (by norm_num) ?_
    exact tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hα : ∀ n, (1 / 2 : ℝ) * Fintype.card (WU n) = (n : ℝ) + 1 := fun n => by
    rw [card_WU]; ring
  refine clt_dim_spill_mix (fun n => (id : WU n → WU n)) (fun n => pointDesign (wz n)) wDe ww
    (fun _ _ _ => 1) (fun _ _ _ => 0) wsupp ww_const (1 / 2) (by norm_num) 1 1 (by norm_num)
    (by norm_num) abs_ww_le 1 card_wsupp 1 one_pos ?_ hN x
  intro n z hz
  have hz' : z = wz n := by
    by_contra h; exact hz (by simp [pointDesign, h])
  subst hz'
  exact ⟨bothArms_wz n, by rw [hα, nTreated_wz], by rw [hα, nControl_wz],
    fun _ => by norm_num, totNoise_wz n⟩

open ExperimentLib.SpilloverHeterogeneity

lemma avg_sq_one (n : ℕ) :
    (∑ _k : WU n, (1 : ℝ) ^ 2) / Fintype.card (WU n) = 1 := by
  have h : (Fintype.card (WU n) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, div_self h]

/-- **`tendsto_unit_noise` is not vacuous**: messages `1` and `σ² = 1` on `2(n + 1)` units. -/
theorem unit_noise_witness :
    Tendsto (fun n => (1 : ℝ) / Fintype.card (WU n) * ∑ _k : WU n, (1 : ℝ) ^ 2) atTop
        (𝓝 (1 * 1)) ∧ (0 : ℝ) < 1 * 1 ∧
      ¬ Tendsto (fun n => (1 : ℝ) / Fintype.card (WU n) * ∑ _k : WU n, (1 : ℝ) ^ 2) atTop
        (𝓝 0) :=
  tendsto_unit_noise (V := WU) (fun _ _ => 1) 1 1 one_pos one_pos
    (tendsto_const_nhds.congr fun n => (avg_sq_one n).symm)

/-- **`tendsto_var_unit_spill` is not vacuous**: messages `1` and independent two-point weights of
mean zero and variance `1/N` on `N = 2(n + 1)` units. The variance of one unit's outcome tends
to `1`. -/
theorem var_unit_spill_witness :
    Tendsto (fun n => (twoPointDesign (U := WU n) (κ := WU n)).Var (fun ξ =>
        spillOutcome (twoPointWeights (fun _ _ => 0) (fun _ _ => 1 / Fintype.card (WU n)) ξ)
          (fun _ _ => 1) (fun _ _ => 0) (0, true) (wz n))) atTop (𝓝 (1 * 1)) :=
  tendsto_var_unit_spill (V := WU) (fun n => twoPointDesign (U := WU n) (κ := WU n))
    (fun n => twoPointWeights (fun _ _ => 0) (fun _ _ => 1 / Fintype.card (WU n)))
    (fun _ _ _ => 1) (fun _ _ _ => 0) 1 1 one_pos one_pos
    (fun n => (twoPoint_moments (U := WU n) (κ := WU n) _ _ fun _ _ => by positivity).2.1)
    (fun n => (twoPoint_moments (U := WU n) (κ := WU n) _ _ fun _ _ => by positivity).2.2)
    (fun _ => (0, true)) wz (tendsto_const_nhds.congr fun n => (avg_sq_one n).symm)

/-- **A path of eq. (3.2)**: two units, always treated, weights `1/2`, messages `W_{t+1}`, full
carryover, and `Y_0 = 0`. Each period adds one, so `Y_t = t`. -/
theorem outcomePath_example (t : ℕ) (i : Fin 2) :
    outcomePath (fun _ _ => 1 / 2) (fun _ _ _ => 0) treatMsg carryOver (fun _ => ()) (fun _ _ => 0)
      (fun _ => 0) (fun _ _ => true) t i = t := by
  induction t generalizing i with
  | zero => simp [outcomePath]
  | succ t ih =>
    rw [outcomePath_succ]
    simp only [spillOutcome, treatMsg, carryOver, ih, Fin.sum_univ_two]
    push_cast
    norm_num
    ring

/-- The direct term of the paper's simulation, `h_t(y, w, x) = 1 − 1.2 w`. -/
noncomputable def simDirect : ℕ → ℝ → Bool → Unit → ℝ := fun _ _ b _ =>
  1 - 1.2 * (if b then 1 else 0)

/-- **Eq. (4.7) in the paper's simulated model, at every period.** With `g_t = W_{t+1}` and
`h_t = 1 − 1.2 W_{t+1}`, and independent two-point weights of mean `μ/N` and variance `σ²/N`, the
hypotheses of `var_dim_outcomePath` hold for any noise, initial outcomes, treatments with both arms,
and `t`. -/
theorem var_dim_simulation {U : Type*} [Fintype U] [DecidableEq U] (μ σ2 : ℝ) (hσ : 0 ≤ σ2)
    (ε : ℕ → U → ℝ) (y0 : U → ℝ) (w : ℕ → U → Bool) (t : ℕ)
    (hz : BothArms (id : U → U) (w (t + 1))) :
    (twoPointDesign (U := U) (κ := U)).Var (fun ξ => dim (id : U → U)
        (fun i _ => outcomePath
          (twoPointWeights (fun _ _ => μ / Fintype.card U) (fun _ _ => σ2 / Fintype.card U) ξ)
          (fun _ _ _ => 0) treatMsg simDirect (fun _ => ()) ε y0 w (t + 1) i) (w (t + 1)))
      = σ2 / Fintype.card U * (∑ j, (if w (t + 1) j then (1 : ℝ) else 0) ^ 2)
          * (1 / nTreated (id : U → U) (w (t + 1)) + 1 / nControl (id : U → U) (w (t + 1))) := by
  obtain ⟨-, hcov, hvar⟩ := twoPoint_moments (U := U) (κ := U)
    (fun _ _ => μ / Fintype.card U) (fun _ _ => σ2 / Fintype.card U) (fun _ _ => by positivity)
  exact var_dim_outcomePath _
    (twoPointWeights (fun _ _ => μ / Fintype.card U) (fun _ _ => σ2 / Fintype.card U))
    (fun _ _ _ _ => 0) treatMsg simDirect (fun _ => ()) ε y0 w t σ2
    (by simpa only [add_zero] using hcov) (by simpa only [add_zero] using hvar)
    (fun j => if w (t + 1) j then (1 : ℝ) else 0)
    (fun i => 1 - 1.2 * (if w (t + 1) i then 1 else 0)) (fun _ _ => rfl) (fun _ _ => rfl) hz

/-- **Eq. (4.6) in the paper's simulated model, at every period**: the hypotheses of
`var_networkNoise` hold. -/
theorem networkNoise_simulation {U : Type*} [Fintype U] [DecidableEq U] (μ σ2 : ℝ) (hσ : 0 ≤ σ2)
    (ε : ℕ → U → ℝ) (y0 : U → ℝ) (w : ℕ → U → Bool) (t : ℕ) (i : U) :
    (twoPointDesign (U := U) (κ := U)).Var (fun ξ => ∑ j,
        (twoPointWeights (fun _ _ => μ / Fintype.card U) (fun _ _ => σ2 / Fintype.card U) ξ i j
          + 0 - μ / Fintype.card U) * (if w (t + 1) j then (1 : ℝ) else 0))
      = σ2 / Fintype.card U * ∑ j, (if w (t + 1) j then (1 : ℝ) else 0) ^ 2 := by
  obtain ⟨-, hcov, hvar⟩ := twoPoint_moments (U := U) (κ := U)
    (fun _ _ => μ / Fintype.card U) (fun _ _ => σ2 / Fintype.card U) (fun _ _ => by positivity)
  exact var_networkNoise _
    (twoPointWeights (fun _ _ => μ / Fintype.card U) (fun _ _ => σ2 / Fintype.card U))
    (fun _ _ _ _ => 0) treatMsg simDirect (fun _ => ()) ε y0 w t σ2
    (fun _ _ => μ / Fintype.card U)
    (by simpa only [add_zero] using hcov) (by simpa only [add_zero] using hvar)
    (fun j => if w (t + 1) j then (1 : ℝ) else 0) (fun _ _ => rfl) i

end ExperimentLib.Witness.SpilloverHeterogeneity
