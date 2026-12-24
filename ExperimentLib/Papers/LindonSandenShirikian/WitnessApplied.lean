/-
Satisfiability witnesses for Lindon, Sanden & Shirikian (arXiv:2205.14762v2): each probability
theorem applied to a concrete model, with every hypothesis discharged.

Two models.
* The constant model of `Witness.lean`: one outcome (`Ω = Unit`, `μ = δ_()`), both arms observe
  the constant `0`, so `F_{a,n} = F_{b,n} = F_a = F_b = 1[0 ≤ ·]` for `n ≥ 1`. It satisfies the
  DKW inequality (`dkw_const`) and the time-uniform band with radius `0` up to `α_max = 1`
  (`timeUniform_const`). Fixed-sample results are applied at `n_a = n_b = 1`, `α = 1/2`;
  sequential ones along the constant path `(1, 1)`.
* An i.i.d. model for the `_iid` results: `Ω = ℕ → ℝ` with the product law `δ₀^⊗ℕ` and the
  coordinates as observations (`iIndepFun_infinitePi`, `infinitePi_map_eval`).
-/
module

public import ExperimentLib.Papers.LindonSandenShirikian.DarlingRobbins
public import ExperimentLib.Papers.LindonSandenShirikian.HowardRamdas
public import ExperimentLib.Papers.LindonSandenShirikian.OrderStatistics
public import ExperimentLib.Papers.LindonSandenShirikian.QuantileDisjoint
public import ExperimentLib.Papers.LindonSandenShirikian.TestPValues

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace ExperimentLib
namespace LindonSandenShirikian
namespace WitnessApplied

/-! ### The constant model -/

/-- The single-outcome probability space. -/
noncomputable abbrev μ₀ : Measure Unit := Measure.dirac ()

/-- Every observation is `0`: the empirical distribution functions of both arms. -/
noncomputable abbrev G : ℕ → Unit → ℝ → ℝ := fun n _ => ecdf (fun _ => 0) n

/-- The true distribution function of both arms, `1[0 ≤ ·]`. -/
noncomputable abbrev F : ℝ → ℝ := pointCDF 0

/-- The radius `0`, at every sample size and level. -/
abbrev eps₀ : ℕ → ℝ → ℝ := fun _ _ => 0

/-- The sample size `1`. -/
abbrev n₁ : ℕ := 1

/-- The constant path `(1, 1)`. -/
abbrev path₁ : ℕ → Unit → ℕ × ℕ := fun _ _ => (1, 1)

lemma hDKW : DKW μ₀ G F := dkw_const μ₀ 0

lemma hU : UnitValued F := pointCDF_unitValued 0

lemma hmono : Monotone F := by
  intro a b hab
  simp only [F, pointCDF]
  split_ifs with h1 h2 <;> norm_num <;> linarith

/-- **Eq. (16) is satisfiable.** The constant model has a time-uniform band of radius `0` up to
`α_max = 1`. -/
theorem timeUniform_model : TimeUniform μ₀ G F eps₀ 1 :=
  timeUniform_const μ₀ 0 eps₀ (fun _ _ => le_rfl) 1

lemma hrad : ∀ (n : ℕ) (α β : ℝ), 0 < α → α ≤ β → eps₀ n β ≤ eps₀ n α :=
  fun _ _ _ _ _ => le_rfl

lemma hpath : ∀ t ω, 1 ≤ (path₁ t ω).1 ∧ 1 ≤ (path₁ t ω).2 := fun _ _ => ⟨le_rfl, le_rfl⟩

/-! ### Fixed-sample results (§3.2) -/

/-- **Eq. (5) applied**: the DKW band at `n = 1`, `α = 1/2`. -/
theorem band_fail_le_model :
    μ₀ {ω | ¬ Within (G n₁ ω) F (dkwEps n₁ (1 / 2))} ≤ ENNReal.ofReal (1 / 2) :=
  band_fail_le hDKW le_rfl (by norm_num) (by norm_num)

/-- **Eq. (7) applied**: the quantile band at `n = 1`, `α = 1/2`. -/
theorem measure_quantile_band_fail_le_model :
    μ₀ {ω | ¬ ∀ p, qLower (G n₁ ω) (p - dkwEps n₁ (1 / 2)) ≤ quantile F p ∧
        quantile F p ≤ qUpper (G n₁ ω) (p + dkwEps n₁ (1 / 2))} ≤ ENNReal.ofReal (1 / 2) :=
  measure_quantile_band_fail_le hDKW hmono le_rfl (by norm_num) (by norm_num)

/-- **Eq. (8) applied**: both bands at `n_a = n_b = 1`, `α = 1/2`. -/
theorem two_band_fail_le_model :
    μ₀ {ω | ¬ BothWithin (G n₁) (G n₁) F F n₁ n₁ (1 / 2) ω} ≤ ENNReal.ofReal (1 / 2) :=
  two_band_fail_le hDKW hDKW le_rfl le_rfl (by norm_num) (by norm_num)

/-- **Proposition 3.1 and eq. (9) applied.** -/
theorem measure_diff_band_fail_le_model :
    μ₀ {ω | ¬ ∀ x, diffL (G n₁ ω) (G n₁ ω) (dkwEps n₁ ((1 / 2) / 2)) (dkwEps n₁ ((1 / 2) / 2)) x ≤
        F x - F x ∧
      F x - F x ≤ diffU (G n₁ ω) (G n₁ ω) (dkwEps n₁ ((1 / 2) / 2)) (dkwEps n₁ ((1 / 2) / 2)) x} ≤
      ENNReal.ofReal (1 / 2) :=
  measure_diff_band_fail_le hDKW hDKW hU hU le_rfl le_rfl (by norm_num) (by norm_num)

/-- **Corollary 3.2 applied.** -/
theorem measure_sup_inf_band_fail_le_model :
    μ₀ {ω | ¬ ((((⨆ x, diffL (G n₁ ω) (G n₁ ω) (dkwEps n₁ ((1 / 2) / 2))
            (dkwEps n₁ ((1 / 2) / 2)) x) ≤ ⨆ x, (F x - F x)) ∧
        (⨆ x, (F x - F x)) ≤
          ⨆ x, diffU (G n₁ ω) (G n₁ ω) (dkwEps n₁ ((1 / 2) / 2)) (dkwEps n₁ ((1 / 2) / 2)) x) ∧
      (((⨅ x, diffL (G n₁ ω) (G n₁ ω) (dkwEps n₁ ((1 / 2) / 2))
            (dkwEps n₁ ((1 / 2) / 2)) x) ≤ ⨅ x, (F x - F x)) ∧
        (⨅ x, (F x - F x)) ≤
          ⨅ x, diffU (G n₁ ω) (G n₁ ω) (dkwEps n₁ ((1 / 2) / 2)) (dkwEps n₁ ((1 / 2) / 2)) x))} ≤
      ENNReal.ofReal (1 / 2) :=
  measure_sup_inf_band_fail_le hDKW hDKW hU hU le_rfl le_rfl (by norm_num) (by norm_num)

/-- **Corollary 3.3 (corrected `l`) applied.** -/
theorem measure_supNorm_band_fail_le_model :
    μ₀ {ω | ¬ (normLow (G n₁ ω) (G n₁ ω) (dkwEps n₁ ((1 / 2) / 2)) (dkwEps n₁ ((1 / 2) / 2)) ≤
        supNorm (fun x => F x - F x) ∧
      supNorm (fun x => F x - F x) ≤
        normUp (G n₁ ω) (G n₁ ω) (dkwEps n₁ ((1 / 2) / 2)) (dkwEps n₁ ((1 / 2) / 2)))} ≤
      ENNReal.ofReal (1 / 2) :=
  measure_supNorm_band_fail_le hDKW hDKW hU hU le_rfl le_rfl (by norm_num) (by norm_num)

/-- **Theorem 3.4 applied**, under the null `F_b ≤ F_a`. -/
theorem measure_diffL_pos_le_model :
    μ₀ {ω | ∃ x, 0 < diffL (G n₁ ω) (G n₁ ω) (dkwEps n₁ ((1 / 2) / 2))
        (dkwEps n₁ ((1 / 2) / 2)) x} ≤ ENNReal.ofReal (1 / 2) :=
  measure_diffL_pos_le hDKW hDKW hU hU (fun _ => le_rfl) le_rfl le_rfl (by norm_num)
    (by norm_num)

/-- **Corollary 3.5 and eq. (2) applied**, under the null `F_a ≤ F_b`. -/
theorem measure_diffU_neg_le_model :
    μ₀ {ω | ∃ x, diffU (G n₁ ω) (G n₁ ω) (dkwEps n₁ ((1 / 2) / 2))
        (dkwEps n₁ ((1 / 2) / 2)) x < 0} ≤ ENNReal.ofReal (1 / 2) :=
  measure_diffU_neg_le hDKW hDKW hU hU (fun _ => le_rfl) le_rfl le_rfl (by norm_num)
    (by norm_num)

/-- **Eq. (3) and the test of §3.2.6 applied**, under the null `F_a = F_b`. -/
theorem twoSided_typeI_model :
    μ₀ {ω | ∃ x, 0 < diffL (G n₁ ω) (G n₁ ω) (dkwEps n₁ ((1 / 2) / 2))
          (dkwEps n₁ ((1 / 2) / 2)) x ∨
        diffU (G n₁ ω) (G n₁ ω) (dkwEps n₁ ((1 / 2) / 2)) (dkwEps n₁ ((1 / 2) / 2)) x < 0} ≤
      ENNReal.ofReal (1 / 2) :=
  twoSided_typeI hDKW hDKW hU hU (fun _ => rfl) le_rfl le_rfl (by norm_num) (by norm_num)

/-- **Eq. (23) applied.** -/
theorem measure_abs_band_fail_le_model :
    μ₀ {ω | ¬ ∀ x,
      absLow (diffU (G n₁ ω) (G n₁ ω) (dkwEps n₁ ((1 / 2) / 2)) (dkwEps n₁ ((1 / 2) / 2)) x)
          (diffL (G n₁ ω) (G n₁ ω) (dkwEps n₁ ((1 / 2) / 2)) (dkwEps n₁ ((1 / 2) / 2)) x) ≤
        |F x - F x| ∧
      |F x - F x| ≤
        max |diffU (G n₁ ω) (G n₁ ω) (dkwEps n₁ ((1 / 2) / 2)) (dkwEps n₁ ((1 / 2) / 2)) x|
          |diffL (G n₁ ω) (G n₁ ω) (dkwEps n₁ ((1 / 2) / 2)) (dkwEps n₁ ((1 / 2) / 2)) x|} ≤
      ENNReal.ofReal (1 / 2) :=
  measure_abs_band_fail_le hDKW hDKW hU hU le_rfl le_rfl (by norm_num) (by norm_num)

/-- **Eq. (7) for the right-continuous quantile applied**, at `n = 1`, `α = 1/2`. -/
theorem measure_quantileR_band_fail_le_model :
    μ₀ {ω | ¬ ∀ p, qLower (G n₁ ω) (p - dkwEps n₁ (1 / 2)) ≤ quantileR F p ∧
        quantileR F p ≤ qUpper (G n₁ ω) (p + dkwEps n₁ (1 / 2))} ≤ ENNReal.ofReal (1 / 2) :=
  measure_quantileR_band_fail_le hDKW le_rfl (by norm_num) (by norm_num)

/-- **§3.2.7 applied** with `τ` equal to twice the radius. -/
theorem measure_tolerance_le_model :
    μ₀ {ω | (∀ x, diffL (G n₁ ω) (G n₁ ω) (dkwEps n₁ ((1 / 2) / 2)) (dkwEps n₁ ((1 / 2) / 2)) x ≤
          0 ∧
        0 ≤ diffU (G n₁ ω) (G n₁ ω) (dkwEps n₁ ((1 / 2) / 2)) (dkwEps n₁ ((1 / 2) / 2)) x) ∧
      2 * (dkwEps n₁ ((1 / 2) / 2) + dkwEps n₁ ((1 / 2) / 2)) <
        supNorm (fun x => F x - F x)} ≤ ENNReal.ofReal (1 / 2) :=
  measure_tolerance_le hDKW hDKW hU hU le_rfl le_rfl (by norm_num) (by norm_num) (by linarith)

/-- **§3.2.6, bullet 5, applied**: arm A observes `1`, arm B observes `0`, one observation each and
radii `1/4`. The quantile bands are disjoint at some `p`. -/
theorem quantile_bands_disjoint_model :
    ∃ p, 0 ≤ p ∧ p ≤ 1 ∧
      (qUpper (ecdf (fun _ => 1) 1) (p + 1 / 4) < qLower (ecdf (fun _ => 0) 1) (p - 1 / 4) ∨
        qUpper (ecdf (fun _ => 0) 1) (p + 1 / 4) < qLower (ecdf (fun _ => 1) 1) (p - 1 / 4)) := by
  refine (quantile_bands_disjoint_ecdf_iff (fun _ => 1) (fun _ => 0) le_rfl le_rfl (by norm_num)
    (by norm_num)).2 ⟨0, Or.inl ?_⟩
  rw [diffL_pos_iff (ecdf_unitValued _ _) (ecdf_unitValued _ _) (by norm_num) (by norm_num),
    ecdf_const _ le_rfl, ecdf_const _ le_rfl]
  norm_num [pointCDF]

/-- **§3.2.2 applied** to the sample `0, 1, 2` at `p = 1/2`. -/
theorem qUpper_ecdf_model :
    qUpper (ecdf (fun i => (i : ℝ)) 3) (1 / 2) =
      (TauCeti.orderStatistic
        (⟨⌊((3 : ℕ) : ℝ) * (1 / 2)⌋₊, floor_mul_lt (by norm_num) (by norm_num) (by norm_num)⟩ :
          Fin 3) (fun i : Fin 3 => ((i : ℕ) : ℝ)) : ℝ) :=
  (empirical_quantiles_eq_orderStatistic (fun i => (i : ℝ)) (by norm_num)).1 _ (by norm_num)
    (by norm_num)

/-! ### Sequential results (§3.3, Appendix D) -/

/-- **Eq. (17) applied** with `n* = 2`, `α = 1/2`. -/
theorem darlingRobbins_model :
    μ₀ {ω | ∃ n, 2 ≤ n ∧ ¬ Within (G n ω) F (darlingRobbinsEps (2 : ℕ) n (1 / 2))} ≤
      ENNReal.ofReal (1 / 2) :=
  darlingRobbins_band_fail_le hDKW le_rfl (by norm_num) (by norm_num)

/-- **Eq. (19) applied**: the constant model satisfies Howard & Ramdas's bound, so their radius is
time-uniform for it. -/
theorem timeUniform_howard_model :
    TimeUniform μ₀ G F (fun n α => howardEps n α) howardLevelMax :=
  timeUniform_howard (howardRamdasBound_const μ₀ 0)

/-- **Eq. (16) for two arms applied.** -/
theorem allWithin_fail_le_model :
    μ₀ {ω | ¬ AllWithin G G F F eps₀ (1 / 2) ω} ≤ ENNReal.ofReal (1 / 2) :=
  allWithin_fail_le timeUniform_model timeUniform_model (by norm_num) (by norm_num)

/-- **Eq. (18) applied**: Szörényi et al.'s radius is time-uniform for the constant model. -/
theorem szorenyi_timeUniform_model : TimeUniform μ₀ G F (fun n α => szEps n α) 1 :=
  szorenyi_timeUniform hDKW

/-- **Eq. (20) applied**: the sequential p-value at `s = 1/2`. -/
theorem measure_pSeq_le_model :
    μ₀ {ω | ∃ na nb, 1 ≤ na ∧ 1 ≤ nb ∧ pSeq G G eps₀ na nb ω ≤ 1 / 2} ≤ ENNReal.ofReal (1 / 2) :=
  measure_pSeq_le timeUniform_model timeUniform_model hU hU (fun _ => le_rfl) hrad
    (by norm_num) (by norm_num)

/-- **Eq. (21), the recursion, applied** along the constant path. -/
theorem runMin_succ_model :
    runMin G G eps₀ path₁ (0 + 1) () =
      min (runMin G G eps₀ path₁ 0 ())
        (pSeq G G eps₀ (path₁ (0 + 1) ()).1 (path₁ (0 + 1) ()).2 ()) :=
  runMin_succ G G eps₀ path₁ 0 ()

/-- **Eq. (21), validity, applied** along the constant path at `s = 1/2`. -/
theorem measure_runMin_le_model :
    μ₀ {ω | ∃ t, runMin G G eps₀ path₁ t ω ≤ 1 / 2} ≤ ENNReal.ofReal (1 / 2) :=
  measure_runMin_le timeUniform_model timeUniform_model hU hU (fun _ => le_rfl) hrad hpath
    (by norm_num) (by norm_num)

/-- **Eq. (21), anytime validity, applied** along the constant path. -/
theorem runMin_anytimeValid_model :
    Statistics.Sequential.IsAnytimeValid μ₀ (runMin G G eps₀ path₁) :=
  runMin_anytimeValid timeUniform_model timeUniform_model (by norm_num) hU hU (fun _ => le_rfl)
    hrad hpath

/-- **Eq. (21) at a stopping time, applied**, with `T = 1` and `s = 1/2`. -/
theorem runMin_at_randomTime_model :
    μ₀ {ω | ∃ t : ℕ, (fun _ => (1 : WithTop ℕ)) ω = t ∧ runMin G G eps₀ path₁ t ω ≤ 1 / 2} ≤
      ENNReal.ofReal (1 / 2) :=
  runMin_at_randomTime timeUniform_model timeUniform_model (by norm_num) hU hU (fun _ => le_rfl)
    hrad hpath (fun _ => 1) (by norm_num) (by norm_num)

/-- **Eqs. (26)–(28) applied**: the running intersections at `α = 1/2`. -/
theorem runningIntersection_cs_model :
    μ₀ {ω | ¬ ∀ na nb, 1 ≤ na → 1 ≤ nb →
      (((⨆ x, diffL (G na ω) (G nb ω) (eps₀ na ((1 / 2) / 2)) (eps₀ nb ((1 / 2) / 2)) x) ≤
          ⨆ x, (F x - F x)) ∧
        (⨆ x, (F x - F x)) ≤
          ⨆ x, diffU (G na ω) (G nb ω) (eps₀ na ((1 / 2) / 2)) (eps₀ nb ((1 / 2) / 2)) x) ∧
      (((⨅ x, diffL (G na ω) (G nb ω) (eps₀ na ((1 / 2) / 2)) (eps₀ nb ((1 / 2) / 2)) x) ≤
          ⨅ x, (F x - F x)) ∧
        (⨅ x, (F x - F x)) ≤
          ⨅ x, diffU (G na ω) (G nb ω) (eps₀ na ((1 / 2) / 2)) (eps₀ nb ((1 / 2) / 2)) x) ∧
      (normLow (G na ω) (G nb ω) (eps₀ na ((1 / 2) / 2)) (eps₀ nb ((1 / 2) / 2)) ≤
          supNorm (fun x => F x - F x) ∧
        supNorm (fun x => F x - F x) ≤
          normUp (G na ω) (G nb ω) (eps₀ na ((1 / 2) / 2)) (eps₀ nb ((1 / 2) / 2)))} ≤
      ENNReal.ofReal (1 / 2) :=
  runningIntersection_cs timeUniform_model timeUniform_model hU hU (by norm_num) (by norm_num)

/-- **Table 1, `A ≼ B`, applied** with `τ = 1`. -/
theorem measure_seqError_LE_le_model :
    μ₀ {ω | ∃ na nb, 1 ≤ na ∧ 1 ≤ nb ∧
      (((∀ x, F x ≤ F x) ∧ rejLE G G eps₀ (1 / 2) na nb ω) ∨
        ((⨆ x, diffU (G na ω) (G nb ω) (eps₀ na ((1 / 2) / 2)) (eps₀ nb ((1 / 2) / 2)) x) < 1 ∧
          ∃ x, 1 ≤ F x - F x))} ≤ ENNReal.ofReal (1 / 2) :=
  measure_seqError_LE_le timeUniform_model timeUniform_model hU hU (by norm_num) (by norm_num) 1

/-- **Table 1, `A ≽ B`, applied** with `τ = 1`. -/
theorem measure_seqError_GE_le_model :
    μ₀ {ω | ∃ na nb, 1 ≤ na ∧ 1 ≤ nb ∧
      (((∀ x, F x ≤ F x) ∧
          ∃ x, diffU (G na ω) (G nb ω) (eps₀ na ((1 / 2) / 2)) (eps₀ nb ((1 / 2) / 2)) x < 0) ∨
        (-1 < (⨅ x, diffL (G na ω) (G nb ω) (eps₀ na ((1 / 2) / 2)) (eps₀ nb ((1 / 2) / 2)) x) ∧
          ∃ x, F x - F x ≤ -1))} ≤ ENNReal.ofReal (1 / 2) :=
  measure_seqError_GE_le timeUniform_model timeUniform_model hU hU (by norm_num) (by norm_num) 1

/-- **Table 1, `A =ᵈ B` (corrected `l`), applied** with `τ = 1`. -/
theorem measure_seqError_EQ_le_model :
    μ₀ {ω | ∃ na nb, 1 ≤ na ∧ 1 ≤ nb ∧
      (((∀ x, F x = F x) ∧
          0 < normLow (G na ω) (G nb ω) (eps₀ na ((1 / 2) / 2)) (eps₀ nb ((1 / 2) / 2))) ∨
        (normUp (G na ω) (G nb ω) (eps₀ na ((1 / 2) / 2)) (eps₀ nb ((1 / 2) / 2)) < 1 ∧
          ∃ x, 1 ≤ |F x - F x|))} ≤ ENNReal.ofReal (1 / 2) :=
  measure_seqError_EQ_le timeUniform_model timeUniform_model hU hU (by norm_num) (by norm_num) 1

/-! ### The i.i.d. model -/

/-- The product law `δ₀^⊗ℕ` on sequences. -/
noncomputable abbrev P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ => Measure.dirac (0 : ℝ)

/-- The observations: the coordinates. -/
abbrev Xc : ℕ → (ℕ → ℝ) → ℝ := fun i ω => ω i

lemma Xc_meas : ∀ i, Measurable (Xc i) := fun i => measurable_pi_apply i

lemma Xc_indep : iIndepFun Xc P :=
  iIndepFun_infinitePi (P := fun _ : ℕ => Measure.dirac (0 : ℝ)) (X := fun _ x => x)
    (fun _ => measurable_id)

lemma Xc_map : ∀ i, P.map (Xc i) = Measure.dirac (0 : ℝ) := fun i =>
  Measure.infinitePi_map_eval _ i

/-- **Eq. (4) applied** to i.i.d. data with law `δ₀`. -/
theorem dkw_iid_model :
    DKW P (fun n ω => ecdf (fun i => Xc i ω) n) (cdf (Measure.dirac (0 : ℝ))) :=
  dkw_iid Xc_meas Xc_indep Xc_map

/-- **Eq. (17) for i.i.d. data applied**, with `n* = 2`, `α = 1/2`. -/
theorem darlingRobbins_iid_model :
    P {ω | ∃ n, 2 ≤ n ∧ ¬ Within (ecdf (fun i => Xc i ω) n) (cdf (Measure.dirac (0 : ℝ)))
      (darlingRobbinsEps (2 : ℕ) n (1 / 2))} ≤ ENNReal.ofReal (1 / 2) :=
  darlingRobbins_band_fail_le_iid Xc_meas Xc_indep Xc_map le_rfl (by norm_num) (by norm_num)

/-- **Eq. (5) for i.i.d. data applied**, at `n = 1`, `α = 1/2`. -/
theorem band_fail_le_iid_model :
    P {ω | ¬ Within (ecdf (fun i => Xc i ω) n₁) (cdf (Measure.dirac (0 : ℝ))) (dkwEps n₁ (1 / 2))} ≤
      ENNReal.ofReal (1 / 2) :=
  band_fail_le_iid Xc_meas Xc_indep Xc_map le_rfl (by norm_num) (by norm_num)

/-- **Eq. (18) for i.i.d. data applied.** -/
theorem szorenyi_timeUniform_iid_model :
    TimeUniform P (fun n ω => ecdf (fun i => Xc i ω) n) (cdf (Measure.dirac (0 : ℝ)))
      (fun n α => szEps n α) 1 :=
  szorenyi_timeUniform_iid Xc_meas Xc_indep Xc_map

/-- **Theorem 3.4 for i.i.d. arms applied**: both arms i.i.d. `δ₀`. -/
theorem measure_diffL_pos_le_of_iid_model :
    P {ω | ∃ x, 0 < diffL (ecdf (fun i => Xc i ω) n₁) (ecdf (fun i => Xc i ω) n₁)
        (dkwEps n₁ ((1 / 2) / 2)) (dkwEps n₁ ((1 / 2) / 2)) x} ≤ ENNReal.ofReal (1 / 2) :=
  measure_diffL_pos_le_of_iid Xc_meas Xc_indep Xc_map Xc_meas Xc_indep Xc_map
    (fun _ => le_rfl) le_rfl le_rfl (by norm_num) (by norm_num)

end WitnessApplied
end LindonSandenShirikian
end ExperimentLib
