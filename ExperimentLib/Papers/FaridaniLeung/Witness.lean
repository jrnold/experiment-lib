/-
Faridani & Leung (arXiv 2609.08335 v1): counterexamples and non-vacuity witnesses. All
configurations are on the line `ℝ`.

* `zbias_counterexample` (eq. `Zbias`): with `c = γ = r = 1` and `Δ = [0, 1/2]`, an outcome and a
  unit measure that satisfy Assumptions 1 and 2 have `|μ(X₁, 𝐒) − μ(X₁, {X₁})| = 5/4 > 1 = c·r^{−γ}`
  whenever `X₁ ∈ [0, 1/20)` and `X₂ ∈ [21/20, 11/10]` are both treated. The second site is more
  than `r` from `X₁` but within `3/5` of the unit at `1/2`, which is in `X₁`'s annulus. The
  corrected radius `r − sup Δ = 1/2` gives the bound `2 ≥ 5/4` (`abs_thetaHat_sub_le`).
* `witness_bias`, `witness_unbiased`: the hypotheses of `abs_bias_le_rpow` and of
  `integral_E_thetaStar` can hold, so those results are not vacuous.
* `bTilde_neg`, `bPaper_neg`, `E_sigmaOracle_lt_var` (Theorem 4): three proto-sites at
  `0, 3/2, 3` with `r = 1` and `τ = (1, −2, 1)` give `B̃ = −2/9` and `ℬₙ = −8/9`, so the oracle
  variance estimator underestimates `Var(θ̂* | 𝒳ₙ)` for every `p`.
* `lprod_ratio_unbounded` (proof of Lemma B.3, `|S| = 3`): for every `K` there are three
  proto-sites pairwise more than `r` apart with `Nᵢ/(Nᵢ − mᵢⱼ − mᵢₖ) = 2K + 1`, while each pairwise
  ratio `Nᵢ/(Nᵢ − mᵢⱼ)` stays at most `2`. Bounds on the pairwise ratios (Lemma B.2) therefore do
  not bound the three-site ratios the proof uses. Lemma B.3 itself holds
  (`prod_mul_Pr_allPotential_le`).
* `lNm_ratio_unbounded` (Lemma B.2): on a unit grid, an end site `i` and a site just beyond `r`
  give `Nᵢ/(Nᵢ − mᵢⱼ) = Nᵢ`, unbounded as the grid grows.
* `ptSpillover_stepYLocal_zero`, `ptSpillover_stepY_id`: the Step 1 outcome of Theorem 2 satisfies
  Assumption 1 with `c = 2^γ`, after the repair in the first case and with every point covered in
  the second.

See `docs/notes/faridani-leung-proof-check.md`.
-/
module

public import ExperimentLib.Papers.FaridaniLeung.Variance
public import ExperimentLib.Papers.FaridaniLeung.Bias
public import ExperimentLib.Papers.FaridaniLeung.Minimax
public import ExperimentLib.Papers.FaridaniLeung.Examples

@[expose] public section

open scoped BigOperators
open Finset MeasureTheory
open Causalean.Experimentation.DesignBased
open ExperimentLib.FaridaniLeung

namespace ExperimentLib.FaridaniLeungWitness

/-! ### Eq. `Zbias` uses the wrong radius -/

/-- [The unit measure `η`](goal): Lebesgue measure on the line plus an atom of mass `3` at
`1/2`. -/
noncomputable def zη : Measure ℝ := volume + (3 : ENNReal) • Measure.dirac (1 / 2)

/-- [The annulus distances `Δ = [0, 1/2]`](goal). -/
noncomputable def zΔ : Set ℝ := Set.Icc 0 (1 / 2)

open Classical in
/-- [The outcome `5/3·1{x = 1/2}·1{S ∩ [21/20, 11/10] ≠ ∅}`](goal) of [a unit](hyp:x) under [a
finite set of treated points](hyp:S). -/
noncomputable def zY (x : ℝ) (S : Finset ℝ) : ℝ :=
  if x = 1 / 2 ∧ ∃ y ∈ S, 21 / 20 ≤ y ∧ y ≤ 11 / 10 then 5 / 3 else 0

lemma zY_nonneg (x : ℝ) (S : Finset ℝ) : 0 ≤ zY x S := by unfold zY; split_ifs <;> norm_num

lemma zY_le (x : ℝ) (S : Finset ℝ) : zY x S ≤ 5 / 3 := by unfold zY; split_ifs <;> norm_num

/-- [The outcome satisfies Assumption 1 with `c = γ = 1`](goal). -/
lemma ptSpillover_zY : PtSpillover zY 1 1 := by
  intro x s hs S S' h
  rw [Real.rpow_neg_one, one_mul]
  by_cases hx : x = 1 / 2
  swap
  · simp only [zY, hx, false_and, if_false, sub_self, abs_zero]; positivity
  by_cases hs' : 3 / 5 ≤ s
  · have near : ∀ y : ℝ, 21 / 20 ≤ y ∧ y ≤ 11 / 10 → dist x y ≤ s := fun y hy => by
      rw [Real.dist_eq, hx, abs_le]; constructor <;> linarith [hy.1, hy.2]
    have : (∃ y ∈ S, 21 / 20 ≤ y ∧ y ≤ 11 / 10) ↔ ∃ y ∈ S', 21 / 20 ≤ y ∧ y ≤ 11 / 10 :=
      ⟨fun ⟨y, hy, hd⟩ => ⟨y, (h y (near y hd)).mp hy, hd⟩,
        fun ⟨y, hy, hd⟩ => ⟨y, (h y (near y hd)).mpr hy, hd⟩⟩
    simp only [zY, this, sub_self, abs_zero]
    positivity
  · have h1 : |zY x S - zY x S'| ≤ 5 / 3 := by
      rw [abs_le]; constructor <;> linarith [zY_nonneg x S, zY_nonneg x S', zY_le x S, zY_le x S']
    have h2 := inv_anti₀ hs (not_le.mp hs').le
    norm_num at h2
    linarith

lemma annulus_zΔ (s : ℝ) : annulus zΔ s = Set.Icc (s - 1 / 2) (s + 1 / 2) := annulus_Icc s

lemma zη_real {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : zη.real (annulus zΔ s) = 4 := by
  have hm : (1 / 2 : ℝ) ∈ Set.Icc (s - 1 / 2) (s + 1 / 2) := ⟨by linarith, by linarith⟩
  rw [annulus_zΔ, zη, Measure.real, Measure.add_apply, Measure.smul_apply,
    Measure.dirac_apply' _ measurableSet_Icc, Set.indicator_of_mem hm, Real.volume_Icc,
    show s + 1 / 2 - (s - 1 / 2) = 1 by ring]
  norm_num

lemma measurable_zY (S : Finset ℝ) : Measurable fun x => zY x S := by
  classical
  by_cases hS : ∃ y ∈ S, 21 / 20 ≤ y ∧ y ≤ 11 / 10
  · simp only [zY, hS, and_true]
    exact Measurable.ite (measurableSet_singleton _) measurable_const measurable_const
  · simp only [zY, hS, and_false, if_false]
    exact measurable_const

/-- [`η` and the outcome satisfy Assumption 2 as printed, with `c₀ = 1/2` and `M = 6`](goal). -/
lemma boundedResponse_zY : BoundedResponse zη zΔ Set.univ zY (1 / 2) 6 where
  pos := by norm_num
  mass s := by
    refine lt_of_lt_of_le ?_ (Measure.le_add_right (le_refl volume) (annulus zΔ s) :
      volume (annulus zΔ s) ≤ zη (annulus zΔ s))
    rw [annulus_zΔ, Real.volume_Icc]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  meas S _ := (measurable_zY S).aestronglyMeasurable
  bound B _ S _ := by
    have hzero : ∀ᵐ x ∂(volume : Measure ℝ), ‖zY x S‖ₑ = 0 := by
      have : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 1 / 2 := by simp [ae_iff]
      filter_upwards [this] with x hx
      rw [zY, if_neg (fun h => hx h.1), enorm_zero]
    have hle : ∫⁻ x in B, ‖zY x S‖ₑ ∂zη ≤ ∫⁻ x, ‖zY x S‖ₑ ∂zη := setLIntegral_le_lintegral _ _
    refine hle.trans_lt ?_
    rw [zη, lintegral_add_measure, lintegral_smul_measure, lintegral_congr_ae hzero,
      lintegral_zero, zero_add, lintegral_dirac, smul_eq_mul]
    have h1 : ‖zY (1 / 2) S‖ₑ ≤ ENNReal.ofReal (5 / 3) := by
      rw [Real.enorm_eq_ofReal (zY_nonneg _ _)]
      exact ENNReal.ofReal_le_ofReal (zY_le _ _)
    calc (3 : ENNReal) * ‖zY (1 / 2) S‖ₑ ≤ 3 * ENNReal.ofReal (5 / 3) := by gcongr
      _ = ENNReal.ofReal 5 := by
          rw [show (3 : ENNReal) = ENNReal.ofReal 3 by norm_num,
            ← ENNReal.ofReal_mul (by norm_num)]
          norm_num
      _ < ENNReal.ofReal 6 := (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)

/-- For [a site in `[0, 1]`](hyp:h0,h1), [`μ(s, S)` is `5/4` if `S` meets `[21/20, 11/10]` and `0`
if not](goal). -/
lemma siteMean_zY {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (S : Finset ℝ) :
    siteMean zη zΔ zY s S = 3 * zY (1 / 2) S / 4 := by
  have hm : (1 / 2 : ℝ) ∈ Set.Icc (s - 1 / 2) (s + 1 / 2) := ⟨by linarith, by linarith⟩
  have hzero : ∀ᵐ x ∂(volume : Measure ℝ).restrict (Set.Icc (s - 1 / 2) (s + 1 / 2)),
      zY x S = 0 := by
    refine ae_restrict_of_ae ?_
    have : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 1 / 2 := by simp [ae_iff]
    filter_upwards [this] with x hx
    exact if_neg fun h => hx h.1
  have hi1 : Integrable (fun x => zY x S)
      ((volume : Measure ℝ).restrict (Set.Icc (s - 1 / 2) (s + 1 / 2))) :=
    (integrable_zero _ _ _).congr (hzero.mono fun x hx => hx.symm)
  have hi2 : Integrable (fun x => zY x S) ((3 : ENNReal) • Measure.dirac (1 / 2 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  unfold siteMean
  rw [zη_real h0 h1, annulus_zΔ, zη, Measure.restrict_add, Measure.restrict_smul,
    restrict_dirac' measurableSet_Icc, if_pos hm, integral_add_measure hi1 hi2,
    integral_congr_ae hzero, integral_zero, zero_add, integral_smul_measure, integral_dirac]
  norm_num

/-- **Eq. `Zbias` fails.** Take `η` = Lebesgue measure plus an atom of mass `3` at `1/2`,
`Δ = [0, 1/2]`, `r = 1`, and `Yₓ(S) = 5/3·1{x = 1/2}·1{S ∩ [21/20, 11/10] ≠ ∅}`. [Assumption 1 holds
with `c = γ = 1` and Assumption 2 holds as printed. For all proto-sites `X₁ ∈ [0, 1/20)` and
`X₂ ∈ [21/20, 11/10]`, both are potential sites under every ranking, and when both are treated
`|μ(X₁, 𝐒) − μ(X₁, {X₁})| > 1 = c·r^{−γ}`](goal). The difference is `5/4`. The positions fill a
set with interior, so for a density that is positive there the failure has positive
probability. -/
theorem zbias_counterexample :
    PtSpillover zY 1 1 ∧ BoundedResponse zη zΔ Set.univ zY (1 / 2) 6 ∧
      ∀ X : Fin 2 → ℝ, 0 ≤ X 0 → X 0 < 1 / 20 → 21 / 20 ≤ X 1 → X 1 ≤ 11 / 10 →
        (∀ θ i, IsPotential X 1 θ i) ∧
          ∀ θ : Ranking (Fin 2), 1 * (1 : ℝ) ^ (-(1 : ℝ)) <
            |siteMean zη zΔ zY (X 0) (treated X 1 (θ, fun _ => true))
              - siteMean zη zΔ zY (X 0) {X 0}| := by
  refine ⟨ptSpillover_zY, boundedResponse_zY, fun X h1 h2 h3 h4 => ?_⟩
  have hpot : ∀ θ i, IsPotential X 1 θ i := by
    intro θ i
    rw [isPotential_iff]
    intro j hj
    rw [mem_nbhd, Real.dist_eq, abs_le] at hj
    have : j = i := by
      fin_cases i <;> fin_cases j <;> simp at hj ⊢ <;> linarith [hj.1, hj.2]
    subst this
    exact lt_irrefl _
  refine ⟨hpot, fun θ => ?_⟩
  have hin : ∃ y ∈ treated X 1 (θ, fun _ => true), 21 / 20 ≤ y ∧ y ≤ 11 / 10 :=
    ⟨X 1, mem_treated.mpr ⟨1, ⟨hpot θ 1, rfl⟩, rfl⟩, h3, h4⟩
  have hout : ¬ ∃ y ∈ ({X 0} : Finset ℝ), 21 / 20 ≤ y ∧ y ≤ 11 / 10 := by
    rintro ⟨y, hy, h5, -⟩
    rw [Finset.mem_singleton] at hy
    linarith
  rw [siteMean_zY h1 (by linarith), siteMean_zY h1 (by linarith)]
  simp only [zY, hin, hout, and_true, and_false, if_true, if_false]
  norm_num

/-! ### The variance estimator is not conservative at finite `n` -/

/-- [Proto-sites at `0, 3/2, 3`](goal). -/
noncomputable def bX : Fin 3 → ℝ := ![0, 3 / 2, 3]

/-- [Treated means `(1, −2, 1)`](goal). -/
noncomputable def bμ1 : Fin 3 → ℝ := ![1, -2, 1]

/-- [Control means zero](goal). -/
def bμ0 : Fin 3 → ℝ := fun _ => 0

/-- [`B̃ = −2/9`](goal): the kernel `1{‖Xᵢ − Xⱼ‖ ≤ 2}` links the middle site to both ends, and
`τ = (1, −2, 1)` puts negative weight on those links. -/
theorem bTilde_neg : bTilde bX 1 bμ1 bμ0 = -(2 / 9) := by
  unfold bTilde tauBar kern
  simp only [Fin.sum_univ_three, bX, bμ1, bμ0, Real.dist_eq, Fintype.card_fin,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  norm_num [abs_le]

/-- [The paper's off-diagonal `ℬₙ = −8/9`](goal) in the same configuration. -/
theorem bPaper_neg : bPaper bX 1 bμ1 bμ0 = -(8 / 9) := by
  have h := bTilde_eq (X := bX) (r := 1) (by norm_num) bμ1 bμ0
  rw [bTilde_neg] at h
  have hd : (1 / (Fintype.card (Fin 3) : ℝ)) ^ 2 * ∑ i, (bμ1 i - bμ0 i - tauBar bμ1 bμ0) ^ 2
      = 6 / 9 := by
    unfold tauBar
    simp only [Fin.sum_univ_three, bμ1, bμ0, Fintype.card_fin, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    norm_num
  linarith

/-- **No finite conservativeness.** For [`0 < p < 1`](hyp:hp0,hp1), [the oracle variance
estimator's mean is `Var(θ̂* | 𝒳ₙ) − 2/9`, strictly below the variance](goal). -/
theorem E_sigmaOracle_lt_var {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (flDesign (Fin 3) p hp0.le hp1.le).E (sigmaOracle bX 1 p bμ1 bμ0)
      < (flDesign (Fin 3) p hp0.le hp1.le).Var (thetaStar bX 1 p bμ1 bμ0) := by
  rw [E_sigmaOracle (by norm_num) hp0 hp1, bTilde_neg]
  linarith

/-! ### Lemma `lprod`: the three-site ratio is unbounded -/

/-- [Positions for the three-site configuration with `K` points in each lens](goal), for [a
lens size](hyp:K): `i` at `0`, `j` at `3/2`, `k` at `−3/2`, and `K` distinct points in each of
`[3/4, 7/8)` and `(−7/8, −3/4]`. With `r = 1` the lenses `B(Xᵢ, 1) ∩ B(Xⱼ, 1)` and
`B(Xᵢ, 1) ∩ B(Xₖ, 1)` cover all of `B(Xᵢ, 1) ∩ 𝒳ₙ` except `i` itself. All distance comparisons
are strict, so nearby configurations behave the same. -/
noncomputable def lX (K : ℕ) : Fin 3 ⊕ (Fin K ⊕ Fin K) → ℝ
  | Sum.inl a => ![0, 3 / 2, -(3 / 2)] a
  | Sum.inr (Sum.inl m) => 3 / 4 + (m : ℝ) / (8 * (K + 1))
  | Sum.inr (Sum.inr m) => -(3 / 4 + (m : ℝ) / (8 * (K + 1)))

lemma lens_bounds (K : ℕ) (m : Fin K) :
    0 ≤ (m : ℝ) / (8 * (K + 1)) ∧ (m : ℝ) / (8 * (K + 1)) ≤ 1 / 8 := by
  have hm : (m : ℝ) ≤ K := by exact_mod_cast m.isLt.le
  have hK : (0 : ℝ) < 8 * (K + 1) := by positivity
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ hK]
  linarith

lemma card_filter_lX {K : ℕ} (P : Fin 3 ⊕ (Fin K ⊕ Fin K) → Prop) [DecidablePred P] :
    ((univ.filter P).card : ℝ)
      = ∑ a : Fin 3, (if P (Sum.inl a) then 1 else 0)
        + ∑ m : Fin K, (if P (Sum.inr (Sum.inl m)) then 1 else 0)
        + ∑ m : Fin K, (if P (Sum.inr (Sum.inr m)) then 1 else 0) := by
  rw [Finset.card_filter]
  push_cast
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, add_assoc]

lemma sum_ite_const_one {K : ℕ} (P : Fin K → Prop) [DecidablePred P] (h : ∀ m, P m) :
    ∑ m : Fin K, (if P m then (1 : ℝ) else 0) = K := by
  simp [h]

lemma sum_ite_const_zero {K : ℕ} (P : Fin K → Prop) [DecidablePred P] (h : ∀ m, ¬ P m) :
    ∑ m : Fin K, (if P m then (1 : ℝ) else 0) = 0 := by
  simp [h]

/-- [In the configuration `lX K` with `r = 1`, `Nᵢ = 2K + 1`, `mᵢⱼ = mᵢₖ = K`](goal), for [any
lens size](hyp:K), where `i, j, k` are the proto-sites at `0, 3/2, −3/2`. -/
lemma lX_counts (K : ℕ) :
    (nCount (lX K) 1 (Sum.inl 0) : ℝ) = 2 * K + 1 ∧
      (mCount (lX K) 1 (Sum.inl 0) (Sum.inl 1) : ℝ) = K ∧
      (mCount (lX K) 1 (Sum.inl 0) (Sum.inl 2) : ℝ) = K := by
  have hb := lens_bounds K
  -- distances from the three proto-sites to the lens points
  have hA : ∀ m : Fin K, |(0 : ℝ) - (3 / 4 + (m : ℝ) / (8 * (K + 1)))| ≤ 1 := fun m => by
    rw [abs_le]; constructor <;> linarith [(hb m).1, (hb m).2]
  have hB : ∀ m : Fin K, |(0 : ℝ) - -(3 / 4 + (m : ℝ) / (8 * (K + 1)))| ≤ 1 := fun m => by
    rw [abs_le]; constructor <;> linarith [(hb m).1, (hb m).2]
  have hC : ∀ m : Fin K, |(3 / 2 : ℝ) - (3 / 4 + (m : ℝ) / (8 * (K + 1)))| ≤ 1 := fun m => by
    rw [abs_le]; constructor <;> linarith [(hb m).1, (hb m).2]
  have hD : ∀ m : Fin K, ¬ |(3 / 2 : ℝ) - -(3 / 4 + (m : ℝ) / (8 * (K + 1)))| ≤ 1 := fun m => by
    rw [abs_le]; intro h; linarith [(hb m).1, h.2]
  have hE : ∀ m : Fin K, ¬ |-(3 / 2 : ℝ) - (3 / 4 + (m : ℝ) / (8 * (K + 1)))| ≤ 1 := fun m => by
    rw [abs_le]; intro h; linarith [(hb m).1, h.1]
  have hF : ∀ m : Fin K, |-(3 / 2 : ℝ) - -(3 / 4 + (m : ℝ) / (8 * (K + 1)))| ≤ 1 := fun m => by
    rw [abs_le]; constructor <;> linarith [(hb m).1, (hb m).2]
  refine ⟨?_, ?_, ?_⟩
  · unfold nCount nbhd
    rw [card_filter_lX, Fin.sum_univ_three]
    simp only [lX, Real.dist_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, hA, hB, if_true, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    norm_num [abs_le]
    ring
  · unfold mCount nbhd
    rw [← Finset.filter_and, card_filter_lX, Fin.sum_univ_three]
    simp only [lX, Real.dist_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, hA, hC, hD, and_self, and_false, if_true, if_false,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Finset.sum_const_zero, add_zero]
    norm_num [abs_le]
  · unfold mCount nbhd
    rw [← Finset.filter_and, card_filter_lX, Fin.sum_univ_three]
    simp only [lX, Real.dist_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, hB, hE, hF, and_self, and_false, if_true, if_false,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Finset.sum_const_zero, add_zero]
    norm_num [abs_le]

/-- **The proof of Lemma `lprod` (`|S| = 3`) does not give `O(1)`.** For [every lens size
`K`](hyp:K), the proto-sites `i, j, k` at `0, 3/2, −3/2` are pairwise more than `r = 1` apart,
[the three-site ratio `Nᵢ/(Nᵢ − mᵢⱼ − mᵢₖ)` equals `2K + 1`, while both pairwise ratios
`Nᵢ/(Nᵢ − mᵢⱼ)`, `Nᵢ/(Nᵢ − mᵢₖ)` (the ones Lemma `lNm` bounds) are at most `2`](goal). -/
theorem lprod_ratio_unbounded (K : ℕ) :
    1 < dist (lX K (Sum.inl 0)) (lX K (Sum.inl 1)) ∧
      1 < dist (lX K (Sum.inl 0)) (lX K (Sum.inl 2)) ∧
      1 < dist (lX K (Sum.inl 1)) (lX K (Sum.inl 2)) ∧
      (nCount (lX K) 1 (Sum.inl 0) : ℝ) /
          (nCount (lX K) 1 (Sum.inl 0) - mCount (lX K) 1 (Sum.inl 0) (Sum.inl 1)
            - mCount (lX K) 1 (Sum.inl 0) (Sum.inl 2)) = 2 * K + 1 ∧
      (nCount (lX K) 1 (Sum.inl 0) : ℝ) /
          (nCount (lX K) 1 (Sum.inl 0) - mCount (lX K) 1 (Sum.inl 0) (Sum.inl 1)) ≤ 2 ∧
      (nCount (lX K) 1 (Sum.inl 0) : ℝ) /
          (nCount (lX K) 1 (Sum.inl 0) - mCount (lX K) 1 (Sum.inl 0) (Sum.inl 2)) ≤ 2 := by
  obtain ⟨hN, hj, hk⟩ := lX_counts K
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try (simp only [lX, Real.dist_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; norm_num [lt_abs]; done)
  · rw [hN, hj, hk]
    ring_nf
  · rw [hN, hj, div_le_iff₀ (by linarith)]
    linarith
  · rw [hN, hk, div_le_iff₀ (by linarith)]
    linarith

/-! ### Lemma B.2 fails at the boundary -/

/-- [A unit grid `0, 1, …, 2m + 1` of proto-sites](goal), for [a half-width](hyp:m): density one
on an interval. -/
noncomputable def gX (m : ℕ) : Fin (2 * m + 2) → ℝ := fun k => (k : ℕ)

lemma card_filter_le (m N : ℕ) (h : m < N) :
    ((univ : Finset (Fin N)).filter fun k : Fin N => k.val ≤ m).card = m + 1 := by
  rw [← Finset.card_map Fin.valEmbedding]
  have : ((univ : Finset (Fin N)).filter fun k : Fin N => k.val ≤ m).map Fin.valEmbedding
      = Finset.range (m + 1) := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_range]
    constructor
    · rintro ⟨a, ha, rfl⟩; omega
    · intro hx; exact ⟨⟨x, by omega⟩, by simp; omega, rfl⟩
  rw [this, Finset.card_range]

lemma card_filter_Icc (m N : ℕ) (h : m < N) :
    ((univ : Finset (Fin N)).filter fun k : Fin N => 1 ≤ k.val ∧ k.val ≤ m).card = m := by
  rw [← Finset.card_map Fin.valEmbedding]
  have : ((univ : Finset (Fin N)).filter fun k : Fin N => 1 ≤ k.val ∧ k.val ≤ m).map
      Fin.valEmbedding = Finset.Icc 1 m := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_Icc]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hx; exact ⟨⟨x, by omega⟩, hx, rfl⟩
  rw [this, Nat.card_Icc]
  omega

/-- **The finite analogue of Lemma B.2 fails.** On [the unit grid `gX m`](hyp:m) with
`r = m + 1/2`, the end site `i = 0` and the site `j = m + 1` are [more than `r` apart, and
`Nᵢ/(Nᵢ − mᵢⱼ) = m + 1 = Nᵢ`](goal): the ball of `j` covers every proto-site of `i`'s ball except
`i` itself. The grid is deterministic. That random proto-sites produce such configurations with
`Nᵢ → ∞`, so that the almost-sure `O(1)` bound of Lemma B.2 fails, is argued by hand in the note:
near the end of an interval, near a corner of aperture at most `120°` in the plane, and, when
`nβₙᵈ = o(log n)`, in the interior. -/
theorem lNm_ratio_unbounded (m : ℕ) :
    (m : ℝ) + 1 / 2 < dist (gX m 0) (gX m ⟨m + 1, by omega⟩) ∧
      (nCount (gX m) (m + 1 / 2) 0 : ℝ) /
          (nCount (gX m) (m + 1 / 2) 0 - mCount (gX m) (m + 1 / 2) 0 ⟨m + 1, by omega⟩)
        = m + 1 := by
  have hN : nCount (gX m) (m + 1 / 2) 0 = m + 1 := by
    unfold nCount nbhd
    have : (univ.filter fun k => dist (gX m 0) (gX m k) ≤ (m : ℝ) + 1 / 2)
        = univ.filter (fun k : Fin (2 * m + 2) => k.val ≤ m) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, gX, Fin.val_zero,
        Nat.cast_zero, Real.dist_eq, zero_sub, abs_neg, Nat.abs_cast]
      constructor
      · intro h; by_contra hc; push_neg at hc
        have : ((m + 1 : ℕ) : ℝ) ≤ (k.val : ℝ) := by exact_mod_cast hc
        push_cast at this; linarith
      · intro h; have : (k.val : ℝ) ≤ m := by exact_mod_cast h
        linarith
    rw [this]
    exact card_filter_le m (2 * m + 2) (by omega)
  have hM : mCount (gX m) (m + 1 / 2) 0 ⟨m + 1, by omega⟩ = m := by
    unfold mCount nbhd
    have : ((univ.filter fun k => dist (gX m 0) (gX m k) ≤ (m : ℝ) + 1 / 2) ∩
        (univ.filter fun k => dist (gX m ⟨m + 1, by omega⟩) (gX m k) ≤ (m : ℝ) + 1 / 2))
        = univ.filter (fun k : Fin (2 * m + 2) => 1 ≤ k.val ∧ k.val ≤ m) := by
      ext k
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, gX,
        Fin.val_zero, Nat.cast_zero, Real.dist_eq, zero_sub, abs_neg, Nat.abs_cast]
      push_cast
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [abs_le]
      constructor
      · rintro ⟨h1, h2, h3⟩
        constructor
        · by_contra hc; push_neg at hc
          have : k.val = 0 := by omega
          rw [this] at h3; push_cast at h3; linarith
        · by_contra hc; push_neg at hc
          have : ((m + 1 : ℕ) : ℝ) ≤ (k.val : ℝ) := by exact_mod_cast hc
          push_cast at this; linarith
      · rintro ⟨h1, h2⟩
        have e1 : (1 : ℝ) ≤ (k.val : ℝ) := by exact_mod_cast h1
        have e2 : (k.val : ℝ) ≤ m := by exact_mod_cast h2
        refine ⟨by linarith, by linarith, by linarith⟩
    rw [this]
    exact card_filter_Icc m (2 * m + 2) (by omega)
  refine ⟨?_, ?_⟩
  · simp only [gX, Fin.val_zero, Nat.cast_zero, Real.dist_eq, zero_sub, abs_neg]
    push_cast
    rw [abs_of_pos (by positivity)]
    linarith
  · rw [hN, hM]
    push_cast
    ring

/-! ### Non-vacuity -/

/-- **The corrected Theorem 1 bound is not vacuous.** In the configuration of
`zbias_counterexample` with proto-sites at `0` and `11/10` and `p = 1/2`, [Assumptions 1 and 2 hold,
the annulus lies within `δ = 1/2 = r/2`, and `E|θ̂ − θ̂*| ≤ 2^{γ+1}c·r^{−γ} = 4`](goal). -/
theorem witness_bias :
    PtSpillover zY 1 1 ∧ BoundedResponse zη zΔ Set.univ zY (1 / 2) 6 ∧ (∀ t ∈ zΔ, t ≤ 1 / 2) ∧
      (flDesign (Fin 2) (1 / 2) (by norm_num) (by norm_num)).E (fun ω =>
        |thetaHat ![0, 11 / 10] 1 (1 / 2) zη zΔ zY ω
          - thetaInf ![0, 11 / 10] 1 (1 / 2) zη zΔ zY ω|) ≤ 4 := by
  have hΔ : ∀ t ∈ zΔ, t ≤ 1 / 2 := fun t ht => ht.2
  refine ⟨ptSpillover_zY, boundedResponse_zY, hΔ, ?_⟩
  have h := abs_bias_le_rpow (ι := Fin 2) (r := 1) (γ := 1) (c := 1) (p := 1 / 2) (δ := 1 / 2)
    (X := ![0, 11 / 10]) (by norm_num) (by norm_num) (by norm_num) ptSpillover_zY
    boundedResponse_zY (fun _ => Set.mem_univ _) hΔ (by norm_num) (by norm_num) (by norm_num)
  simpa [Real.rpow_one] using h.trans (by norm_num [Real.rpow_one])

/-- **The unbiasedness of `θ̂*` for `θ₀` is not vacuous.** [With one proto-site uniform on `[0, 1]`,
`r = 1`, `p = 1/2`, Lebesgue `η`, `Δ = [0, 1]`, and the outcome `Yₓ(S) = 1{S ∩ B(x, 1/2) ≠ ∅}`,
`E θ̂* = θ₀`](goal). -/
theorem witness_unbiased :
    ∫ ω : ℝ, (flDesign (Fin 1) (1 / 2) (by norm_num) (by norm_num)).E
        (thetaInf (fun _ => ω) 1 (1 / 2) volume (Set.Icc 0 1) nearY)
          ∂(volume.restrict (Set.Icc (0 : ℝ) 1))
      = ∫ s, siteEffect volume (Set.Icc 0 1) nearY s ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  have hτ : siteEffect volume (Set.Icc 0 1) nearY
      = fun _ => siteEffect volume (Set.Icc 0 1) nearY 0 := by
    funext s
    have h1 := siteMean_translate (η := (volume : Measure ℝ)) (Δ := Set.Icc 0 1)
      measurableSet_Icc translationInvariant_nearY s {0}
    have h2 := siteMean_translate (η := (volume : Measure ℝ)) (Δ := Set.Icc 0 1)
      measurableSet_Icc translationInvariant_nearY s ∅
    simp only [Finset.map_singleton, addRightEmbedding_apply, zero_add, Finset.map_empty] at h1 h2
    unfold siteEffect
    rw [h1, h2]
  refine integral_E_thetaStar (ι := Fin 1) (by norm_num) (by norm_num) (by norm_num)
    (Xs := fun _ ω => ω) (fun _ => MeasurePreserving.id _) ?_
  rw [hτ]
  exact integrable_const _

/-- **Theorem 2, Step 1, repaired, is not vacuous.** On the line with the one-point cover `{0}`,
`h = 1`, and `γ = 1`, [the repaired Step 1 outcome satisfies Assumption 1 with
`c = 2^γ = 2`](goal), while the printed outcome does for no `c` (`stepY_not_spillover`). -/
theorem ptSpillover_stepYLocal_zero :
    PtSpillover (stepYLocal (fun _ : ℝ => (0 : ℝ)) 1 1) 2 1 :=
  stepYLocal_spillover _ (by norm_num) (by norm_num) (by norm_num)

/-- **Theorem 2, Step 1, repaired, is not vacuous.** On the line with `k = id`, [the Step 1
outcome with `h = 1`, `γ = 1` satisfies Assumption 1 with `c = 2^γ = 2`](goal). -/
theorem ptSpillover_stepY_id : PtSpillover (stepY (fun x : ℝ => x) 1 1) 2 1 :=
  stepY_spillover (by norm_num) (by norm_num) (fun x => by simp) (by norm_num)

end ExperimentLib.FaridaniLeungWitness

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.FaridaniLeungWitness

@[deprecated (since := "2026-12-13")] alias witness_step1 := ptSpillover_stepY_id

end ExperimentLib.FaridaniLeungWitness
