module

public import ExperimentLib.Papers.CaiZhangAiroldi.Setting
public import ExperimentLib.Statistics.DesignBased.CompleteRandomization

/-!
# Theorem 2: the direct-effect estimator under the independent-set design

Cai, Zhang, and Airoldi (2023), Section 3.3.1 and Appendix B. The auxiliary assignment `Z_A` is
fixed; half of the independent set `V_I` is treated by complete randomization; the estimator is
the difference in means (3) over `V_I`. Since `V_I` is independent, `ρ_I = Γ Z_A` is fixed, so the
estimator is a linear statistic of a completely randomized design.

Theorem 2 bounds the bias by `(2L/n_I) ‖Δ‖₁`, `Δ = Γ Z_A − ρ 1`, and the distance of the variance
from `S_I[Y(1, ρ) + Y(0, ρ)]/n_I`. Both hold for the average effect over `V_I`
(`tauBarI`). The paper's estimand is the average over all `n` units, and for it the bias bound
fails: conditional on the outcomes the two averages differ (`population_bias_counterexample`).

## Main definitions

* `tauHat`: the estimator (3) for independent units with fixed interference `r`.
* `tauBarI`: the average direct effect at `ρ` over the independent set.
* `sVar`: the sample variance with divisor `n_I − 1` (the paper's `S_I`).
* `glue`, `tauHatG`: the same estimator on a graph, with `Z_I` random and `Z_A` fixed.

## Main results

* `E_tauHat`, `Var_tauHat`: exact mean and variance of `tauHat`.
* `abs_E_tauHat_sub_tauBarI_le`, `abs_Var_tauHat_sub_le`: Theorem 2's two bounds.
* `direct_bias_le`, `direct_variance_le`: the same on a graph, with `Δ = Γ Z_A − ρ 1`.
* `population_bias_counterexample`: the bias bound fails for the all-units average.

## References

* [caizhangairoldi2023]
-/

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased Causalean.Experimentation.TwoStageInterference
open ExperimentLib.Statistics.DesignBased

namespace ExperimentLib.CaiZhangAiroldi

section Abstract

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- Equation (3): the [difference in means](goal)
`(2/n_I) ∑ Y_i(1, r_i) Z_i − (2/n_I) ∑ Y_i(0, r_i)(1 − Z_i)` over [the independent units](hyp:U),
with [outcomes `Y_i(z, ρ)`](hyp:Y) and [fixed interference `r_i`](hyp:r), under
[an assignment](hyp:z). -/
noncomputable def tauHat (Y : U → Bool → ℝ → ℝ) (r : U → ℝ) (z : U → Bool) : ℝ :=
  2 / (Fintype.card U : ℝ) * ∑ i, Y i true (r i) * treatInd (z i) -
    2 / (Fintype.card U : ℝ) * ∑ i, Y i false (r i) * (1 - treatInd (z i))

/-- The [average direct effect at interference level `ρ`](goal) over
[the independent units](hyp:U): `n_I⁻¹ ∑_i (Y_i(1, ρ) − Y_i(0, ρ))`. -/
noncomputable def tauBarI (Y : U → Bool → ℝ → ℝ) (ρ : ℝ) : ℝ :=
  (∑ i, (Y i true ρ - Y i false ρ)) / (Fintype.card U : ℝ)

/-- The [sample variance with divisor `n_I − 1`](goal) of [a vector](hyp:a) over the units; the
paper's `S_I`. -/
noncomputable def sVar (a : U → ℝ) : ℝ :=
  (∑ i, (a i - (∑ j, a j) / (Fintype.card U : ℝ)) ^ 2) / ((Fintype.card U : ℝ) - 1)

omit [DecidableEq U] in
/-- Half of the units, as a natural number, is at most all of them. -/
lemma half_le_card : Fintype.card U / 2 ≤ Fintype.card U := Nat.div_le_self _ _

omit [DecidableEq U] in
/-- With an even number of units, half of them, cast to `ℝ`, is `n_I / 2`. -/
lemma cast_half (heven : Even (Fintype.card U)) :
    ((Fintype.card U / 2 : ℕ) : ℝ) = (Fintype.card U : ℝ) / 2 := by
  rw [Nat.cast_div (even_iff_two_dvd.mp heven) (by norm_num)]
  norm_num

lemma E_treatInd (heven : Even (Fintype.card U)) (hN : 2 ≤ Fintype.card U) (i : U) :
    (crdOn (Fintype.card U / 2) half_le_card).E (fun z => treatInd (z i)) = 1 / 2 := by
  have h := crdOn_prob (Fintype.card U / 2) half_le_card i
  have hN' : (Fintype.card U : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ Fintype.card U := by exact_mod_cast hN
    linarith
  rw [cast_half heven] at h
  simp only [treatInd]
  rw [h]
  field_simp

/-- **Mean of the estimator.** Under [complete randomization of half of an even number
`n_I ≥ 2` of independent units](hyp:heven,hN), [`E τ̂ = n_I⁻¹ ∑_i (Y_i(1, r_i) − Y_i(0, r_i))`
](goal). -/
theorem E_tauHat (heven : Even (Fintype.card U)) (hN : 2 ≤ Fintype.card U)
    (Y : U → Bool → ℝ → ℝ) (r : U → ℝ) :
    (crdOn (Fintype.card U / 2) half_le_card).E (tauHat Y r) =
      (∑ i, (Y i true (r i) - Y i false (r i))) / (Fintype.card U : ℝ) := by
  set D := crdOn (Fintype.card U / 2) (half_le_card (U := U))
  have hN' : (Fintype.card U : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ Fintype.card U := by exact_mod_cast hN
    linarith
  have h1 : D.E (fun z => ∑ i, Y i true (r i) * treatInd (z i)) =
      ∑ i, Y i true (r i) * (1 / 2) := by
    rw [FiniteDesign.E_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [FiniteDesign.E_const_mul, E_treatInd heven hN]
  have h0 : D.E (fun z => ∑ i, Y i false (r i) * (1 - treatInd (z i))) =
      ∑ i, Y i false (r i) * (1 / 2) := by
    rw [FiniteDesign.E_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [FiniteDesign.E_const_mul, FiniteDesign.E_sub, FiniteDesign.E_const,
      E_treatInd heven hN]
    norm_num
  unfold tauHat
  rw [FiniteDesign.E_sub, FiniteDesign.E_const_mul, FiniteDesign.E_const_mul, h1, h0,
    ← sum_mul, ← sum_mul, sum_sub_distrib]
  field_simp

/-- **Variance of the estimator.** Under [complete randomization of half of an even number
`n_I ≥ 2` of independent units](hyp:heven,hN),
[`Var τ̂ = S_I[Y(1, r) + Y(0, r)] / n_I`](goal). -/
theorem Var_tauHat (heven : Even (Fintype.card U)) (hN : 2 ≤ Fintype.card U)
    (Y : U → Bool → ℝ → ℝ) (r : U → ℝ) :
    (crdOn (Fintype.card U / 2) half_le_card).Var (tauHat Y r) =
      sVar (fun i => Y i true (r i) + Y i false (r i)) / (Fintype.card U : ℝ) := by
  set D := crdOn (Fintype.card U / 2) (half_le_card (U := U))
  have hn2 : (2 : ℝ) ≤ (Fintype.card U : ℝ) := by exact_mod_cast hN
  set n : ℝ := (Fintype.card U : ℝ) with hn
  have hn0 : n ≠ 0 := by linarith
  have hn1 : n - 1 ≠ 0 := by linarith
  set a : U → ℝ := fun i => Y i true (r i) + Y i false (r i)
  set c : U → ℝ := fun i => 2 / n * a i
  set C : ℝ := 2 / n * ∑ i, Y i false (r i)
  have hlin : ∀ z, tauHat Y r z =
      (∑ j, c j * (if z j = true then (1 : ℝ) else 0)) - C := by
    intro z
    unfold tauHat
    simp only [c, a, C, treatInd, ← hn, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  have hshift : D.Var (tauHat Y r) =
      D.Var (fun z => ∑ j, c j * (if z j = true then (1 : ℝ) else 0)) := by
    unfold FiniteDesign.Var
    have hE : D.E (tauHat Y r) =
        D.E (fun z => ∑ j, c j * (if z j = true then (1 : ℝ) else 0)) - C := by
      rw [FiniteDesign.E_congr _ hlin, FiniteDesign.E_sub, FiniteDesign.E_const]
    rw [hE]
    refine FiniteDesign.E_congr _ fun z => ?_
    rw [hlin z]
    ring
  rw [hshift, Var_crdOn_linear _ half_le_card hN c, cast_half heven, ← hn]
  have hcbar : ∀ u, c u - n⁻¹ * ∑ j, c j = 2 / n * (a u - (∑ j, a j) / n) := by
    intro u
    simp only [c, ← mul_sum]
    field_simp
  simp only [hcbar, mul_pow, ← mul_sum]
  unfold sVar
  rw [← hn]
  field_simp
  ring

/-- The bias term of the direct-effect estimator: `|E τ̂ − τ̄_I(ρ)| ≤ (2L/n_I) ∑_i |r_i − ρ|`
for outcomes that are `L`-Lipschitz in the interference on `[0, 1]`. -/
theorem abs_E_tauHat_sub_tauBarI_le (heven : Even (Fintype.card U)) (hN : 2 ≤ Fintype.card U)
    (Y : U → Bool → ℝ → ℝ) (r : U → ℝ) {L : ℝ}
    (hLip : ∀ i b x y, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
      |Y i b x - Y i b y| ≤ L * |x - y|)
    (hr : ∀ i, r i ∈ Set.Icc (0 : ℝ) 1) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    |(crdOn (Fintype.card U / 2) half_le_card).E (tauHat Y r) - tauBarI Y ρ| ≤
      2 * L / (Fintype.card U : ℝ) * ∑ i, |r i - ρ| := by
  have hn : (0 : ℝ) < Fintype.card U := by
    have : (2 : ℝ) ≤ Fintype.card U := by exact_mod_cast hN
    linarith
  rw [E_tauHat heven hN, tauBarI, ← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos hn,
    div_le_iff₀ hn]
  calc |∑ i, (Y i true (r i) - Y i false (r i) - (Y i true ρ - Y i false ρ))|
      ≤ ∑ i, |Y i true (r i) - Y i false (r i) - (Y i true ρ - Y i false ρ)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, 2 * L * |r i - ρ| := by
        refine sum_le_sum fun i _ => ?_
        have h1 := hLip i true (r i) ρ (hr i) hρ
        have h0 := hLip i false (r i) ρ (hr i) hρ
        calc |Y i true (r i) - Y i false (r i) - (Y i true ρ - Y i false ρ)|
            = |(Y i true (r i) - Y i true ρ) - (Y i false (r i) - Y i false ρ)| := by ring_nf
          _ ≤ |Y i true (r i) - Y i true ρ| + |Y i false (r i) - Y i false ρ| := abs_sub _ _
          _ ≤ 2 * L * |r i - ρ| := by linarith
    _ = (2 * L / (Fintype.card U : ℝ) * ∑ i, |r i - ρ|) * (Fintype.card U : ℝ) := by
        rw [← mul_sum]
        field_simp

omit [DecidableEq U] in
/-- A perturbation bound for the sum of squared deviations: if
[`|b_i − b̄| ≤ M` for every unit](hyp:hM), then [`|∑(a − ā)² − ∑(b − b̄)²| ≤
2M ∑|a − b| + (∑|a − b|)²`](goal). -/
theorem abs_sum_sq_dev_sub_le (a b : U → ℝ) {M : ℝ}
    (hM : ∀ i, |b i - (∑ j, b j) / (Fintype.card U : ℝ)| ≤ M) :
    |∑ i, (a i - (∑ j, a j) / (Fintype.card U : ℝ)) ^ 2 -
        ∑ i, (b i - (∑ j, b j) / (Fintype.card U : ℝ)) ^ 2| ≤
      2 * M * ∑ i, |a i - b i| + (∑ i, |a i - b i|) ^ 2 := by
  rcases (Fintype.card U).eq_zero_or_pos with h0 | hpos
  · have : IsEmpty U := Fintype.card_eq_zero_iff.mp h0
    simp
  have hn : (0 : ℝ) < (Fintype.card U : ℝ) := by exact_mod_cast hpos
  set n : ℝ := (Fintype.card U : ℝ)
  set d : U → ℝ := fun i => a i - b i
  set bb : ℝ := (∑ j, b j) / n
  set dd : ℝ := (∑ j, d j) / n
  -- `∑(a − ā)² − ∑(b − b̄)² = ∑ d² + 2 ∑ d (b − b̄) − n d̄²`.
  have hsa : (∑ j, a j) / n = bb + dd := by
    simp only [bb, dd, d, sum_sub_distrib]
    field_simp
    ring
  have hkey : ∑ i, (a i - (∑ j, a j) / n) ^ 2 - ∑ i, (b i - bb) ^ 2 =
      ∑ i, d i ^ 2 + 2 * ∑ i, d i * (b i - bb) - n * dd ^ 2 := by
    rw [hsa]
    have hsd : ∑ i, d i = n * dd := by simp only [dd]; field_simp
    have hsb : ∑ i, (b i - bb) = 0 := by
      simp only [bb, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
      field_simp
      ring
    have hexp : ∀ i, (a i - (bb + dd)) ^ 2 - (b i - bb) ^ 2 =
        d i ^ 2 + 2 * (d i * (b i - bb)) - 2 * dd * d i - 2 * dd * (b i - bb) + dd ^ 2 := by
      intro i
      simp only [d]
      ring
    rw [← sum_sub_distrib, sum_congr rfl fun i _ => hexp i]
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, hsd, hsb, sum_const,
      card_univ, nsmul_eq_mul]
    ring
  have hcs : n * dd ^ 2 ≤ ∑ i, d i ^ 2 := by
    have hsd : ∑ i, d i = n * dd := by simp only [dd]; field_simp
    have hexp2 : ∑ i, (d i - dd) ^ 2 = ∑ i, d i ^ 2 - n * dd ^ 2 := by
      have : ∀ i, (d i - dd) ^ 2 = d i ^ 2 - 2 * dd * d i + dd ^ 2 := fun i => by ring
      simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, hsd, sum_const, card_univ,
        nsmul_eq_mul]
      ring
    have := sum_nonneg fun i (_ : i ∈ univ) => sq_nonneg (d i - dd)
    linarith
  have hcross : |∑ i, d i * (b i - bb)| ≤ M * ∑ i, |d i| := by
    calc |∑ i, d i * (b i - bb)| ≤ ∑ i, |d i * (b i - bb)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, |d i| * M := by
          refine sum_le_sum fun i _ => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hM i) (abs_nonneg _)
      _ = M * ∑ i, |d i| := by rw [mul_sum]; exact sum_congr rfl fun i _ => mul_comm _ _
  have hsq : ∑ i, d i ^ 2 ≤ (∑ i, |d i|) ^ 2 := by
    calc ∑ i, d i ^ 2 = ∑ i, |d i| ^ 2 := sum_congr rfl fun i _ => (sq_abs _).symm
      _ ≤ (∑ i, |d i|) ^ 2 := sum_sq_le_sq_sum_of_nonneg fun i _ => abs_nonneg _
  have hsq0 : 0 ≤ ∑ i, d i ^ 2 - n * dd ^ 2 := by linarith
  rw [hkey, abs_le]
  constructor
  · have := (abs_le.mp hcross).1
    nlinarith
  · have := (abs_le.mp hcross).2
    have hdd : 0 ≤ n * dd ^ 2 := by positivity
    nlinarith

/-- The variance term of Theorem 2: with `Δ_i = r_i − ρ`,
`|Var τ̂ − S_I[Y(1, ρ) + Y(0, ρ)]/n_I| ≤ 4/(n_I(n_I − 1)) (L M ‖Δ‖₁ + L² ‖Δ‖₁²)` for outcomes
that are `L`-Lipschitz in the interference, where `M` bounds the deviations
`|Y_i(1, ρ) + Y_i(0, ρ) − Ȳ(1, ρ) − Ȳ(0, ρ)|` (the paper's `Y_max`). -/
theorem abs_Var_tauHat_sub_le (heven : Even (Fintype.card U)) (hN : 2 ≤ Fintype.card U)
    (Y : U → Bool → ℝ → ℝ) (r : U → ℝ) {L : ℝ}
    (hLip : ∀ i b x y, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
      |Y i b x - Y i b y| ≤ L * |x - y|)
    (hr : ∀ i, r i ∈ Set.Icc (0 : ℝ) 1) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) {M : ℝ}
    (hM : ∀ i, |Y i true ρ + Y i false ρ -
      (∑ j, (Y j true ρ + Y j false ρ)) / (Fintype.card U : ℝ)| ≤ M) :
    |(crdOn (Fintype.card U / 2) half_le_card).Var (tauHat Y r) -
        sVar (fun i => Y i true ρ + Y i false ρ) / (Fintype.card U : ℝ)| ≤
      4 / ((Fintype.card U : ℝ) * ((Fintype.card U : ℝ) - 1)) *
        (L * M * ∑ i, |r i - ρ| + L ^ 2 * (∑ i, |r i - ρ|) ^ 2) := by
  have hn2 : (2 : ℝ) ≤ (Fintype.card U : ℝ) := by exact_mod_cast hN
  set n : ℝ := (Fintype.card U : ℝ) with hn
  have hpos : 0 < n * (n - 1) := by nlinarith
  set D : ℝ := ∑ i, |r i - ρ| with hD
  set a : U → ℝ := fun i => Y i true (r i) + Y i false (r i)
  set b : U → ℝ := fun i => Y i true ρ + Y i false ρ
  have hab : ∀ i, |a i - b i| ≤ 2 * L * |r i - ρ| := by
    intro i
    have h1 := hLip i true (r i) ρ (hr i) hρ
    have h0 := hLip i false (r i) ρ (hr i) hρ
    calc |a i - b i| = |(Y i true (r i) - Y i true ρ) + (Y i false (r i) - Y i false ρ)| := by
          simp only [a, b]; ring_nf
      _ ≤ |Y i true (r i) - Y i true ρ| + |Y i false (r i) - Y i false ρ| := abs_add_le _ _
      _ ≤ 2 * L * |r i - ρ| := by linarith
  have hsum : ∑ i, |a i - b i| ≤ 2 * L * D := by
    rw [hD, mul_sum]; exact sum_le_sum fun i _ => hab i
  have hM0 : 0 ≤ M := by
    have : Nonempty U := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨i⟩ := this
    exact (abs_nonneg _).trans (hM i)
  have hdiff := abs_sum_sq_dev_sub_le a b hM
  rw [Var_tauHat heven hN, ← hn]
  unfold sVar
  rw [← hn]
  have hrw : (∑ i, (a i - (∑ j, a j) / n) ^ 2) / (n - 1) / n -
      (∑ i, (b i - (∑ j, b j) / n) ^ 2) / (n - 1) / n =
      (∑ i, (a i - (∑ j, a j) / n) ^ 2 - ∑ i, (b i - (∑ j, b j) / n) ^ 2) / (n * (n - 1)) := by
    rw [div_div, div_div, ← sub_div, mul_comm (n - 1) n]
  rw [hrw, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  have hD0 : 0 ≤ ∑ i, |a i - b i| := sum_nonneg fun i _ => abs_nonneg _
  have hsq : (∑ i, |a i - b i|) ^ 2 ≤ (2 * L * D) ^ 2 :=
    pow_le_pow_left₀ hD0 hsum 2
  have h4 : 4 / (n * (n - 1)) * (L * M * D + L ^ 2 * D ^ 2) *
      (n * (n - 1)) = 2 * M * (2 * L * D) + (2 * L * D) ^ 2 := by
    have hn0 : n ≠ 0 := by linarith
    have hn1 : n - 1 ≠ 0 := by linarith
    field_simp
    ring
  rw [h4]
  nlinarith [mul_le_mul_of_nonneg_left hsum (by linarith : (0 : ℝ) ≤ 2 * M)]

end Abstract

/-! ### On a graph: `Z_I` random, `Z_A` fixed -/

section Graph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The [full assignment](goal) that gives [the independent units](hyp:VI) the treatments
[`Z_I`](hyp:zI) and every other unit its treatment in [`Z_A`](hyp:zA). -/
def glue (VI : Finset V) (zI : VI → Bool) (zA : V → Bool) : V → Bool :=
  fun v => if h : v ∈ VI then zI ⟨v, h⟩ else zA v

/-- Equation (3) on [a graph](hyp:G): the [difference in means over the independent set
`V_I`](goal) of the observed outcomes `Y_i(Z_i, ρ_i)` (Assumption 1), [the auxiliary assignment
fixed](hyp:zA) and [the independent-set assignment](hyp:zI) the argument. -/
noncomputable def tauHatG (G : Graph V) (VI : Finset V) (zA : V → Bool)
    (Y : V → Bool → ℝ → ℝ) (zI : VI → Bool) : ℝ :=
  2 / (VI.card : ℝ) * ∑ i : VI,
      Y i (glue VI zI zA i) (rho G (glue VI zI zA) i) * treatInd (zI i) -
    2 / (VI.card : ℝ) * ∑ i : VI,
      Y i (glue VI zI zA i) (rho G (glue VI zI zA) i) * (1 - treatInd (zI i))

/-- The deviation `Δ = Γ Z_A − ρ 1` of the interference of the independent units from the target
`ρ`. -/
noncomputable def delta (G : Graph V) (VI : Finset V) (zA : V → Bool) (ρ : ℝ) (i : V) : ℝ :=
  (∑ j ∈ univ.filter (· ∉ VI), gammaMat G VI i j * treatInd (zA j)) - ρ

lemma tauHatG_eq (G : Graph V) {VI : Finset V} (hI : IsIndep G VI) (zA : V → Bool)
    (Y : V → Bool → ℝ → ℝ) (zI : VI → Bool) :
    tauHatG G VI zA Y zI = tauHat (fun i : VI => Y i) (fun i : VI => rho G zA i) zI := by
  have hg : ∀ i : VI, glue VI zI zA i = zI i := by
    intro i; simp [glue, i.2]
  have hr : ∀ i : VI, rho G (glue VI zI zA) i = rho G zA i := by
    intro i
    exact rho_eq_of_eqOn_compl hI i.2 fun j hj => by simp [glue, hj]
  have hc : (Fintype.card VI : ℝ) = VI.card := by simp
  unfold tauHatG tauHat
  rw [hc]
  congr 2
  · refine sum_congr rfl fun i _ => ?_
    rw [hg, hr]
    cases zI i <;> simp [treatInd]
  · refine sum_congr rfl fun i _ => ?_
    rw [hg, hr]
    cases zI i <;> simp [treatInd]

lemma delta_eq (G : Graph V) {VI : Finset V} (hI : IsIndep G VI) (zA : V → Bool) (ρ : ℝ)
    {i : V} (hi : i ∈ VI) : delta G VI zA ρ i = rho G zA i - ρ := by
  rw [delta, rho_eq_sum_gammaMat hI hi]

/-- **Theorem 2, bias.** On [a graph](hyp:G) with [an independent set `V_I` of even size at
least 2](hyp:hI,heven,hN), [a fixed auxiliary assignment `Z_A`](hyp:zA) and
[potential outcomes `Y_i(z, ρ)` that are `L`-Lipschitz in `ρ`](hyp:hLip), complete
randomization of half of `V_I` gives
[`|E τ̂ − τ̄_I(ρ)| ≤ (2L/n_I) ‖Γ Z_A − ρ 1‖₁`](goal), where `τ̄_I(ρ)` is the average direct effect
over `V_I` at [the target `ρ ∈ [0, 1]`](hyp:hρ). -/
theorem direct_bias_le (G : Graph V) {VI : Finset V} (hI : IsIndep G VI)
    (heven : Even VI.card) (hN : 2 ≤ VI.card) (zA : V → Bool) (Y : V → Bool → ℝ → ℝ) {L : ℝ}
    (hLip : ∀ i b x y, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
      |Y i b x - Y i b y| ≤ L * |x - y|)
    {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    |(crdOn (Fintype.card VI / 2) half_le_card).E (tauHatG G VI zA Y) -
        (∑ i : VI, (Y i true ρ - Y i false ρ)) / (VI.card : ℝ)| ≤
      2 * L / (VI.card : ℝ) * ∑ i : VI, |delta G VI zA ρ i| := by
  have hc : Fintype.card VI = VI.card := by simp
  have h := abs_E_tauHat_sub_tauBarI_le (U := VI) (by rwa [hc]) (by rwa [hc])
    (fun i : VI => Y i) (fun i : VI => rho G zA i) (fun i b x y hx hy => hLip i b x y hx hy)
    (fun i => rho_mem_Icc G zA i) hρ
  rw [FiniteDesign.E_congr _ (tauHatG_eq G hI zA Y)]
  have hd : ∑ i : VI, |delta G VI zA ρ i| = ∑ i : VI, |rho G zA i - ρ| :=
    sum_congr rfl fun i _ => by rw [delta_eq G hI zA ρ i.2]
  have hcR : (Fintype.card VI : ℝ) = VI.card := by simp
  rw [hd]
  simpa only [tauBarI, hcR] using h

/-- **Theorem 2, variance.** In the setting of `direct_bias_le`, with [`M` bounding the deviations
`|Y_i(1, ρ) + Y_i(0, ρ) − Ȳ(1, ρ) − Ȳ(0, ρ)|` over `V_I`](hyp:hM),
[`|Var τ̂ − S_I[Y(1, ρ) + Y(0, ρ)]/n_I| ≤ 4/(n_I(n_I − 1)) (L M ‖Δ‖₁ + L² ‖Δ‖₁²)`](goal) with
`Δ = Γ Z_A − ρ 1`. -/
theorem direct_variance_le (G : Graph V) {VI : Finset V} (hI : IsIndep G VI)
    (heven : Even VI.card) (hN : 2 ≤ VI.card) (zA : V → Bool) (Y : V → Bool → ℝ → ℝ) {L : ℝ}
    (hLip : ∀ i b x y, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
      |Y i b x - Y i b y| ≤ L * |x - y|)
    {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) {M : ℝ}
    (hM : ∀ i : VI, |Y i true ρ + Y i false ρ -
      (∑ j : VI, (Y j true ρ + Y j false ρ)) / (VI.card : ℝ)| ≤ M) :
    |(crdOn (Fintype.card VI / 2) half_le_card).Var (tauHatG G VI zA Y) -
        sVar (fun i : VI => Y i true ρ + Y i false ρ) / (VI.card : ℝ)| ≤
      4 / ((VI.card : ℝ) * ((VI.card : ℝ) - 1)) *
        (L * M * ∑ i : VI, |delta G VI zA ρ i| +
          L ^ 2 * (∑ i : VI, |delta G VI zA ρ i|) ^ 2) := by
  have hc : Fintype.card VI = VI.card := by simp
  have hcR : (Fintype.card VI : ℝ) = VI.card := by simp
  have h := abs_Var_tauHat_sub_le (U := VI) (by rwa [hc]) (by rwa [hc])
    (fun i : VI => Y i) (fun i : VI => rho G zA i) (fun i b x y hx hy => hLip i b x y hx hy)
    (fun i => rho_mem_Icc G zA i) hρ (M := M) (by simpa only [hcR] using hM)
  have hV : (crdOn (Fintype.card VI / 2) half_le_card).Var (tauHatG G VI zA Y) =
      (crdOn (Fintype.card VI / 2) half_le_card).Var
        (tauHat (fun i : VI => Y i) (fun i : VI => rho G zA i)) :=
    FiniteDesign.Var_congr _ (tauHatG_eq G hI zA Y)
  have hd : ∀ i : VI, |delta G VI zA ρ i| = |rho G zA i - ρ| := fun i => by
    rw [delta_eq G hI zA ρ i.2]
  rw [hV]
  simp only [hd]
  simpa only [hcR] using h

end Graph

/-! ### The estimand over all units -/

/-- The path graph `0 - 1 - 2`. -/
def path3 : Graph (Fin 3) where
  N := fun i => if i = 1 then {0, 2} else {1}
  symm := by decide
  irrefl := by decide

/-- **Theorem 2's bias bound fails for the average over all units.** On the path `0 - 1 - 2`
with independent set `{0, 2}`, auxiliary unit `1` in control and target `ρ = 0`, the deviation
`Δ = Γ Z_A − ρ 1` is zero, so the printed bound is `0` for every `L`; outcomes constant in `ρ`
(Lipschitz for every `L ≥ 0`) with direct effect `0` at the independent units and `−1` at the
auxiliary unit give `E τ̂ − τ̄^{(d)}(0) = 1/3`, where `τ̄^{(d)}` averages over all three units. -/
theorem population_bias_counterexample :
    ∃ (VI : Finset (Fin 3)) (zA : Fin 3 → Bool) (Y : Fin 3 → Bool → ℝ → ℝ),
      IsIndep path3 VI ∧ VI.card = 2 ∧
      (∀ i b x y, |Y i b x - Y i b y| ≤ 0 * |x - y|) ∧
      (∀ i : VI, delta path3 VI zA 0 i = 0) ∧
      (crdOn (Fintype.card VI / 2) half_le_card).E (tauHatG path3 VI zA Y) -
          (∑ i : Fin 3, (Y i true 0 - Y i false 0)) / 3 = 1 / 3 := by
  refine ⟨{0, 2}, fun _ => false, fun i b _ => if i = 1 ∧ b = false then 1 else 0,
    by unfold IsIndep; decide, by decide, fun i b x y => by simp, ?_, ?_⟩
  · intro i
    have hI : IsIndep path3 {0, 2} := by unfold IsIndep; decide
    rw [delta_eq path3 hI _ 0 i.2, rho_eq_zero_of_aux_false hI i.2 (fun _ _ => rfl)]
    simp
  · have hI : IsIndep path3 {0, 2} := by unfold IsIndep; decide
    rw [FiniteDesign.E_congr _ (tauHatG_eq path3 hI _ _),
      E_tauHat (U := ({0, 2} : Finset (Fin 3))) (by decide) (by decide)]
    have h3 : ∀ i : ({0, 2} : Finset (Fin 3)), (i : Fin 3) ≠ 1 := by decide
    simp [h3]
    norm_num

end ExperimentLib.CaiZhangAiroldi
