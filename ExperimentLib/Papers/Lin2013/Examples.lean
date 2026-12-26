module

public import ExperimentLib.Papers.Lin2013.Limits

/-!
# Lin (2013): populations that satisfy Conditions 1-3

## Main definitions

* `lineS α β p`: a single covariate that alternates between `1` and `-1`, with `a = α z` and
  `b = β z`, and `⌊p n⌋` subjects in group `A`.

## Main results

* `conditions_of_bounded`: Conditions 1-3 for bounded populations with one covariate.
* `lineS_conditions`, `lineS_Qa`, `lineS_Qb`.

## References

* [lin2013]
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory
open ExperimentLib.Statistics.Regression ExperimentLib.Statistics.DesignBased
open scoped Matrix Topology Matrix.Norms.Elementwise

namespace ExperimentLib.Lin2013

/-- Conditions 1-3 hold for a bounded sequence of populations with one covariate whose first and
second moments converge, if the limiting variance of the covariate is not zero. -/
theorem conditions_of_bounded {S : Populations Unit} {p B mz mzz : ℝ}
    (ha : ∀ n i, |S.a n i| ≤ B) (hb : ∀ n i, |S.b n i| ≤ B) (hz : ∀ n i, |S.z n i ()| ≤ B)
    (h1 : Tendsto (fun n ↦ fpMean fun i ↦ S.z n i ()) atTop (𝓝 mz))
    (h2 : Tendsto (fun n ↦ fpMean fun i ↦ S.z n i () ^ 2) atTop (𝓝 mzz))
    (hv : mzz ≠ mz ^ 2)
    (h3 : ∃ l, Tendsto (fun n ↦ fpMean (S.a n)) atTop (𝓝 l))
    (h4 : ∃ l, Tendsto (fun n ↦ fpMean (S.b n)) atTop (𝓝 l))
    (h5 : ∃ l, Tendsto (fun n ↦ fpMean fun i ↦ S.a n i ^ 2) atTop (𝓝 l))
    (h6 : ∃ l, Tendsto (fun n ↦ fpMean fun i ↦ S.b n i ^ 2) atTop (𝓝 l))
    (h7 : ∃ l, Tendsto (fun n ↦ fpMean fun i ↦ S.a n i * S.b n i) atTop (𝓝 l))
    (h8 : ∃ l, Tendsto (fun n ↦ fpMean fun i ↦ S.a n i * S.z n i ()) atTop (𝓝 l))
    (h9 : ∃ l, Tendsto (fun n ↦ fpMean fun i ↦ S.b n i * S.z n i ()) atTop (𝓝 l))
    (hs : Tendsto (fun n ↦ (S.nA n : ℝ) / n) atTop (𝓝 p)) (hp0 : 0 < p) (hp1 : p < 1) :
    Conditions S p where
  fourth := by
    have key : ∀ n (q : Fin n → ℝ), (∀ i, |q i| ≤ B) → fpMean (fun i ↦ q i ^ 4) < B ^ 4 + 1 := by
      intro n q hq
      rcases isEmpty_or_nonempty (Fin n) with h | h
      · rw [fpMean_def, Finset.univ_eq_empty, Finset.sum_empty, zero_div]
        have : 0 ≤ B ^ 4 := by positivity
        linarith
      · refine lt_of_le_of_lt (fpMean_mono (r := fun _ ↦ B ^ 4) fun i ↦ ?_) ?_
        · calc q i ^ 4 = |q i| ^ 4 := (Even.pow_abs (by decide) _).symm
            _ ≤ B ^ 4 := by gcongr; exact hq i
        · rw [fpMean_const]; linarith
    exact ⟨B ^ 4 + 1, fun n ↦ ⟨key n _ (ha n), key n _ (hb n), fun _ ↦ key n _ (hz n)⟩⟩
  gram := by
    refine ⟨Matrix.of fun j k ↦ match j, k with
      | Sum.inl _, Sum.inl _ => 1
      | Sum.inl _, Sum.inr _ => mz
      | Sum.inr _, Sum.inl _ => mz
      | Sum.inr _, Sum.inr _ => mzz, ?_, ?_⟩
    · rw [← Matrix.det_submatrix_equiv_self (finSumFinEquiv.symm.trans
        (Equiv.sumCongr (Equiv.ofUnique (Fin 1) Unit) (Equiv.ofUnique (Fin 1) Unit)))]
      change IsUnit (Matrix.det (n := Fin 2) _)
      rw [Matrix.det_fin_two, isUnit_iff_ne_zero]
      change (1 : ℝ) * mzz - mz * mz ≠ 0
      intro h
      exact hv (by linarith)
    · refine tendsto_pi_nhds.2 fun j ↦ tendsto_pi_nhds.2 fun k ↦ ?_
      have h0 : ∀ n : ℕ, ((n : ℝ)⁻¹ • gramMatrix (zMatrix (S.z n))) j k =
          fpMean fun i ↦ zRow (S.z n) i j * zRow (S.z n) i k := fun n ↦ by
        simp [fpMean_def, gramMatrix_apply, div_eq_inv_mul, zMatrix]
      refine Tendsto.congr (fun n ↦ (h0 n).symm) ?_
      rcases j with j | j <;> rcases k with k | k
      · simp only [zRow, Sum.elim_inl, mul_one, Matrix.of_apply]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with n hn
        have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
        rw [fpMean_const]
      · simpa [zRow] using h1
      · simpa [zRow] using h1
      · simpa [zRow, sq] using h2
  moments := by
    refine ⟨h3, h4, h5, h6, h7, ?_, ?_⟩
    · obtain ⟨l, hl⟩ := h8
      exact ⟨fun _ ↦ l, tendsto_pi_nhds.2 fun _ ↦ hl⟩
    · obtain ⟨l, hl⟩ := h9
      exact ⟨fun _ ↦ l, tendsto_pi_nhds.2 fun _ ↦ hl⟩
  share := hs
  share_pos := hp0
  share_lt_one := hp1

/-- The sign that alternates between `1` and `-1`. -/
def altSign (n : ℕ) (i : Fin n) : ℝ := (-1) ^ (i : ℕ)

lemma altSign_sq (n : ℕ) (i : Fin n) : altSign n i ^ 2 = 1 := by
  rw [altSign, ← pow_mul, mul_comm, pow_mul]; norm_num

lemma abs_altSign (n : ℕ) (i : Fin n) : |altSign n i| = 1 := by
  rw [altSign, abs_pow, abs_neg, abs_one, one_pow]

lemma tendsto_mean_altSign : Tendsto (fun n ↦ fpMean (altSign n)) atTop (𝓝 0) := by
  refine squeeze_zero_norm (a := fun n : ℕ ↦ 1 / (n : ℝ)) (fun n ↦ ?_)
    tendsto_one_div_atTop_nhds_zero_nat
  have h : ∑ i, altSign n i = if Even n then 0 else 1 := by
    simp only [altSign]
    rw [Fin.sum_univ_eq_sum_range fun i ↦ (-1 : ℝ) ^ i, neg_one_geom_sum]
  rw [fpMean_def, h, Fintype.card_fin, Real.norm_eq_abs, abs_div, Nat.abs_cast]
  gcongr
  split_ifs <;> norm_num

lemma tendsto_mean_one : Tendsto (fun n ↦ fpMean fun _ : Fin n ↦ (1 : ℝ)) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [fpMean_const]

/-- One covariate that alternates between `1` and `-1`, with `a = α z` and `b = β z`. -/
noncomputable def lineS (α β p : ℝ) (hp : p ≤ 1) : Populations Unit where
  a n i := α * altSign n i
  b n i := β * altSign n i
  z n i _ := altSign n i
  nA n := ⌊p * n⌋₊
  nA_le n := by
    refine Nat.floor_le_of_le ?_
    have : (0 : ℝ) ≤ n := by positivity
    nlinarith

theorem lineS_conditions (α β : ℝ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Conditions (lineS α β p hp1.le) p := by
  have hm := tendsto_mean_altSign
  have hsq : ∀ c : ℝ, Tendsto (fun n ↦ fpMean fun i : Fin n ↦ c * altSign n i ^ 2) atTop
      (𝓝 (c * 1)) := fun c ↦ by
    simp only [altSign_sq, fpMean_const_mul]
    exact tendsto_mean_one.const_mul c
  refine conditions_of_bounded (B := max (max |α| |β|) 1) (mz := 0) (mzz := 1)
    (fun n i ↦ ?_) (fun n i ↦ ?_) (fun n i ↦ ?_) hm ?_ (by norm_num) ⟨α * 0, ?_⟩ ⟨β * 0, ?_⟩
    ⟨α ^ 2 * 1, ?_⟩ ⟨β ^ 2 * 1, ?_⟩ ⟨α * β * 1, ?_⟩ ⟨α * 1, ?_⟩ ⟨β * 1, ?_⟩ ?_ hp0 hp1
  · simp only [lineS, abs_mul, abs_altSign, mul_one]
    exact (le_max_left _ _).trans (le_max_left _ _)
  · simp only [lineS, abs_mul, abs_altSign, mul_one]
    exact (le_max_right _ _).trans (le_max_left _ _)
  · simp only [lineS, abs_altSign]
    exact le_max_right _ _
  · have h := hsq 1
    simp only [one_mul] at h
    exact h
  · simpa only [lineS, fpMean_const_mul] using hm.const_mul α
  · simpa only [lineS, fpMean_const_mul] using hm.const_mul β
  · refine (hsq (α ^ 2)).congr fun n ↦ ?_
    simp only [lineS, mul_pow]
  · refine (hsq (β ^ 2)).congr fun n ↦ ?_
    simp only [lineS, mul_pow]
  · refine (hsq (α * β)).congr fun n ↦ congrArg fpMean (funext fun i ↦ ?_)
    simp only [lineS]; ring
  · refine (hsq α).congr fun n ↦ congrArg fpMean (funext fun i ↦ ?_)
    simp only [lineS]; ring
  · refine (hsq β).congr fun n ↦ congrArg fpMean (funext fun i ↦ ?_)
    simp only [lineS]; ring
  · exact (tendsto_nat_floor_mul_div_atTop hp0.le).comp tendsto_natCast_atTop_atTop

lemma popSlope_smul_self {n : ℕ} (hn : 2 ≤ n) (c : ℝ) :
    popSlope (fun i (_ : Unit) ↦ altSign n i) (fun i ↦ c * altSign n i) = fun _ ↦ c := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hv : popCov (altSign n) (altSign n) ≠ 0 := by
    have h1 : fpMean (fun i ↦ altSign n i * altSign n i) = 1 := by
      simp only [← sq, altSign_sq, fpMean_const]
    have h : ∑ i, altSign n i = if Even n then 0 else 1 := by
      simp only [altSign]
      rw [Fin.sum_univ_eq_sum_range fun i ↦ (-1 : ℝ) ^ i, neg_one_geom_sum]
    rw [popCov_eq, h1, fpMean_def, h, Fintype.card_fin]
    split_ifs
    · norm_num
    · have : (1 : ℝ) / n * (1 / n) < 1 := by
        rw [div_mul_div_comm, one_mul, div_lt_one (by positivity)]
        nlinarith
      linarith
  have hc : popCov (altSign n) (fun i ↦ c * altSign n i) =
      c * popCov (altSign n) (altSign n) := by
    simp only [popCov, fpMean_const_mul]
    refine Eq.trans ?_ (fpMean_const_mul _ _)
    exact congrArg (fpMean (ι := Fin n)) (funext fun i ↦ by ring)
  let G : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ popCov (altSign n) (altSign n)
  have hu : IsUnit G.det := by
    rw [Matrix.det_unique]; exact isUnit_iff_ne_zero.2 hv
  have hm : (fun _ : Unit ↦ popCov (altSign n) fun i ↦ c * altSign n i) =
      G *ᵥ fun _ ↦ c := by
    ext j
    simp only [G, Matrix.mulVec, dotProduct, Finset.univ_unique, Finset.sum_singleton,
      Matrix.of_apply]
    rw [hc, mul_comm]
  rw [popSlope_eq]
  change G⁻¹ *ᵥ
    (fun _ : Unit ↦ popCov (altSign n) fun i ↦ c * altSign n i) = _
  rw [hm, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]

lemma lineS_Qa (α β : ℝ) {p : ℝ} (hp : p ≤ 1) : (lineS α β p hp).Qa = fun _ ↦ α :=
  (tendsto_const_nhds.congr' (by
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact (popSlope_smul_self hn α).symm)).limUnder_eq

lemma lineS_Qb (α β : ℝ) {p : ℝ} (hp : p ≤ 1) : (lineS α β p hp).Qb = fun _ ↦ β :=
  (tendsto_const_nhds.congr' (by
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact (popSlope_smul_self hn β).symm)).limUnder_eq

end ExperimentLib.Lin2013
