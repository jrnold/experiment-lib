module

public import ExperimentLib.Papers.Lin2013.Comparison

/-!
# Lin (2013): the sandwich variance estimators

Theorem 2 of Lin (arXiv:1208.2301): `n` times the sandwich variance estimators converge in
probability, and the limits are at least the asymptotic variances.

## Main results

* `Conditions.tendsto_vAdj`, `Conditions.tendsto_vInteract`: the limits in probability.
* `Conditions.sandwich_adj_sub`, `Conditions.sandwich_interact_sub`: the excess over the
  asymptotic variances.

## References

* [lin2013]
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory TauCeti
open ExperimentLib.Statistics.Regression ExperimentLib.Statistics.DesignBased
open scoped Matrix Topology Matrix.Norms.Elementwise

namespace ExperimentLib.Lin2013

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {S : Populations κ} {p : ℝ}

omit [DecidableEq κ] in
lemma fpMean_resid {ι : Type*} [Fintype ι] (x : ι → ℝ) (z : ι → κ → ℝ) (q : κ → ℝ) :
    fpMean (resid x z q) = 0 := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp [fpMean_def]
  have h1 : fpMean (fun i ↦ x i - z i ⬝ᵥ q) = fpMean x - zbar z ⬝ᵥ q := by
    rw [fpMean_sub]
    congr 1
    simp only [dotProduct, mul_comm (z _ _), mul_comm (zbar z _)]
    rw [fpMean_finset_sum]
    exact Finset.sum_congr rfl fun k _ ↦ fpMean_const_mul _ _
  have h2 : resid x z q = fun i ↦ (x i - z i ⬝ᵥ q) + -(fpMean x - zbar z ⬝ᵥ q) := by
    ext i; simp only [resid, sub_dotProduct]; ring
  rw [h2, fpMean_add, fpMean_const, h1]
  ring

omit [DecidableEq κ] in
/-- The variance of the prediction errors is their mean square. -/
lemma popVar_resid {ι : Type*} [Fintype ι] (x : ι → ℝ) (z : ι → κ → ℝ) (q : κ → ℝ) :
    popVar (resid x z q) = fpMean fun i ↦ resid x z q i ^ 2 := by
  simp only [popVar, popCov, fpMean_resid, sub_zero, sq]

omit [DecidableEq κ] in
/-- The mean squared residual about an intercept that converges to the limiting one. -/
lemma IsLimit.tendsto_sq_residual {l : LimitValues κ} (hl : IsLimit S l) (g : Bool) (q : κ → ℝ)
    {α : ℕ → ℝ} (hα : Tendsto α atTop (𝓝 (l.intercept g q))) :
    Tendsto (fun n ↦ fpMean fun i ↦ (S.y g n i - (α n + S.z n i ⬝ᵥ q)) ^ 2) atTop
      (𝓝 (limVar fun n ↦ resid (S.y g n) (S.z n) q)) := by
  have hmean : Tendsto (fun n ↦ fpMean fun i ↦ S.y g n i - S.z n i ⬝ᵥ q) atTop
      (𝓝 (l.intercept g q)) := by
    have h1 : Tendsto (fun n ↦ fpMean (S.y g n)) atTop (𝓝 (l.ybar g)) := by
      refine (hl.covariates.cross g (Sum.inl ())).congr_dist ?_ |>.trans ?_
      · simp [zRow]
      · simp [LimitValues.m]
    have h2 : Tendsto (fun n ↦ ∑ k, q k * zbar (S.z n) k) atTop (𝓝 (∑ k, q k * l.mu k)) :=
      tendsto_finsetSum _ fun k _ ↦ (hl.mean_z k).const_mul _
    have h3 : l.intercept g q = l.ybar g - ∑ k, q k * l.mu k := by
      simp only [LimitValues.intercept, dotProduct, mul_comm]
    rw [h3]
    refine (h1.sub h2).congr fun n ↦ ?_
    rw [fpMean_sub]
    congr 1
    simp only [dotProduct, mul_comm (S.z _ _ _)]
    rw [fpMean_finset_sum]
    exact Finset.sum_congr rfl fun k _ ↦ (fpMean_const_mul _ _).symm
  have hvar := hl.tendsto_limCov g g q q
  have hlim := hvar.add ((hmean.sub hα).pow 2)
  rw [sub_self, zero_pow two_ne_zero, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [popCov_resid, popCov_eq]
  set x : Fin n → ℝ := fun i ↦ S.y g n i - S.z n i ⬝ᵥ q with hx
  have h4 : ∀ i, (S.y g n i - (α n + S.z n i ⬝ᵥ q)) ^ 2 =
      (x i * x i + (-2 * α n) * x i) + α n ^ 2 := fun i ↦ by simp only [hx]; ring
  simp only [h4]
  rw [fpMean_add, fpMean_add, fpMean_const_mul, fpMean_const]
  ring

/-- The influence vector of the coefficient on `T`. -/
noncomputable def influence (D : Type*) (p : ℝ) : Fin 2 ⊕ D → ℝ :=
  Sum.elim ![-(1 / (1 - p)), 1 / p + 1 / (1 - p)] 0

/-- The influence of a unit of each group: `1 / p_A` or `-1 / (1 - p_A)`. -/
noncomputable def armInfluence (p : ℝ) (g : Bool) : ℝ := if g then 1 / p else -(1 / (1 - p))

omit [DecidableEq κ] in
lemma LimitValues.H_mulVec_unit (l : LimitValues κ) (c : ℝ) :
    l.H *ᵥ Sum.elim (fun _ ↦ c) 0 = Sum.elim (fun _ ↦ c) (c • l.mu) := by
  ext (j | j) <;>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, LimitValues.H, mul_comm]

lemma adjCoef_transpose_influence (g : Bool) :
    (adjCoef (κ := κ) g)ᵀ *ᵥ influence κ p = Sum.elim (fun _ ↦ armInfluence p g) 0 := by
  rw [adjCoef_transpose_mulVec]
  ext (j | j) <;> cases g <;> simp [influence, armInfluence]

lemma interactCoef_transpose_influence (t : κ → ℝ) (g : Bool) :
    (interactCoef t g)ᵀ *ᵥ influence (κ ⊕ κ) p = Sum.elim (fun _ ↦ armInfluence p g) 0 := by
  rw [interactCoef_transpose_mulVec]
  have h0 : (fun k : κ ↦ influence (κ ⊕ κ) p (Sum.inr (Sum.inr k))) = 0 := rfl
  rw [h0]
  ext (j | j) <;> cases g <;> simp [influence, armInfluence]

/-- **Theorem 2**, first limit: `n v̂_adj` converges in probability. -/
theorem Conditions.tendsto_vAdj (h : Conditions S p) :
    TendstoInProbability S.law (fun (n : ℕ) T ↦ (n : ℝ) * vAdj T (S.Y n T) (S.z n)) atTop
      (1 / p * limVar (fun n ↦ resid (S.a n) (S.z n) (S.Q p)) +
        1 / (1 - p) * limVar fun n ↦ resid (S.b n) (S.z n) (S.Q p)) := by
  obtain ⟨l, hl⟩ := h.exists_isLimit
  have hp := h.share_pos.ne'
  have hp1 : 1 - p ≠ 0 := by linarith [h.share_lt_one]
  have hlim := h.adjLimits hl (c := fun _ _ ↦ 1) (fun _ ↦ tendsto_const_nhds)
    (fun _ ↦ one_ne_zero) hl.balance_adj
  have hu : (∑ g, boolShare p g • (((1 : ℝ) • adjCoef g) * l.H * ((1 : ℝ) • adjCoef g)ᵀ)) *ᵥ
      influence κ p = Pi.single (Sum.inl 1) 1 := by
    rw [Fintype.sum_bool, Matrix.add_mulVec]
    simp only [one_smul, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
      adjCoef_transpose_influence, l.H_mulVec_unit, adjCoef_mulVec]
    ext (d | d)
    · fin_cases d <;> simp [boolShare, armInfluence, hp, hp1]
    · simp [boolShare, armInfluence]
      field_simp
      ring
  have hR : ∀ g, Tendsto (fun n ↦ fpMean fun i ↦ (1 * S.y g n i -
      factorRows (fun g _ ↦ (1 : ℝ) • adjCoef g) (fun n ↦ zRow (S.z n)) g n i ⬝ᵥ
        adjLimit l (S.Q p)) ^ 2) atTop (𝓝 (limVar fun n ↦ resid (S.y g n) (S.z n) (S.Q p))) :=
    fun g ↦ by
    refine (hl.tendsto_sq_residual g (S.Q p) (α := fun _ ↦ l.intercept g (S.Q p))
      tendsto_const_nhds).congr fun n ↦ ?_
    congr 1
    ext i
    rw [factorRows_dotProduct, one_smul, adjCoef_transpose_mulVec_adjLimit]
    simp [zRow, dotProduct, Fintype.sum_sum_type, mul_comm]
  have key := hlim.tendstoInProbability_hcCovMatrix h.armLLN eventually_card_pos hu
    (s := armInfluence p) (fun g n i ↦ by
      rw [factorRows_dotProduct, one_smul, adjCoef_transpose_influence]
      simp [zRow, dotProduct, Fintype.sum_sum_type]) hR
  have hval : ∑ g, boolShare p g * (armInfluence p g ^ 2 *
      limVar fun n ↦ resid (S.y g n) (S.z n) (S.Q p)) =
      1 / p * limVar (fun n ↦ resid (S.a n) (S.z n) (S.Q p)) +
        1 / (1 - p) * limVar fun n ↦ resid (S.b n) (S.z n) (S.Q p) := by
    simp only [Fintype.sum_bool, boolShare, armInfluence, Populations.y, ite_true,
      Bool.false_eq_true, ite_false]
    field_simp
  rw [hval] at key
  refine tendstoInProbability_congr key (.of_forall fun n T ↦ ?_)
  rw [armRows_adj S (fun _ _ ↦ 1), armResponse_scaled S (fun _ _ ↦ 1), scaledDesign_one,
    Fintype.card_fin]
  have : scaledOutcome (fun _ ↦ 1) T (S.Y n T) = S.Y n T := by ext i; simp [scaledOutcome]
  rw [this]
  rfl

/-- **Theorem 2**, second limit: `n v̂_interact` converges in probability. -/
theorem Conditions.tendsto_vInteract (h : Conditions S p) :
    TendstoInProbability S.law (fun (n : ℕ) T ↦ (n : ℝ) * vInteract T (S.Y n T) (S.z n)) atTop
      (1 / p * limVar (fun n ↦ resid (S.a n) (S.z n) S.Qa) +
        1 / (1 - p) * limVar fun n ↦ resid (S.b n) (S.z n) S.Qb) := by
  obtain ⟨l, hl⟩ := h.exists_isLimit
  have hp := h.share_pos.ne'
  have hp1 : 1 - p ≠ 0 := by linarith [h.share_lt_one]
  have hlim := h.interactLimits hl
  have hu : (∑ g, boolShare p g • (interactCoef l.mu g * l.H * (interactCoef l.mu g)ᵀ)) *ᵥ
      influence (κ ⊕ κ) p = Pi.single (Sum.inl 1) 1 := by
    rw [Fintype.sum_bool, Matrix.add_mulVec]
    simp only [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
      interactCoef_transpose_influence, l.H_mulVec_unit, interactCoef_mulVec]
    ext (d | d | d)
    · fin_cases d <;> simp [boolShare, armInfluence, hp, hp1]
    · simp [boolShare, armInfluence]
      field_simp
      ring
    · simp [boolShare, armInfluence, mul_comm]
  set q : Bool → κ → ℝ := fun g ↦ if g then S.Qa else S.Qb with hq
  have hR : ∀ g, Tendsto (fun n ↦ fpMean fun i ↦ (S.y g n i -
      factorRows (fun g n ↦ interactCoef (zbar (S.z n)) g) (fun n ↦ zRow (S.z n)) g n i ⬝ᵥ
        interactLimit l q) ^ 2) atTop (𝓝 (limVar fun n ↦ resid (S.y g n) (S.z n) (q g))) :=
    fun g ↦ by
    have hα : Tendsto (fun n ↦ interactLimit l q (Sum.inl 0) + if g then
        interactLimit l q (Sum.inl 1) - zbar (S.z n) ⬝ᵥ
          (fun k ↦ interactLimit l q (Sum.inr (Sum.inr k))) else 0) atTop
        (𝓝 (l.intercept g (q g))) := by
      have h1 : l.intercept g (q g) = interactLimit l q (Sum.inl 0) + if g then
          interactLimit l q (Sum.inl 1) - l.mu ⬝ᵥ
            (fun k ↦ interactLimit l q (Sum.inr (Sum.inr k))) else 0 := by
        have := congrFun (interactCoef_transpose_mulVec_interactLimit l q g) (Sum.inl ())
        rw [interactCoef_transpose_mulVec] at this
        exact this.symm
      rw [h1]
      cases g
      · exact tendsto_const_nhds
      · refine tendsto_const_nhds.add (tendsto_const_nhds.sub ?_)
        exact tendsto_finsetSum _ fun k _ ↦ (hl.mean_z k).mul_const _
    refine (hl.tendsto_sq_residual g (q g) hα).congr fun n ↦ ?_
    congr 1
    ext i
    rw [factorRows_dotProduct, interactCoef_transpose_mulVec]
    have h2 : ∀ k, interactLimit l q (Sum.inr (Sum.inl k)) +
        (if g then interactLimit l q (Sum.inr (Sum.inr k)) else 0) = q g k := fun k ↦ by
      cases g <;> simp [interactLimit]
    simp [zRow, dotProduct, Fintype.sum_sum_type, mul_comm, h2]
  have key := hlim.tendstoInProbability_hcCovMatrix h.armLLN eventually_card_pos hu
    (s := armInfluence p) (fun g n i ↦ by
      rw [factorRows_dotProduct, interactCoef_transpose_influence]
      simp [zRow, dotProduct, Fintype.sum_sum_type]) hR
  have hval : ∑ g, boolShare p g * (armInfluence p g ^ 2 *
      limVar fun n ↦ resid (S.y g n) (S.z n) (q g)) =
      1 / p * limVar (fun n ↦ resid (S.a n) (S.z n) S.Qa) +
        1 / (1 - p) * limVar fun n ↦ resid (S.b n) (S.z n) S.Qb := by
    simp only [Fintype.sum_bool, boolShare, armInfluence, Populations.y, hq, ite_true,
      Bool.false_eq_true, ite_false]
    field_simp
  rw [hval] at key
  refine tendstoInProbability_congr key (.of_forall fun n T ↦ ?_)
  simp only [armRows_interact, armResponse_y, Fintype.card_fin]
  rfl

/-- The excess of the sandwich limit over the asymptotic variance, for any slopes. -/
lemma Conditions.sandwich_sub (h : Conditions S p) (u v : κ → ℝ) :
    Tendsto (fun n ↦ fpMean fun i ↦
      ((S.a n i - S.b n i) - S.ATE n - (S.z n i - zbar (S.z n)) ⬝ᵥ (u - v)) ^ 2) atTop
      (𝓝 ((1 / p * limVar (fun n ↦ resid (S.a n) (S.z n) u) +
        1 / (1 - p) * limVar fun n ↦ resid (S.b n) (S.z n) v) - S.avar p u v)) := by
  obtain ⟨l, hl⟩ := h.exists_isLimit
  have hp := h.share_pos.ne'
  have hp1 : 1 - p ≠ 0 := by linarith [h.share_lt_one]
  have h1 := hl.tendsto_limCov true true u u
  have h2 := hl.tendsto_limCov false false v v
  have h3 := hl.tendsto_limCov true false u v
  have hlim := (h1.add h2).sub (h3.const_mul 2)
  have hval : (1 / p * limVar (fun n ↦ resid (S.a n) (S.z n) u) +
        1 / (1 - p) * limVar fun n ↦ resid (S.b n) (S.z n) v) - S.avar p u v =
      limCov (fun n ↦ resid (S.y true n) (S.z n) u) (fun n ↦ resid (S.y true n) (S.z n) u) +
        limCov (fun n ↦ resid (S.y false n) (S.z n) v) (fun n ↦ resid (S.y false n) (S.z n) v) -
        2 * limCov (fun n ↦ resid (S.y true n) (S.z n) u)
          fun n ↦ resid (S.y false n) (S.z n) v := by
    rw [Populations.avar]
    change (1 / p * limCov (fun n ↦ resid (S.y true n) (S.z n) u)
        (fun n ↦ resid (S.y true n) (S.z n) u) + 1 / (1 - p) *
        limCov (fun n ↦ resid (S.y false n) (S.z n) v) fun n ↦ resid (S.y false n) (S.z n) v) -
      ((1 - p) / p * limCov (fun n ↦ resid (S.y true n) (S.z n) u)
        (fun n ↦ resid (S.y true n) (S.z n) u) + p / (1 - p) *
        limCov (fun n ↦ resid (S.y false n) (S.z n) v) (fun n ↦ resid (S.y false n) (S.z n) v) +
        2 * limCov (fun n ↦ resid (S.y true n) (S.z n) u)
          fun n ↦ resid (S.y false n) (S.z n) v) = _
    field_simp
    ring
  rw [hval]
  refine hlim.congr fun n ↦ ?_
  rw [← popCov_sub_sub]
  simp only [popCov, fpMean_sub, fpMean_resid, sub_zero]
  congr 1
  ext i
  simp only [resid, Populations.y, Populations.ATE, ate, dotProduct_sub, ite_true,
    Bool.false_eq_true, ite_false]
  ring

/-- **Theorem 2**, the excess for `ATÊ_adj`: the limit of `n v̂_adj` exceeds the asymptotic variance
by `lim σ²_(a - b) = lim n⁻¹ ∑ ((a i - b i) - ATE)²`. -/
theorem Conditions.sandwich_adj_sub (h : Conditions S p) :
    (1 / p * limVar (fun n ↦ resid (S.a n) (S.z n) (S.Q p)) +
        1 / (1 - p) * limVar fun n ↦ resid (S.b n) (S.z n) (S.Q p)) -
      S.avar p (S.Q p) (S.Q p) = limVar (fun n i ↦ S.a n i - S.b n i) ∧
    Tendsto (fun n ↦ fpMean fun i ↦ ((S.a n i - S.b n i) - S.ATE n) ^ 2) atTop
      (𝓝 (limVar fun n i ↦ S.a n i - S.b n i)) := by
  have h1 := h.sandwich_sub (S.Q p) (S.Q p)
  simp only [sub_self, dotProduct_zero, sub_zero] at h1
  have h2 : (fun n ↦ popVar fun i ↦ S.a n i - S.b n i) =
      fun n ↦ fpMean fun i ↦ ((S.a n i - S.b n i) - S.ATE n) ^ 2 := by
    ext n
    simp only [popVar, popCov, fpMean_sub, Populations.ATE, ate, sq]
  have h3 := h1.limUnder_eq
  rw [← h2] at h3
  refine ⟨h3.symm, ?_⟩
  rw [limVar, h3]
  exact h1

/-- **Theorem 2**, the excess for `ATÊ_interact`: the limit of `n v̂_interact` exceeds the
asymptotic variance by `lim σ²_(a* - b*)`. -/
theorem Conditions.sandwich_interact_sub (h : Conditions S p) :
    (1 / p * limVar (fun n ↦ resid (S.a n) (S.z n) S.Qa) +
        1 / (1 - p) * limVar fun n ↦ resid (S.b n) (S.z n) S.Qb) - S.avar p S.Qa S.Qb =
      limVar (fun n i ↦ resid (S.a n) (S.z n) S.Qa i - resid (S.b n) (S.z n) S.Qb i) ∧
    Tendsto (fun n ↦ fpMean fun i ↦ ((S.a n i - S.b n i) - S.ATE n -
      (S.z n i - zbar (S.z n)) ⬝ᵥ (S.Qa - S.Qb)) ^ 2) atTop
      (𝓝 (limVar fun n i ↦ resid (S.a n) (S.z n) S.Qa i - resid (S.b n) (S.z n) S.Qb i)) := by
  have h1 := h.sandwich_sub S.Qa S.Qb
  have h2 : (fun n ↦ popVar fun i ↦ resid (S.a n) (S.z n) S.Qa i - resid (S.b n) (S.z n) S.Qb i) =
      fun n ↦ fpMean fun i ↦ ((S.a n i - S.b n i) - S.ATE n -
        (S.z n i - zbar (S.z n)) ⬝ᵥ (S.Qa - S.Qb)) ^ 2 := by
    ext n
    simp only [popVar, popCov, fpMean_sub, fpMean_resid, sub_zero]
    congr 1
    ext i
    simp only [resid, Populations.ATE, ate, dotProduct_sub]
    ring
  have h3 := h1.limUnder_eq
  rw [← h2] at h3
  refine ⟨h3.symm, ?_⟩
  rw [limVar, h3]
  exact h1

/-- **Theorem 2**, the inequalities: both sandwich limits are at least the asymptotic variance. -/
theorem Conditions.avar_le_sandwich (h : Conditions S p) :
    S.avar p (S.Q p) (S.Q p) ≤ 1 / p * limVar (fun n ↦ resid (S.a n) (S.z n) (S.Q p)) +
        1 / (1 - p) * limVar (fun n ↦ resid (S.b n) (S.z n) (S.Q p)) ∧
    S.avar p S.Qa S.Qb ≤ 1 / p * limVar (fun n ↦ resid (S.a n) (S.z n) S.Qa) +
        1 / (1 - p) * limVar fun n ↦ resid (S.b n) (S.z n) S.Qb := by
  have hnn : ∀ u v : κ → ℝ, 0 ≤ (1 / p * limVar (fun n ↦ resid (S.a n) (S.z n) u) +
      1 / (1 - p) * limVar fun n ↦ resid (S.b n) (S.z n) v) - S.avar p u v := fun u v ↦
    ge_of_tendsto' (h.sandwich_sub u v) fun n ↦ fpMean_nonneg fun i ↦ sq_nonneg _
  exact ⟨by linarith [hnn (S.Q p) (S.Q p)], by linarith [hnn S.Qa S.Qb]⟩

end ExperimentLib.Lin2013
