/-
The optimization programs (11), (14) and (15) of Lindon & Malek (arXiv:2011.03567v2).

* `closedConfSet`, `confSet_constraint_iff`, `sSup_closedConfSet_eq_jUpper`: the feasible set of
  program (11) is `C_n(u)` with `<` relaxed to `≤`; when `C_n(u)` is nonempty, maximizing `θᵢ` over
  it gives `j⁺_{n,i}(u)` exactly (the strict and relaxed sets have the same supremum, by the AM–GM
  step of `prod_rpow_le_prod_add`). `sInf_closedConfSet_eq_jLower` is the minimization for
  `j⁻_{n,i}(u)`, and `convex_closedConfSet` the convexity of the feasible set.
* `contrastLogLikelihood`, `contrastSet_constraint_iff`: the constraint of program (14) is
  `u · B(α+S)/B(α) ≤ σ_ρ(δ)^S`, again `K_n(u)` with `≤` for `<`.
* `sSup_closedContrastSet_eq_lUpper`, `sInf_closedContrastSet_eq_lLower`: when `K_n(u)` is nonempty,
  the values of program (14) and its minimization are `l⁺_{n,a}(u)` and `l⁻_{n,a}(u)`.
  `convex_closedContrastSet`: the feasible set is convex.
* `bayesFactor_softmaxρ_le_iff`, `exists_feasible_q_ge`, `sInf_feasible_q_eq`: for `q > 0` the
  constraint of program (15) holds iff `q ≥ O_n(σ_ρ(δ))`. So "max q" is unbounded, and the intended
  program is "min q", whose value is `inf_{δ ∈ H} O_n(σ_ρ(δ))`.
* `pComp`, `pComp_valid`: the p-value `1 / max(1, min q)` is valid for the composite null `H`.
-/
module

public import ExperimentLib.Papers.LindonMalek.Bernoulli

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Real Filter Topology
open scoped ENNReal

namespace ExperimentLib
namespace LindonMalek

variable {ι : Type*} [Fintype ι]

/-! ### Program (11) -/

/-- The feasible set of program (11): `C_n(u)` with the strict inequality relaxed. -/
def closedConfSet (α : ι → ℝ) (u : ℝ) (s : ι → ℕ) : Set (ι → ℝ) :=
  {θ | (∀ j, 0 ≤ θ j) ∧ ∑ j, θ j = 1 ∧ u * dirRatio α s ≤ ∏ j, θ j ^ s j}

lemma confSet_subset_closed (α : ι → ℝ) (u : ℝ) (s : ι → ℕ) :
    confSet α u s ⊆ closedConfSet α u s := fun _ ⟨h0, h1, h2⟩ => ⟨h0, h1, h2.le⟩

lemma sum_log_eq_log_prod {s : ι → ℕ} {θ : ι → ℝ} (hθ : 0 < ∏ j, θ j ^ s j) :
    ∑ i, (s i : ℝ) * log (θ i) = log (∏ j, θ j ^ s j) := by
  have hne : ∀ j ∈ (univ : Finset ι), θ j ^ s j ≠ 0 := fun j hj h0 =>
    hθ.ne' (Finset.prod_eq_zero hj h0)
  rw [log_prod hne]
  simp_rw [log_pow]

/-- **Eq. (11), constraint.** Off the boundary `θ^S = 0`, the log constraint
`log B(α+S) − log B(α) + log u ≤ ∑ Sᵢ log θᵢ` of program (11) is `u · B(α+S)/B(α) ≤ θ^S`. -/
theorem confSet_constraint_iff [Nonempty ι] {α : ι → ℝ} (hα : ∀ i, 0 < α i) {u : ℝ} (hu : 0 < u)
    {s : ι → ℕ} {θ : ι → ℝ} (hθ : 0 < ∏ j, θ j ^ s j) :
    log (dirRatio α s) + log u ≤ ∑ i, (s i : ℝ) * log (θ i) ↔
      u * dirRatio α s ≤ ∏ j, θ j ^ s j := by
  rw [sum_log_eq_log_prod hθ, ← log_mul (dirRatio_pos hα s).ne' hu.ne', mul_comm,
    log_le_log_iff (mul_pos hu (dirRatio_pos hα s)) hθ]

lemma bddAbove_closedConfSet (α : ι → ℝ) (u : ℝ) (s : ι → ℕ) (i : ι) :
    BddAbove ((fun θ : ι → ℝ => θ i) '' closedConfSet α u s) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨θ, ⟨h0, h1, -⟩, rfl⟩
  exact (single_le_sum (fun j _ => h0 j) (mem_univ i)).trans h1.le

/-- Points on the segment from a point of the relaxed set to a point of `C_n(u)` lie in
`C_n(u)`, except the first endpoint. -/
lemma segment_mem_confSet [Nonempty ι] {α : ι → ℝ} (hα : ∀ i, 0 < α i) {u : ℝ} (hu : 0 < u)
    {s : ι → ℕ} {θ θ₁ : ι → ℝ} (hθ : θ ∈ closedConfSet α u s) (h₁ : θ₁ ∈ confSet α u s)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) : (1 - t) • θ + t • θ₁ ∈ confSet α u s := by
  obtain ⟨h0, h1, h2⟩ := hθ
  obtain ⟨h0', h1', h2'⟩ := h₁
  have hc : 0 < u * dirRatio α s := mul_pos hu (dirRatio_pos hα s)
  have ht' : 0 ≤ 1 - t := by linarith
  refine ⟨fun j => ?_, ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ht' (h0 j)) (mul_nonneg ht0.le (h0' j))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, h1, h1',
      mul_one, sub_add_cancel]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hP : 0 ≤ ∏ j, θ j ^ s j := prod_nonneg fun j _ => pow_nonneg (h0 j) _
    have hP' : 0 ≤ ∏ j, θ₁ j ^ s j := prod_nonneg fun j _ => pow_nonneg (h0' j) _
    calc u * dirRatio α s
        = (u * dirRatio α s) ^ (1 - t) * (u * dirRatio α s) ^ t := by
          rw [← Real.rpow_add hc, sub_add_cancel, Real.rpow_one]
      _ < (u * dirRatio α s) ^ (1 - t) * (∏ j, θ₁ j ^ s j) ^ t :=
          mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hc.le h2' ht0) (Real.rpow_pos_of_pos hc _)
      _ ≤ (∏ j, θ j ^ s j) ^ (1 - t) * (∏ j, θ₁ j ^ s j) ^ t :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hc.le h2 ht') (Real.rpow_nonneg hP' _)
      _ ≤ ∏ j, ((1 - t) * θ j + t * θ₁ j) ^ s j :=
          prod_rpow_le_prod_add h0 h0' ht' ht0.le (sub_add_cancel 1 t) s

/-- **Eq. (11).** If `C_n(u)` is nonempty, the value of program (11) (maximize `θᵢ` over the
relaxed set `u · B(α+S)/B(α) ≤ θ^S`) is `j⁺_{n,i}(u) = sup {θᵢ : θ ∈ C_n(u)}`. -/
theorem sSup_closedConfSet_eq_jUpper [Nonempty ι] {α : ι → ℝ} (hα : ∀ i, 0 < α i) {u : ℝ}
    (hu : 0 < u)
    {s : ι → ℕ} {θ₁ : ι → ℝ} (h₁ : θ₁ ∈ confSet α u s) (i : ι) :
    sSup ((fun θ : ι → ℝ => θ i) '' closedConfSet α u s) = jUpper α u s i := by
  refine le_antisymm (csSup_le ⟨θ₁ i, θ₁, confSet_subset_closed α u s h₁, rfl⟩ ?_)
    (csSup_le_csSup (bddAbove_closedConfSet α u s i) ⟨θ₁ i, θ₁, h₁, rfl⟩
      (Set.image_mono (confSet_subset_closed α u s)))
  rintro _ ⟨θ, hθ, rfl⟩
  have hlim : Tendsto (fun t : ℝ => (1 - t) * θ i + t * θ₁ i) (𝓝[>] 0) (𝓝 (θ i)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    have hc : Continuous fun t : ℝ => (1 - t) * θ i + t * θ₁ i := by fun_prop
    simpa using hc.tendsto 0
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
  have hmem := segment_mem_confSet hα hu hθ h₁ ht.1 ht.2
  have := le_csSup (bddAbove_confSet α u s i) ⟨_, hmem, rfl⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
  exact this

/-- The feasible set of program (11) is convex, and its objective is linear. -/
theorem convex_closedConfSet [Nonempty ι] {α : ι → ℝ} (hα : ∀ i, 0 < α i) {u : ℝ} (hu : 0 < u)
    (s : ι → ℕ) : Convex ℝ (closedConfSet α u s) := by
  refine convex_iff_forall_pos.2 fun θ hθ θ' hθ' a b ha hb hab => ?_
  obtain ⟨h0, h1, h2⟩ := hθ
  obtain ⟨h0', h1', h2'⟩ := hθ'
  have hc : 0 < u * dirRatio α s := mul_pos hu (dirRatio_pos hα s)
  refine ⟨fun j => ?_, ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha.le (h0 j)) (mul_nonneg hb.le (h0' j))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, h1, h1',
      mul_one, hab]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc u * dirRatio α s = (u * dirRatio α s) ^ a * (u * dirRatio α s) ^ b := by
          rw [← Real.rpow_add hc, hab, Real.rpow_one]
      _ ≤ (∏ j, θ j ^ s j) ^ a * (∏ j, θ' j ^ s j) ^ b :=
          mul_le_mul (Real.rpow_le_rpow hc.le h2 ha.le) (Real.rpow_le_rpow hc.le h2' hb.le)
            (Real.rpow_nonneg hc.le _) (Real.rpow_nonneg (hc.le.trans h2) _)
      _ ≤ ∏ j, (a * θ j + b * θ' j) ^ s j := prod_rpow_le_prod_add h0 h0' ha.le hb.le hab s

/-- Eq. (11), the lower bound: minimizing `θᵢ` over the relaxed set gives `j⁻_{n,i}(u)`. -/
theorem sInf_closedConfSet_eq_jLower [Nonempty ι] {α : ι → ℝ} (hα : ∀ i, 0 < α i) {u : ℝ}
    (hu : 0 < u) {s : ι → ℕ} {θ₁ : ι → ℝ} (h₁ : θ₁ ∈ confSet α u s) (i : ι) :
    sInf ((fun θ : ι → ℝ => θ i) '' closedConfSet α u s) = jLower α u s i := by
  have hbdd : BddBelow ((fun θ : ι → ℝ => θ i) '' closedConfSet α u s) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨θ, ⟨h0, -, -⟩, rfl⟩
    exact h0 i
  refine le_antisymm (csInf_le_csInf hbdd ⟨θ₁ i, θ₁, h₁, rfl⟩
    (Set.image_mono (confSet_subset_closed α u s)))
    (le_csInf ⟨θ₁ i, θ₁, confSet_subset_closed α u s h₁, rfl⟩ ?_)
  rintro _ ⟨θ, hθ, rfl⟩
  have hlim : Tendsto (fun t : ℝ => (1 - t) * θ i + t * θ₁ i) (𝓝[>] 0) (𝓝 (θ i)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    have hc : Continuous fun t : ℝ => (1 - t) * θ i + t * θ₁ i := by fun_prop
    simpa using hc.tendsto 0
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
  have hmem := segment_mem_confSet hα hu hθ h₁ ht.1 ht.2
  have := csInf_le (bddBelow_confSet α u s i) ⟨_, hmem, rfl⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
  exact this

/-! ### Programs (14) and (15) -/

/-- The constraint function of programs (14) and (15),
`∑ᵢ Sᵢ (δᵢ + log ρᵢ − log ∑ⱼ ρⱼ e^{δⱼ})`. -/
noncomputable def contrastLogLikelihood (ρ : ι → ℝ) (s : ι → ℕ) (δ : ι → ℝ) : ℝ :=
  ∑ i, (s i : ℝ) * (δ i + log (ρ i) - log (∑ j, ρ j * exp (δ j)))

section Pos

variable [Nonempty ι] {ρ : ι → ℝ}

lemma prod_softmaxρ_pos (hρ : ∀ i, 0 < ρ i) (s : ι → ℕ) (δ : ι → ℝ) :
    0 < ∏ i, softmaxρ ρ δ i ^ s i :=
  prod_pos fun i _ => pow_pos (softmaxρ_pos hρ δ i) _

lemma contrastLogLikelihood_eq (hρ : ∀ i, 0 < ρ i) (s : ι → ℕ) (δ : ι → ℝ) :
    contrastLogLikelihood ρ s δ = log (∏ i, softmaxρ ρ δ i ^ s i) := by
  rw [log_prod fun i _ => pow_ne_zero _ (softmaxρ_pos hρ δ i).ne']
  simp_rw [log_pow, log_softmaxρ hρ]
  rfl

/-- **Eq. (14), constraint.** `log B(α+S) − log B(α) + log u ≤ ∑ Sᵢ(δᵢ + log ρᵢ − log ∑ⱼ ρⱼ e^{δⱼ})`
iff `u · B(α+S)/B(α) ≤ σ_ρ(δ)^S`: the feasible set of (14) is `K_n(u)` with `<` relaxed to `≤`. -/
theorem contrastSet_constraint_iff (hρ : ∀ i, 0 < ρ i) {α : ι → ℝ} (hα : ∀ i, 0 < α i) {u : ℝ}
    (hu : 0 < u) (s : ι → ℕ) (δ : ι → ℝ) :
    log (dirRatio α s) + log u ≤ contrastLogLikelihood ρ s δ ↔
      u * dirRatio α s ≤ ∏ i, softmaxρ ρ δ i ^ s i := by
  rw [contrastLogLikelihood_eq hρ, ← log_mul (dirRatio_pos hα s).ne' hu.ne', mul_comm,
    log_le_log_iff (mul_pos hu (dirRatio_pos hα s)) (prod_softmaxρ_pos hρ s δ)]

/-- The feasible set of program (14): the `δ` with
`log B(α+S) − log B(α) + log u ≤ ∑ᵢ Sᵢ (δᵢ + log ρᵢ − log ∑ⱼ ρⱼ e^{δⱼ})`. -/
def closedContrastSet (ρ α : ι → ℝ) (u : ℝ) (s : ι → ℕ) : Set (ι → ℝ) :=
  {δ | log (dirRatio α s) + log u ≤ contrastLogLikelihood ρ s δ}

lemma contrastSet_subset_closed (hρ : ∀ i, 0 < ρ i) {α : ι → ℝ} (hα : ∀ i, 0 < α i) {u : ℝ}
    (hu : 0 < u) (s : ι → ℕ) : contrastSet ρ α u s ⊆ closedContrastSet ρ α u s := fun δ hδ =>
  (contrastSet_constraint_iff hρ hα hu s δ).2 hδ.2.2.le

omit [Nonempty ι] in
/-- `σ_ρ` maps `δᵢ = log (θᵢ/ρᵢ)` to `θ`. -/
lemma softmaxρ_log_div (hρ : ∀ i, 0 < ρ i) {θ : ι → ℝ} (hθ : ∀ i, 0 < θ i)
    (hθ1 : ∑ i, θ i = 1) : softmaxρ ρ (fun i => log (θ i / ρ i)) = θ := by
  have h : ∀ i, ρ i * exp (log (θ i / ρ i)) = θ i := fun i => by
    rw [exp_log (div_pos (hθ i) (hρ i)), mul_div_cancel₀ _ (hρ i).ne']
  funext i
  simp only [softmaxρ, h, hθ1, div_one]

/-- Every point `δ` of the relaxed set is a limit of points of `K_n(u)`, if `K_n(u)` is nonempty:
follow the segment from `σ_ρ(δ)` to a point of `C_n(u)`. -/
lemma exists_tendsto_of_mem_closedContrastSet (hρ : ∀ i, 0 < ρ i) {α : ι → ℝ}
    (hα : ∀ i, 0 < α i) {u : ℝ} (hu : 0 < u) {s : ι → ℕ} {δ δ₁ : ι → ℝ}
    (hδ : δ ∈ closedContrastSet ρ α u s) (h₁ : δ₁ ∈ contrastSet ρ α u s) :
    ∃ p : ℝ → ι → ℝ, (∀ t, 0 < t → t ≤ 1 → p t ∈ contrastSet ρ α u s) ∧
      ∀ i, Tendsto (fun t => p t i) (𝓝[>] 0) (𝓝 (δ i)) := by
  set Z := ∑ j, ρ j * exp (δ j) with hZ
  have hσ := softmaxρ_pos hρ δ
  have hσ₁ := softmaxρ_pos hρ δ₁
  have hcl : softmaxρ ρ δ ∈ closedConfSet α u s :=
    ⟨fun j => (hσ j).le, sum_softmaxρ hρ δ, (contrastSet_constraint_iff hρ hα hu s δ).1 hδ⟩
  refine ⟨fun t i => log (((1 - t) * softmaxρ ρ δ i + t * softmaxρ ρ δ₁ i) / ρ i) + log Z,
    fun t ht0 ht1 => ?_, fun i => ?_⟩
  · have hmem := segment_mem_confSet hα hu hcl h₁ ht0 ht1
    have hpos : ∀ i, 0 < (1 - t) * softmaxρ ρ δ i + t * softmaxρ ρ δ₁ i := fun i =>
      add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (hσ i).le) (mul_pos ht0 (hσ₁ i))
    refine add_const_mem_contrastSet (δ := fun i =>
      log (((1 - t) * softmaxρ ρ δ i + t * softmaxρ ρ δ₁ i) / ρ i)) ?_ _
    show softmaxρ ρ _ ∈ confSet α u s
    rw [softmaxρ_log_div hρ hpos hmem.2.1]
    exact hmem
  · have hval : log (((1 - (0 : ℝ)) * softmaxρ ρ δ i + 0 * softmaxρ ρ δ₁ i) / ρ i) + log Z =
        δ i := by
      rw [sub_zero, one_mul, zero_mul, add_zero, log_div (hσ i).ne' (hρ i).ne',
        log_softmaxρ hρ δ i]
      ring
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    have hc : ContinuousAt (fun t : ℝ =>
        log (((1 - t) * softmaxρ ρ δ i + t * softmaxρ ρ δ₁ i) / ρ i) + log Z) 0 := by
      refine ContinuousAt.add (ContinuousAt.log (by fun_prop) ?_) continuousAt_const
      simpa using ⟨(hσ i).ne', (hρ i).ne'⟩
    have := hc.tendsto
    rwa [hval] at this

omit [Nonempty ι] in
lemma tendsto_contrast {δ : ι → ℝ} {p : ℝ → ι → ℝ}
    (hp : ∀ i, Tendsto (fun t => p t i) (𝓝[>] 0) (𝓝 (δ i))) (a : ι → ℝ) :
    Tendsto (fun t => ((∑ i, a i * p t i : ℝ) : EReal)) (𝓝[>] 0)
      (𝓝 ((∑ i, a i * δ i : ℝ) : EReal)) :=
  (continuous_coe_real_ereal.tendsto _).comp
    (tendsto_finsetSum _ fun i _ => (hp i).const_mul (a i))

/-- **Eq. (14).** If `K_n(u)` is nonempty, the value of program (14) (maximize `∑ aᵢ δᵢ` over the
relaxed constraint) is `l⁺_{n,a}(u) = sup {∑ aᵢ δᵢ : δ ∈ K_n(u)}`, in the extended reals. -/
theorem sSup_closedContrastSet_eq_lUpper (hρ : ∀ i, 0 < ρ i) {α : ι → ℝ} (hα : ∀ i, 0 < α i)
    {u : ℝ} (hu : 0 < u) {s : ι → ℕ} {δ₁ : ι → ℝ} (h₁ : δ₁ ∈ contrastSet ρ α u s) (a : ι → ℝ) :
    sSup ((fun δ : ι → ℝ => ((∑ i, a i * δ i : ℝ) : EReal)) '' closedContrastSet ρ α u s) =
      lUpper ρ α u s a := by
  refine le_antisymm (sSup_le ?_)
    (sSup_le_sSup (Set.image_mono (contrastSet_subset_closed hρ hα hu s)))
  rintro _ ⟨δ, hδ, rfl⟩
  obtain ⟨p, hp, hlim⟩ := exists_tendsto_of_mem_closedContrastSet hρ hα hu hδ h₁
  refine le_of_tendsto (tendsto_contrast hlim a) ?_
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
  exact le_sSup ⟨p t, hp t ht.1 ht.2, rfl⟩

/-- **Eq. (14), lower bound.** The corresponding minimization has value `l⁻_{n,a}(u)`. -/
theorem sInf_closedContrastSet_eq_lLower (hρ : ∀ i, 0 < ρ i) {α : ι → ℝ} (hα : ∀ i, 0 < α i)
    {u : ℝ} (hu : 0 < u) {s : ι → ℕ} {δ₁ : ι → ℝ} (h₁ : δ₁ ∈ contrastSet ρ α u s) (a : ι → ℝ) :
    sInf ((fun δ : ι → ℝ => ((∑ i, a i * δ i : ℝ) : EReal)) '' closedContrastSet ρ α u s) =
      lLower ρ α u s a := by
  refine le_antisymm (sInf_le_sInf (Set.image_mono (contrastSet_subset_closed hρ hα hu s)))
    (le_sInf ?_)
  rintro _ ⟨δ, hδ, rfl⟩
  obtain ⟨p, hp, hlim⟩ := exists_tendsto_of_mem_closedContrastSet hρ hα hu hδ h₁
  refine ge_of_tendsto (tendsto_contrast hlim a) ?_
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
  exact sInf_le ⟨p t, hp t ht.1 ht.2, rfl⟩

/-- Convexity of the log-sum-exponential function `δ ↦ log ∑ⱼ ρⱼ e^{δⱼ}`. -/
lemma log_sum_rho_exp_le (hρ : ∀ i, 0 < ρ i) (δ δ' : ι → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    log (∑ j, ρ j * exp (a * δ j + b * δ' j)) ≤
      a * log (∑ j, ρ j * exp (δ j)) + b * log (∑ j, ρ j * exp (δ' j)) := by
  set Z := ∑ j, ρ j * exp (δ j) with hZ
  set Z' := ∑ j, ρ j * exp (δ' j) with hZ'
  have hZ0 : 0 < Z := sum_rho_exp_pos hρ δ
  have hZ0' : 0 < Z' := sum_rho_exp_pos hρ δ'
  rw [log_le_iff_le_exp (sum_rho_exp_pos hρ _)]
  set c := a * log Z + b * log Z' with hc
  have hterm : ∀ j, ρ j * exp (a * δ j + b * δ' j) ≤
      exp c * (a * (ρ j * exp (δ j) / Z) + b * (ρ j * exp (δ' j) / Z')) := fun j => by
    have h1 := convexOn_exp.2 (Set.mem_univ (δ j - log Z)) (Set.mem_univ (δ' j - log Z')) ha hb hab
    simp only [smul_eq_mul, exp_sub, exp_log hZ0, exp_log hZ0'] at h1
    have h2 : a * δ j + b * δ' j = c + (a * (δ j - log Z) + b * (δ' j - log Z')) := by
      rw [hc]; ring
    rw [h2, exp_add]
    have h3 := mul_le_mul_of_nonneg_left h1 (mul_pos (hρ j) (exp_pos c)).le
    calc ρ j * (exp c * exp (a * (δ j - log Z) + b * (δ' j - log Z')))
        = ρ j * exp c * exp (a * (δ j - log Z) + b * (δ' j - log Z')) := by ring
      _ ≤ _ := h3
      _ = _ := by ring
  refine (sum_le_sum fun j _ => hterm j).trans_eq ?_
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_div, ← sum_div, ← hZ, ← hZ',
    div_self hZ0.ne', div_self hZ0'.ne', mul_one, mul_one, hab, mul_one]

/-- **Eq. (14), convexity.** The feasible set of program (14) is convex, by the convexity of the
log-sum-exponential function; the objective is linear. -/
theorem convex_closedContrastSet (hρ : ∀ i, 0 < ρ i) (α : ι → ℝ) (u : ℝ) (s : ι → ℕ) :
    Convex ℝ (closedContrastSet ρ α u s) := by
  intro δ hδ δ' hδ' a b ha hb hab
  have hδ : log (dirRatio α s) + log u ≤ contrastLogLikelihood ρ s δ := hδ
  have hδ' : log (dirRatio α s) + log u ≤ contrastLogLikelihood ρ s δ' := hδ'
  have hlse := log_sum_rho_exp_le hρ δ δ' ha hb hab
  have hconc : a * contrastLogLikelihood ρ s δ + b * contrastLogLikelihood ρ s δ' ≤
      contrastLogLikelihood ρ s (a • δ + b • δ') := by
    unfold contrastLogLikelihood
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hsi : (0 : ℝ) ≤ s i := Nat.cast_nonneg _
    have hb' : b = 1 - a := by linarith
    have := mul_le_mul_of_nonneg_left hlse hsi
    subst hb'
    linarith
  show log (dirRatio α s) + log u ≤ _
  refine le_trans ?_ hconc
  have h1 := mul_le_mul_of_nonneg_left hδ ha
  have h2 := mul_le_mul_of_nonneg_left hδ' hb
  have h3 : log (dirRatio α s) + log u =
      a * (log (dirRatio α s) + log u) + b * (log (dirRatio α s) + log u) := by
    rw [← add_mul, hab, one_mul]
  linarith

/-- **Eq. (15), constraint.** For `q > 0`, `log B(α+S) − log B(α) ≤ log q + ∑ Sᵢ(…)` iff
`O_n(σ_ρ(δ)) ≤ q`. -/
theorem bayesFactor_softmaxρ_le_iff (hρ : ∀ i, 0 < ρ i) {α : ι → ℝ} (hα : ∀ i, 0 < α i) {q : ℝ}
    (hq : 0 < q) (s : ι → ℕ) (δ : ι → ℝ) :
    log (dirRatio α s) ≤ log q + contrastLogLikelihood ρ s δ ↔
      bayesFactor α (softmaxρ ρ δ) s ≤ q := by
  have hP := prod_softmaxρ_pos hρ s δ
  rw [contrastLogLikelihood_eq hρ, ← log_mul hq.ne' hP.ne',
    log_le_log_iff (dirRatio_pos hα s) (mul_pos hq hP), bayesFactor, div_le_iff₀ hP]

/-- **Eq. (15) as printed is unbounded.** Every `q ≥ O_n(σ_ρ(δ))` is feasible, so "max q" is
`+∞` for any `δ` in the hypothesis, and its inverse is `0`. -/
theorem exists_feasible_q_ge (hρ : ∀ i, 0 < ρ i) {α : ι → ℝ} (hα : ∀ i, 0 < α i) (s : ι → ℕ)
    (δ : ι → ℝ) (M : ℝ) :
    ∃ q, M ≤ q ∧ 0 < q ∧ log (dirRatio α s) ≤ log q + contrastLogLikelihood ρ s δ := by
  have hO := bayesFactor_pos hα (softmaxρ_pos hρ δ) s
  have hq : 0 < max M (bayesFactor α (softmaxρ ρ δ) s) :=
    lt_of_lt_of_le hO (le_max_right _ _)
  exact ⟨_, le_max_left _ _, hq, (bayesFactor_softmaxρ_le_iff hρ hα hq s δ).2 (le_max_right _ _)⟩

lemma bddBelow_bayesFactor_image (hρ : ∀ i, 0 < ρ i) {α : ι → ℝ} (hα : ∀ i, 0 < α i)
    (s : ι → ℕ) (H : Set (ι → ℝ)) :
    BddBelow ((fun δ => bayesFactor α (softmaxρ ρ δ) s) '' H) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨δ, -, rfl⟩
  exact (bayesFactor_pos hα (softmaxρ_pos hρ δ) s).le

/-- **Eq. (15), corrected.** The minimum of `q` over the feasible set of (15) is
`inf_{δ ∈ H} O_n(σ_ρ(δ))`; the sequential p-value is its inverse (capped at one, `pComp`). -/
theorem sInf_feasible_q_eq (hρ : ∀ i, 0 < ρ i) {α : ι → ℝ} (hα : ∀ i, 0 < α i) (s : ι → ℕ)
    {H : Set (ι → ℝ)} (hH : H.Nonempty) :
    sInf {q | 0 < q ∧ ∃ δ ∈ H, log (dirRatio α s) ≤ log q + contrastLogLikelihood ρ s δ} =
      sInf ((fun δ => bayesFactor α (softmaxρ ρ δ) s) '' H) := by
  have hset : {q | 0 < q ∧ ∃ δ ∈ H, log (dirRatio α s) ≤ log q + contrastLogLikelihood ρ s δ} =
      {q | ∃ δ ∈ H, bayesFactor α (softmaxρ ρ δ) s ≤ q} := by
    ext q
    constructor
    · rintro ⟨hq, δ, hδ, hf⟩
      exact ⟨δ, hδ, (bayesFactor_softmaxρ_le_iff hρ hα hq s δ).1 hf⟩
    · rintro ⟨δ, hδ, hle⟩
      have hq := lt_of_lt_of_le (bayesFactor_pos hα (softmaxρ_pos hρ δ) s) hle
      exact ⟨hq, δ, hδ, (bayesFactor_softmaxρ_le_iff hρ hα hq s δ).2 hle⟩
  rw [hset]
  obtain ⟨δ₀, hδ₀⟩ := hH
  have hbdd : BddBelow {q | ∃ δ ∈ H, bayesFactor α (softmaxρ ρ δ) s ≤ q} := by
    refine ⟨0, ?_⟩
    rintro q ⟨δ, -, hle⟩
    exact (bayesFactor_pos hα (softmaxρ_pos hρ δ) s).le.trans hle
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨_, δ₀, hδ₀, rfl⟩ ?_
    rintro _ ⟨δ, hδ, rfl⟩
    exact csInf_le hbdd ⟨δ, hδ, le_rfl⟩
  · refine le_csInf ⟨_, δ₀, hδ₀, le_rfl⟩ ?_
    rintro q ⟨δ, hδ, hle⟩
    exact (csInf_le (bddBelow_bayesFactor_image hρ hα s H) ⟨δ, hδ, rfl⟩).trans hle

end Pos

/-- The p-value for the composite null `H` from the corrected program (15):
`1 / max(1, inf_{δ ∈ H} O_n(σ_ρ(δ)))`. -/
noncomputable def pComp (ρ α : ι → ℝ) (H : Set (ι → ℝ)) (s : ι → ℕ) : ℝ :=
  1 / max 1 (sInf ((fun δ => bayesFactor α (softmaxρ ρ δ) s) '' H))

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
  [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] [Nonempty ι]

/-- **The corrected p-value of (15) is valid.** If `δ ∈ H`,
`P(∃ n, p_n ≤ u) ≤ u` for `0 < u < 1`. -/
theorem pComp_valid [IsProbabilityMeasure μ] {X : ℕ → Ω → ι} {ρ δ : ι → ℝ}
    (hρ : ∀ i, 0 < ρ i) (h : IsIIDCat μ X (softmaxρ ρ δ)) {α : ι → ℝ} (hα : ∀ i, 0 < α i)
    {H : Set (ι → ℝ)} (hδ : δ ∈ H) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    μ {ω | ∃ n, pComp ρ α H (counts X n ω) ≤ u} ≤ ENNReal.ofReal u := by
  refine le_trans (measure_mono fun ω hω => ?_) (measure_exists_le_bfProc_le h hα hu0)
  obtain ⟨n, hn⟩ := hω
  refine ⟨n, ?_⟩
  unfold pComp at hn
  set I := sInf ((fun δ => bayesFactor α (softmaxρ ρ δ) (counts X n ω)) '' H)
  have hpos : 0 < max 1 I := lt_of_lt_of_le one_pos (le_max_left _ _)
  have h1 : 1 / u ≤ max 1 I := by
    rw [div_le_iff₀ hpos] at hn
    rw [div_le_iff₀ hu0]
    linarith
  have h2 : 1 < 1 / u := by rw [lt_div_iff₀ hu0]; linarith
  have h3 : 1 / u ≤ I := by
    rcases le_max_iff.1 h1 with h' | h'
    · linarith
    · exact h'
  exact h3.trans (csInf_le (bddBelow_bayesFactor_image hρ hα _ H) ⟨δ, hδ, rfl⟩)

end LindonMalek
end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.LindonMalek

@[deprecated (since := "2026-12-13")] alias eq_11_feasible_iff := confSet_constraint_iff
@[deprecated (since := "2026-12-13")] alias eq_11_sup := sSup_closedConfSet_eq_jUpper
@[deprecated (since := "2026-12-13")] alias eq_14_feasible_iff := contrastSet_constraint_iff
@[deprecated (since := "2026-12-13")] alias eq_15_feasible_iff := bayesFactor_softmaxρ_le_iff
@[deprecated (since := "2026-12-13")] alias eq_15_unbounded := exists_feasible_q_ge
@[deprecated (since := "2026-12-13")] alias eq_15_min := sInf_feasible_q_eq

end ExperimentLib.LindonMalek
