/-
Vacuity sweep (M13, Theorem SA): the hypotheses of `tendsto_prob_biasR_of_depGraph`,
`tendsto_prob_biasR_of_separated` and `tendsto_prob_biasR_of_mixing` have a model in the regime
`mₙ = o(n)` with clusters of growing size, and so do those of the fixed-`n` parts
`integral_hac_eq_of_cover` and `var_hac_le`, and those of Theorem SA(b) under mixing
(`isBigO_var_hac_of_mixing`, `isBigO_var_hac_paperRate_of_mixing`). See
`docs/notes/vacuity-sweep.md`.

The model at stage `n` has units `Fin n` at the integer points `(i, 0)` of the plane.
* **Clusters.** Consecutive blocks of `sₙ = ⌊√n⌋ + 1` units form the clusters (`blk`), and each
  unit watches its own cluster. The number of clusters is `⌈n/sₙ⌉`; the witness takes
  `mₙ = (n + 1)/sₙ`, so `mₙ/n → 0`. Every row of `A` sums to the size of the unit's cluster,
  which is at most `sₙ ≤ 2n/mₙ` (`c = 2`) and grows with `n`.
* **Outcomes.** They are random: a fair coin `ωᵢ` per unit and `Yᵢ(d) = 1[dᵢ] · 1[ωᵢ]`. The
  conditional means are `Z̃ᵢ = 1[ωᵢ]` (`condMean_s`): i.i.d. with mean `ν = 1/2`. Pairs of
  `Z̃` on disjoint units are independent, which is finite-range dependence with `Δ = 1`
  (`near = (=)`), range `h = 0` in the plane, and α-mixing with `α(r) = 1[r < 1]`.

So `Rₙ` is a nondegenerate random variable here. The 2026-10-04 witnesses of Theorems 3 and 4
(`LeungWitness.lean`) use `mₙ = n + 1`; this model is in the `mₙ = o(n)` regime.
-/
module

public import ExperimentLib.Papers.Leung2022.LeungSuperpop
public import ExperimentLib.Papers.Leung2022.LeungSuperpopMixing
public import ExperimentLib.Papers.Leung2022.LeungWitness
public import ExperimentLib.Core.Probability.Witness
@[expose] public section

open scoped BigOperators
open Finset Filter Topology MeasureTheory ProbabilityTheory
open Causalean.Experimentation.DesignBased
open ExperimentLib.Leung

namespace ExperimentLib.Witness.LeungSuperpop

open ExperimentLib.Witness.Deps (fair)

/-- The [cluster size](goal) `sₙ = ⌊√n⌋ + 1` at [stage `n`](hyp:n). -/
def bs (n : ℕ) : ℕ := Nat.sqrt n + 1

/-- The [block clustering](goal): unit `i` is in cluster `⌊i/sₙ⌋`. -/
def blk (n : ℕ) (i : Fin n) : Fin n := ⟨i / bs n, lt_of_le_of_lt (Nat.div_le_self _ _) i.2⟩

/-- Each unit [watches its own cluster](goal). -/
def wΓ (n : ℕ) (i : Fin n) : Finset (Fin n) := {blk n i}

/-- The [random potential outcomes](goal) `Yᵢ(d) = 1[dᵢ] · 1[ωᵢ]` at [the draw `ω`](hyp:ω). -/
noncomputable def sμ (n : ℕ) (ω : Fin n → Bool) (i : Fin n) (d : Fin n → Bool) : ℝ :=
  if d i then (if ω i then 1 else 0) else 0

/-- The [scale `mₙ = (n + 1)/sₙ`](goal), the number of clusters up to rounding. -/
noncomputable def mS (n : ℕ) : ℝ := ((n : ℝ) + 1) / bs n

/-- The [unit positions](goal) `(i, 0)` in the plane. -/
noncomputable def posS (n : ℕ) (i : Fin n) : ℝ × ℝ := ((i : ℝ), 0)

/-- The [mixing coefficient](goal) `α(r) = 1[r < 1]`. -/
noncomputable def αS (r : ℝ) : ℝ := if r < 1 then 1 else 0

lemma bs_pos (n : ℕ) : (0 : ℝ) < bs n := by unfold bs; positivity

lemma mS_pos (n : ℕ) : 0 < mS n := by unfold mS; have := bs_pos n; positivity

/-! ### The model's conditional means -/

section CondMean

variable (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)

lemma expZ_s (n : ℕ) (ω : Fin n → Bool) (i : Fin n) (z : Fin n → Bool) :
    expZ p (blk n) (wΓ n) (sμ n ω) i z
      = (fun b : Bool => if b then (if ω i then 1 / p else 0) else 0) (z (blk n i)) := by
  unfold expZ T1 T0 lift sμ wΓ
  cases h : z (blk n i) <;> cases ω i <;> simp [h]

/-- The [conditional mean of unit `i`](goal) is its coin, `Z̃ᵢ = 1[ωᵢ]`. -/
lemma condMean_s (n : ℕ) (i : Fin n) (ω : Fin n → Bool) :
    condMean p hp0 hp1 (blk n) (wΓ n) (sμ n) i ω = if ω i then 1 else 0 := by
  unfold condMean
  rw [show expZ p (blk n) (wΓ n) (sμ n ω) i = fun z =>
      (fun b : Bool => if b then (if ω i then 1 / p else 0) else 0) (z (blk n i)) from
    funext (expZ_s p n ω i)]
  refine (ExperimentLib.LeungWitness.E_coord p hp0 hp1 n (blk n i)
    (fun b : Bool => if b then (if ω i then 1 / p else 0) else 0)).trans ?_
  have := hp0.ne'
  simp only [if_true, Bool.false_eq_true, if_false, mul_zero, add_zero]
  split_ifs
  · field_simp
  · simp

lemma integral_condMean_s (n : ℕ) (i : Fin n) :
    ∫ ω, condMean p hp0 hp1 (blk n) (wΓ n) (sμ n) i ω ∂(fair n).toMeasure = 1 / 2 := by
  simp_rw [condMean_s p hp0 hp1 n i]
  rw [← FiniteDesign.E_eq_integral]
  have h := ExperimentLib.Witness.Deps.E_coord n i (fun b => if b then (1 : ℝ) else 0)
  simp only at h
  rw [h]; norm_num

/-- Pairs of conditional means on [disjoint units](hyp:h) are independent. -/
lemma indep_s (n : ℕ) (i j k l : Fin n) (h : ¬(i = k ∨ i = l ∨ j = k ∨ j = l)) :
    IndepFun (fun ω => (condMean p hp0 hp1 (blk n) (wΓ n) (sμ n) i ω,
        condMean p hp0 hp1 (blk n) (wΓ n) (sμ n) j ω))
      (fun ω => (condMean p hp0 hp1 (blk n) (wΓ n) (sμ n) k ω,
        condMean p hp0 hp1 (blk n) (wΓ n) (sμ n) l ω)) (fair n).toMeasure := by
  have hd : Disjoint ({i, j} : Finset (Fin n)) {k, l} := by
    simp only [Finset.disjoint_insert_left, Finset.disjoint_insert_right,
      Finset.disjoint_singleton, Finset.mem_insert, Finset.mem_singleton]
    tauto
  unfold fair design clusterDesign bernoulliDesign
  refine indepFun_prodDesign_of_depends_on_disjoint_blocks _ hd _ _ (fun w w' hw => ?_)
    (fun w w' hw => ?_)
  · simp only [condMean_s, hw i (by simp), hw j (by simp)]
  · simp only [condMean_s, hw k (by simp), hw l (by simp)]

lemma measurable_sμ (n : ℕ) (i : Fin n) (d : Fin n → Bool) :
    Measurable fun ω => sμ n ω i d := measurable_of_countable _

lemma abs_sμ_le (n : ℕ) (ω : Fin n → Bool) (k : Fin n) (d : Fin n → Bool) :
    |sμ n ω k d| ≤ 1 := by
  unfold sμ; split_ifs <;> simp

lemma card_wΓ (n : ℕ) (i : Fin n) : (wΓ n i).card ≤ 4 := by simp [wΓ]

end CondMean

/-! ### The kernel and the cluster sizes -/

lemma depA_s (n : ℕ) (i j : Fin n) : depA (wΓ n) i j = if blk n i = blk n j then 1 else 0 := by
  unfold depA wΓ
  by_cases h : blk n i = blk n j <;> simp [h]

/-- A cluster has at most `sₙ` units. -/
lemma card_fiber_le (n : ℕ) (i : Fin n) :
    (univ.filter fun j => blk n i = blk n j).card ≤ bs n := by
  have hs : 0 < bs n := Nat.succ_pos _
  calc (univ.filter fun j => blk n i = blk n j).card
      = ((univ.filter fun j => blk n i = blk n j).map Fin.valEmbedding).card :=
        (Finset.card_map _).symm
    _ ≤ (Finset.Ico ((i : ℕ) / bs n * bs n) ((i : ℕ) / bs n * bs n + bs n)).card := by
        refine Finset.card_le_card fun x hx => ?_
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.valEmbedding_apply] at hx
        obtain ⟨j, hj, rfl⟩ := hx
        have hq : (j : ℕ) / bs n = (i : ℕ) / bs n := by
          have := congrArg Fin.val hj
          simp only [blk] at this
          exact this.symm
        rw [Finset.mem_Ico, ← hq]
        exact ⟨Nat.div_mul_le_self _ _, Nat.lt_div_mul_add hs⟩
    _ = bs n := by simp

/-- Rows of `A` sum to at most `2n/mₙ`. -/
lemma hdeg_s (n : ℕ) (i : Fin n) : ∑ j, depA (wΓ n) i j ≤ 2 * n / mS n := by
  have hn : (1 : ℝ) ≤ n := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr fun h => by subst h; exact i.elim0
  simp only [depA_s]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hc : ((univ.filter fun j => blk n i = blk n j).card : ℝ) ≤ bs n := by
    exact_mod_cast card_fiber_le n i
  have hs := bs_pos n
  unfold mS
  rw [div_div_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith

/-- `mₙ/n → 0`. -/
lemma hMn_s : Tendsto (fun n : ℕ => mS n / n) atTop (𝓝 0) := by
  have hbs : Tendsto (fun n : ℕ => (bs n : ℝ)) atTop atTop := by
    refine tendsto_natCast_atTop_atTop.comp ?_
    exact Filter.tendsto_atTop_atTop.mpr fun b =>
      ⟨b * b, fun n hn => le_trans (Nat.le_sqrt.mpr hn) (Nat.le_succ _)⟩
  have h2 : Tendsto (fun n : ℕ => 2 / (bs n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hbs
  refine squeeze_zero' (Eventually.of_forall fun n => div_nonneg (mS_pos n).le n.cast_nonneg)
    ?_ h2
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs := bs_pos n
  unfold mS
  rw [div_div, div_le_div_iff₀ (by positivity) hs]
  nlinarith

lemma hnear_s (n : ℕ) (i : Fin n) : ((univ.filter fun j : Fin n => i = j).card : ℝ) ≤ 1 := by
  rw [Finset.filter_eq]; simp

/-! ### Geometry and mixing -/

lemma dist_posS (n : ℕ) (i j : Fin n) : dist (posS n i) (posS n j) = |(i : ℝ) - j| := by
  simp [posS, Prod.dist_eq, Real.dist_eq]

lemma hsep_s (n : ℕ) (i j : Fin n) (h : i ≠ j) : 1 ≤ dist (posS n i) (posS n j) := by
  rw [dist_posS]
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne h) with h1 | h1
  · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h1
    rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
  · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h1
    exact le_trans (by linarith) (le_abs_self _)

lemma ne_of_dist_pos (n : ℕ) {i j : Fin n} (h : 0 < dist (posS n i) (posS n j)) : i ≠ j := by
  rintro rfl; simp at h

lemma αS_nonneg (r : ℝ) : 0 ≤ αS r := by unfold αS; split_ifs <;> norm_num

lemma αS_anti : Antitone αS := by
  intro a b hab
  unfold αS
  by_cases hb : b < 1
  · rw [if_pos hb, if_pos (lt_of_le_of_lt hab hb)]
  · rw [if_neg hb]; exact αS_nonneg a

lemma αS_sum (N : ℕ) : ∑ s ∈ Finset.range N, ((s : ℝ) + 1) * αS s ≤ 1 := by
  have e : ∀ s : ℕ, ((s : ℝ) + 1) * αS s = if s = 0 then 1 else 0 := fun s => by
    unfold αS
    by_cases hs : s = 0
    · subst hs; norm_num
    · have : ¬ (s : ℝ) < 1 := by
        rw [not_lt]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr hs
      rw [if_neg this, if_neg hs, mul_zero]
  simp only [e, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs <;> norm_num

section Mixing

variable (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)

/-- The [α-mixing bound](goal): pairs on disjoint units are independent, and otherwise the
difference of probabilities is at most one. -/
lemma hmix_s (n : ℕ) (i j k l : Fin n) (S T : Set (ℝ × ℝ)) (hS : MeasurableSet S)
    (hT : MeasurableSet T) :
    |(fair n).toMeasure.real ((fun ω => (condMean p hp0 hp1 (blk n) (wΓ n) (sμ n) i ω,
          condMean p hp0 hp1 (blk n) (wΓ n) (sμ n) j ω)) ⁻¹' S
        ∩ (fun ω => (condMean p hp0 hp1 (blk n) (wΓ n) (sμ n) k ω,
          condMean p hp0 hp1 (blk n) (wΓ n) (sμ n) l ω)) ⁻¹' T)
      - (fair n).toMeasure.real ((fun ω => (condMean p hp0 hp1 (blk n) (wΓ n) (sμ n) i ω,
          condMean p hp0 hp1 (blk n) (wΓ n) (sμ n) j ω)) ⁻¹' S)
        * (fair n).toMeasure.real ((fun ω => (condMean p hp0 hp1 (blk n) (wΓ n) (sμ n) k ω,
          condMean p hp0 hp1 (blk n) (wΓ n) (sμ n) l ω)) ⁻¹' T)|
      ≤ αS (min (min (dist (posS n i) (posS n k)) (dist (posS n i) (posS n l)))
          (min (dist (posS n j) (posS n k)) (dist (posS n j) (posS n l)))) := by
  by_cases hm : min (min (dist (posS n i) (posS n k)) (dist (posS n i) (posS n l)))
      (min (dist (posS n j) (posS n k)) (dist (posS n j) (posS n l))) < 1
  · rw [αS, if_pos hm, abs_le]
    have h1 := measureReal_nonneg (μ := (fair n).toMeasure)
      (s := (fun ω => (condMean p hp0 hp1 (blk n) (wΓ n)
      (sμ n) i ω, condMean p hp0 hp1 (blk n) (wΓ n) (sμ n) j ω)) ⁻¹' S
        ∩ (fun ω => (condMean p hp0 hp1 (blk n) (wΓ n) (sμ n) k ω,
          condMean p hp0 hp1 (blk n) (wΓ n) (sμ n) l ω)) ⁻¹' T)
    have h2 := measureReal_le_one (μ := (fair n).toMeasure)
      (s := (fun ω => (condMean p hp0 hp1 (blk n) (wΓ n)
      (sμ n) i ω, condMean p hp0 hp1 (blk n) (wΓ n) (sμ n) j ω)) ⁻¹' S
        ∩ (fun ω => (condMean p hp0 hp1 (blk n) (wΓ n) (sμ n) k ω,
          condMean p hp0 hp1 (blk n) (wΓ n) (sμ n) l ω)) ⁻¹' T)
    have h3 := measureReal_nonneg (μ := (fair n).toMeasure)
      (s := (fun ω => (condMean p hp0 hp1 (blk n) (wΓ n)
      (sμ n) i ω, condMean p hp0 hp1 (blk n) (wΓ n) (sμ n) j ω)) ⁻¹' S)
    have h4 := measureReal_le_one (μ := (fair n).toMeasure)
      (s := (fun ω => (condMean p hp0 hp1 (blk n) (wΓ n)
      (sμ n) i ω, condMean p hp0 hp1 (blk n) (wΓ n) (sμ n) j ω)) ⁻¹' S)
    have h5 := measureReal_nonneg (μ := (fair n).toMeasure)
      (s := (fun ω => (condMean p hp0 hp1 (blk n) (wΓ n)
      (sμ n) k ω, condMean p hp0 hp1 (blk n) (wΓ n) (sμ n) l ω)) ⁻¹' T)
    have h6 := measureReal_le_one (μ := (fair n).toMeasure)
      (s := (fun ω => (condMean p hp0 hp1 (blk n) (wΓ n)
      (sμ n) k ω, condMean p hp0 hp1 (blk n) (wΓ n) (sμ n) l ω)) ⁻¹' T)
    constructor <;> nlinarith
  · rw [αS, if_neg hm]
    have hpos : ∀ a b : Fin n, 1 ≤ dist (posS n a) (posS n b) → a ≠ b := fun a b h =>
      ne_of_dist_pos n (lt_of_lt_of_le one_pos h)
    simp only [not_lt, le_min_iff] at hm
    have hind := indep_s p hp0 hp1 n i j k l (by
      rintro (h | h | h | h)
      · exact hpos i k hm.1.1 h
      · exact hpos i l hm.1.2 h
      · exact hpos j k hm.2.1 h
      · exact hpos j l hm.2.2 h)
    simp only [measureReal_def, hind.measure_inter_preimage_eq_mul S T hS hT, ENNReal.toReal_mul,
      sub_self, abs_zero, le_refl]

end Mixing

/-! ### Witnesses -/

section Witnesses

variable (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)

/-- **`tendsto_prob_biasR_of_depGraph` is not vacuous.** On the block model (`mₙ = (n + 1)/sₙ =
o(n)`, `c = 2`, `Y = 1`, `ν = 1/2`, `near = (=)`, `Δ = 1`) the bias term `Rₙ` tends to zero in
probability, for every [`p ∈ (0, 1)`](hyp:hp0,hp1) and [`η > 0`](hyp:hη). -/
theorem tendsto_prob_biasR_of_depGraph_witness (η : ℝ) (hη : 0 < η) :
    Tendsto (fun n => (fair n).toMeasure.real
      {ω | η ≤ |biasR p hp0 hp1 (blk n) (wΓ n) (sμ n ω) (mS n)|}) atTop (𝓝 0) :=
  tendsto_prob_biasR_of_depGraph (fun n => (fair n).toMeasure) p hp0 hp1 blk wΓ sμ
    (fun n => measurable_sμ n) (fun n => Fintype.card_fin n) (fun n => card_wΓ n) 1 zero_le_one
    (fun n => abs_sμ_le n) mS mS_pos hMn_s 2 zero_le_two (fun n => hdeg_s n) (fun _ => 1 / 2)
    (fun n => integral_condMean_s p hp0 hp1 n) (fun _ i j => i = j) 1 zero_le_one
    (fun n => hnear_s n) (fun n => indep_s p hp0 hp1 n) η hη

/-- **`tendsto_prob_biasR_of_separated` is not vacuous**: the block model with units at `(i, 0)`
(`ρ₀ = 1`) and dependence range `h = 0`. -/
theorem tendsto_prob_biasR_of_separated_witness (η : ℝ) (hη : 0 < η) :
    Tendsto (fun n => (fair n).toMeasure.real
      {ω | η ≤ |biasR p hp0 hp1 (blk n) (wΓ n) (sμ n ω) (mS n)|}) atTop (𝓝 0) :=
  tendsto_prob_biasR_of_separated (fun n => (fair n).toMeasure) p hp0 hp1 blk wΓ sμ
    (fun n => measurable_sμ n) (fun n => Fintype.card_fin n) (fun n => card_wΓ n) 1 zero_le_one
    (fun n => abs_sμ_le n) mS mS_pos hMn_s 2 zero_le_two (fun n => hdeg_s n) (fun _ => 1 / 2)
    (fun n => integral_condMean_s p hp0 hp1 n) 1 one_pos posS (fun n => hsep_s n) 0 le_rfl
    (fun n i j k l h1 h2 h3 h4 => indep_s p hp0 hp1 n i j k l (by
      rintro (h | h | h | h)
      · exact ne_of_dist_pos n h1 h
      · exact ne_of_dist_pos n h2 h
      · exact ne_of_dist_pos n h3 h
      · exact ne_of_dist_pos n h4 h)) η hη

/-- **`tendsto_prob_biasR_of_mixing` is not vacuous**: the block model with units at `(i, 0)` and
α-mixing coefficient `α(r) = 1[r < 1]` (`Sα = 1`). -/
theorem tendsto_prob_biasR_of_mixing_witness (η : ℝ) (hη : 0 < η) :
    Tendsto (fun n => (fair n).toMeasure.real
      {ω | η ≤ |biasR p hp0 hp1 (blk n) (wΓ n) (sμ n ω) (mS n)|}) atTop (𝓝 0) :=
  tendsto_prob_biasR_of_mixing (fun n => (fair n).toMeasure) p hp0 hp1 blk wΓ sμ
    (fun n => measurable_sμ n) (fun n => Fintype.card_fin n) (fun n => card_wΓ n) 1 one_pos
    (fun n => abs_sμ_le n) mS mS_pos hMn_s 2 zero_le_two (fun n => hdeg_s n) (fun _ => 1 / 2)
    (fun n => integral_condMean_s p hp0 hp1 n) 1 one_pos posS (fun n => hsep_s n) αS
    αS_nonneg αS_anti 1 αS_sum (fun n => hmix_s p hp0 hp1 n) η hη

/-- **`integral_hac_eq_of_cover` is not vacuous**: stage `n ≥ 1` of the block model, with
`near = (=)`, on which `A` is one. -/
theorem integral_hac_eq_of_cover_witness (n : ℕ) (hn : 0 < n) :
    ∫ ω, 1 / (Fintype.card (Fin n) : ℝ) * ∑ i, ∑ j, depA (wΓ n) i j *
        ((condMean p hp0 hp1 (blk n) (wΓ n) (sμ n) i ω - 1 / 2)
          * (condMean p hp0 hp1 (blk n) (wΓ n) (sμ n) j ω - 1 / 2)) ∂(fair n).toMeasure
      = ∫ ω, 1 / (Fintype.card (Fin n) : ℝ)
          * (∑ i, (condMean p hp0 hp1 (blk n) (wΓ n) (sμ n) i ω - 1 / 2)) ^ 2
          ∂(fair n).toMeasure :=
  integral_hac_eq_of_cover (fair n).toMeasure p hp0 hp1 (blk n) (wΓ n) (sμ n) (measurable_sμ n) 1
    zero_le_one (abs_sμ_le n) (card_wΓ n) (by simpa using hn) (1 / 2)
    (integral_condMean_s p hp0 hp1 n) (fun i j => i = j) (indep_s p hp0 hp1 n)
    (fun i j h => by subst h; rw [depA_s, if_pos rfl])

/-- **`var_hac_le` is not vacuous**: stage `n ≥ 1` of the block model, with `m = mₙ`, `c = 2`,
`near = (=)` and `Δ = 1`. -/
theorem var_hac_le_witness (n : ℕ) (hn : 0 < n) :
    let S := fun ω => 1 / (Fintype.card (Fin n) : ℝ) * ∑ i, ∑ j, depA (wΓ n) i j *
        ((condMean p hp0 hp1 (blk n) (wΓ n) (sμ n) i ω - 1 / 2)
          * (condMean p hp0 hp1 (blk n) (wΓ n) (sμ n) j ω - 1 / 2))
    ∫ ω, (S ω - ∫ ω', S ω' ∂(fair n).toMeasure) ^ 2 ∂(fair n).toMeasure
      ≤ 8 * (2 * ((1 / p ^ 4 + 1 / (1 - p) ^ 4) * 1)) ^ 4 * 2 ^ 2 * 1
          * (Fintype.card (Fin n) : ℝ) / mS n ^ 2 :=
  var_hac_le (fair n).toMeasure p hp0 hp1 (blk n) (wΓ n) (sμ n) (measurable_sμ n) 1
    zero_le_one (abs_sμ_le n) (card_wΓ n) (mS n) (mS_pos n) (by simpa using hn) 2 zero_le_two
    (fun i => by simpa only [Fintype.card_fin] using hdeg_s n i) (1 / 2)
    (integral_condMean_s p hp0 hp1 n) (fun i j => i = j) 1 zero_le_one (hnear_s n)
    (indep_s p hp0 hp1 n)

/-- The witness's `mₙ = (n + 1)/(⌊√n⌋ + 1)` is at most `n` once `n ≥ 1`. -/
lemma mS_le (n : ℕ) (hn : 1 ≤ n) : mS n ≤ n := by
  unfold mS bs
  have h1 : (1 : ℝ) ≤ (Nat.sqrt n : ℝ) := by exact_mod_cast Nat.sqrt_pos.mpr hn
  have h2 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [div_le_iff₀ (by positivity)]
  push_cast
  nlinarith

/-- **`isBigO_var_hac_of_mixing` is not vacuous**: the block model with `mₙ = (n + 1)/sₙ`,
`c = 2`, `ρ₀ = 1`, `α(r) = 1[r < 1]` and `S_α = 1`. -/
theorem isBigO_var_hac_of_mixing_witness :
    (fun n => ∫ ω, ((1 / (Fintype.card (Fin n) : ℝ) * ∑ i, ∑ j, depA (wΓ n) i j *
        ((condMean p hp0 hp1 (blk n) (wΓ n) (sμ n) i ω - 1 / 2)
          * (condMean p hp0 hp1 (blk n) (wΓ n) (sμ n) j ω - 1 / 2)))
        - ∫ ω', 1 / (Fintype.card (Fin n) : ℝ) * ∑ i, ∑ j, depA (wΓ n) i j *
        ((condMean p hp0 hp1 (blk n) (wΓ n) (sμ n) i ω' - 1 / 2)
          * (condMean p hp0 hp1 (blk n) (wΓ n) (sμ n) j ω' - 1 / 2)) ∂(fair n).toMeasure) ^ 2
          ∂(fair n).toMeasure)
      =O[atTop] (fun n => (n : ℝ) / mS n ^ 2) :=
  isBigO_var_hac_of_mixing (fun n => (fair n).toMeasure) p hp0 hp1 blk wΓ sμ
    (fun n => measurable_sμ n) (fun n => Fintype.card_fin n) (fun n => card_wΓ n) 1 zero_le_one
    (fun n => abs_sμ_le n) mS mS_pos 2 zero_le_two (fun n => hdeg_s n) (fun _ => 1 / 2)
    (fun n => integral_condMean_s p hp0 hp1 n) 1 one_pos posS (fun n => hsep_s n) αS
    αS_nonneg αS_anti 1 αS_sum (fun n => hmix_s p hp0 hp1 n)

/-- **`isBigO_var_hac_paperRate_of_mixing` is not vacuous**: the same model, where also
`mₙ ≤ n` for `n ≥ 1` (`mS_le`). -/
theorem isBigO_var_hac_paperRate_of_mixing_witness :
    (fun n => ∫ ω, ((1 / (Fintype.card (Fin n) : ℝ) * ∑ i, ∑ j, depA (wΓ n) i j *
        ((condMean p hp0 hp1 (blk n) (wΓ n) (sμ n) i ω - 1 / 2)
          * (condMean p hp0 hp1 (blk n) (wΓ n) (sμ n) j ω - 1 / 2)))
        - ∫ ω', 1 / (Fintype.card (Fin n) : ℝ) * ∑ i, ∑ j, depA (wΓ n) i j *
        ((condMean p hp0 hp1 (blk n) (wΓ n) (sμ n) i ω' - 1 / 2)
          * (condMean p hp0 hp1 (blk n) (wΓ n) (sμ n) j ω' - 1 / 2)) ∂(fair n).toMeasure) ^ 2
          ∂(fair n).toMeasure)
      =O[atTop] (fun n => (n : ℝ) ^ 2 / mS n ^ 3) :=
  isBigO_var_hac_paperRate_of_mixing (fun n => (fair n).toMeasure) p hp0 hp1 blk wΓ sμ
    (fun n => measurable_sμ n) (fun n => Fintype.card_fin n) (fun n => card_wΓ n) 1 zero_le_one
    (fun n => abs_sμ_le n) mS mS_pos mS_le 2 zero_le_two (fun n => hdeg_s n) (fun _ => 1 / 2)
    (fun n => integral_condMean_s p hp0 hp1 n) 1 one_pos posS (fun n => hsep_s n) αS
    αS_nonneg αS_anti 1 αS_sum (fun n => hmix_s p hp0 hp1 n)

end Witnesses

end ExperimentLib.Witness.LeungSuperpop

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.Witness.LeungSuperpop

@[deprecated (since := "2026-12-13")]
alias leung_theoremSA_depGraph_witness := tendsto_prob_biasR_of_depGraph_witness
@[deprecated (since := "2026-12-13")]
alias leung_theoremSA_witness := tendsto_prob_biasR_of_separated_witness
@[deprecated (since := "2026-12-13")]
alias leung_theoremSA_mixing_witness := tendsto_prob_biasR_of_mixing_witness
@[deprecated (since := "2026-12-13")]
alias leung_theoremSA_a_witness := integral_hac_eq_of_cover_witness
@[deprecated (since := "2026-12-13")] alias leung_theoremSA_b_witness := var_hac_le_witness

end ExperimentLib.Witness.LeungSuperpop
