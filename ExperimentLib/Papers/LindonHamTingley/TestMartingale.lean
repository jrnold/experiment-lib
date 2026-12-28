/-
The test-martingale claims of Theorem 4.1 and Corollary 4.3, and the corrected Corollary 4.4, of
Lindon, Ham, Tingley & Bojinov (arXiv:2210.08589v5), for one tested coefficient (`d = 1`, or one
contrast of any number of coefficients) and any number of nuisance columns.

The model is `y_i = ∑_j β_j x_j(i) + δ z(i) + σ ε_i` for `i = 0, 1, …`, with `ε` i.i.d. `N(0, 1)`,
a fixed design, and full column rank of `[X, z]` from time `n₀` on. The law of the whole outcome
sequence is `lmLaw`.

* `olsBF φ x z n y`: eq. (9) at time `n`, from the first `n` rows, by least squares.
* `invFil x n₀`: at index `k`, the events that depend on the first `n₀ + k` outcomes and are
  invariant under `y ↦ c y + X b`, `c > 0`.
* `isLRProcess_olsBF`: on `invFil`, `olsBF` is the likelihood ratio of the mixture alternative
  `δ/σ ~ N(0, 1/φ)` to the null, under every `(β, σ)`. `olsBF_testMartingale`: so it is a
  nonnegative martingale with mean one, with Ville's bound, under every null distribution.
* `olsBF_cs_coverage`: the confidence sequence of Corollary 4.3 has coverage `1 - α` uniformly over
  time for every `(β, δ, σ)`.
* `contrast_testMartingale`: Corollary 4.4 for one contrast `e'δ = e₀`, corrected: with the
  nuisance design `[X, Z N]`, the column `Z e`, and the outcomes shifted by `(e₀/e'e) Z e`.
-/
module

public import ExperimentLib.Papers.LindonHamTingley.InvariantLR
public import ExperimentLib.Papers.LindonHamTingley.RightHaar
public import TauCeti.Probability.Distributions.Gaussian.Projection
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace

namespace ExperimentLib
namespace LindonHamTingley

variable {ι : Type*} [Fintype ι]

/-! ### The model -/

/-- The first `n` rows of a sequence, as a vector. -/
noncomputable def firstRows (n : ℕ) : (ℕ → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun y := WithLp.toLp 2 fun i => y i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
lemma firstRows_apply (n : ℕ) (y : ℕ → ℝ) (i : Fin n) : firstRows n y i = y i := rfl

@[fun_prop]
lemma measurable_firstRows (n : ℕ) : Measurable (firstRows n) := by
  change Measurable fun y : ℕ → ℝ => WithLp.toLp 2 fun i : Fin n => y i
  fun_prop

/-- The column space of the first `n` rows of the nuisance design. -/
noncomputable def nuisSpace (x : ι → ℕ → ℝ) (n : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℝ (range fun j => firstRows n (x j))

/-- The residual of the first `n` rows of `y` on the nuisance design. -/
noncomputable def resid (x : ι → ℕ → ℝ) (n : ℕ) (y : ℕ → ℝ) : (nuisSpace x n)ᗮ :=
  (nuisSpace x n)ᗮ.orthogonalProjectionOnto (firstRows n y)

omit [Fintype ι] in
@[fun_prop]
lemma measurable_resid (x : ι → ℕ → ℝ) (n : ℕ) : Measurable (resid x n) := by
  unfold resid
  fun_prop

/-- **Eq. (9)** at time `n` (`d = 1`): the Bayes factor of the least squares `t` statistic of the
column `z`, with `ν = n - p - 1` degrees of freedom. -/
noncomputable def olsBF (φ : ℝ) (x : ι → ℕ → ℝ) (z : ℕ → ℝ) (n : ℕ) (y : ℕ → ℝ) : ℝ :=
  dirStat φ ((n : ℝ) - Fintype.card ι - 1) (resid x n z) (resid x n y)

/-- The outcomes `X b + δ z + σ ε`. -/
def lmOutcome (x : ι → ℕ → ℝ) (z : ℕ → ℝ) (b : ι → ℝ) (δ σ : ℝ) (ε : ℕ → ℝ) : ℕ → ℝ :=
  ∑ j, b j • x j + δ • z + σ • ε

/-- I.i.d. standard Gaussian noise. -/
noncomputable def noiseLaw : Measure (ℕ → ℝ) := Measure.infinitePi fun _ => gaussianReal 0 1

instance : IsProbabilityMeasure noiseLaw := by
  unfold noiseLaw
  infer_instance

lemma measurable_lmOutcome (x : ι → ℕ → ℝ) (z : ℕ → ℝ) (b : ι → ℝ) (δ σ : ℝ) :
    Measurable (lmOutcome x z b δ σ) := by
  unfold lmOutcome
  exact (measurable_const.add (measurable_const_smul σ))

/-- The law of the outcome sequence in the linear model. -/
noncomputable def lmLaw (x : ι → ℕ → ℝ) (z : ℕ → ℝ) (b : ι → ℝ) (δ σ : ℝ) : Measure (ℕ → ℝ) :=
  noiseLaw.map (lmOutcome x z b δ σ)

instance (x : ι → ℕ → ℝ) (z : ℕ → ℝ) (b : ι → ℝ) (δ σ : ℝ) :
    IsProbabilityMeasure (lmLaw x z b δ σ) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.map _ _))

/-- The mixture alternative at `β = 0`, `σ = 1`: `δ ~ N(0, 1/φ)`. -/
noncomputable def altLaw (φ : ℝ) (z : ℕ → ℝ) : Measure (ℕ → ℝ) :=
  ((gaussianReal 0 (Real.toNNReal (1 / φ))).prod noiseLaw).map fun p => p.1 • z + p.2

lemma measurable_alt (z : ℕ → ℝ) : Measurable fun p : ℝ × (ℕ → ℝ) => p.1 • z + p.2 := by
  refine measurable_pi_iff.2 fun i => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  fun_prop

instance (φ : ℝ) (z : ℕ → ℝ) : IsProbabilityMeasure (altLaw φ z) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.map _ _))

/-! ### Residuals -/

omit [Fintype ι] in
lemma resid_add (x : ι → ℕ → ℝ) (n : ℕ) (y y' : ℕ → ℝ) :
    resid x n (y + y') = resid x n y + resid x n y' := by
  simp [resid]

omit [Fintype ι] in
lemma resid_smul (x : ι → ℕ → ℝ) (n : ℕ) (c : ℝ) (y : ℕ → ℝ) :
    resid x n (c • y) = c • resid x n y := by
  simp [resid]

/-- The nuisance columns have no residual. -/
lemma resid_nuis (x : ι → ℕ → ℝ) (n : ℕ) (b : ι → ℝ) : resid x n (∑ j, b j • x j) = 0 := by
  unfold resid
  refine Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero ?_
  rw [map_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- The residual of the outcomes. -/
lemma resid_lmOutcome (x : ι → ℕ → ℝ) (z : ℕ → ℝ) (n : ℕ) (b : ι → ℝ) (δ σ : ℝ) (ε : ℕ → ℝ) :
    resid x n (lmOutcome x z b δ σ ε) = δ • resid x n z + σ • resid x n ε := by
  rw [lmOutcome, resid_add, resid_add, resid_nuis, zero_add, resid_smul, resid_smul]

omit [Fintype ι] in
/-- The residual of the noise is a standard Gaussian vector in the residual space. -/
lemma noiseLaw_map_resid (x : ι → ℕ → ℝ) (n : ℕ) :
    noiseLaw.map (resid x n) = stdGaussian (nuisSpace x n)ᗮ := by
  have h1 : noiseLaw.map (firstRows n) = stdGaussian (EuclideanSpace ℝ (Fin n)) := by
    rw [← map_pi_eq_stdGaussian, ← Measure.infinitePi_eq_pi,
      ← Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => gaussianReal 0 1)
        (f := fun i : Fin n => (i : ℕ)) Fin.val_injective,
      Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [← Submodule.map_orthogonalProjectionOnto_stdGaussian, ← h1,
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- Full column rank at `n₀`: the first `n₀` rows of `[z, X]` are linearly independent. -/
def FullRank (x : ι → ℕ → ℝ) (z : ℕ → ℝ) (n₀ : ℕ) : Prop :=
  LinearIndependent ℝ (fun j => firstRows n₀ (x j)) ∧ firstRows n₀ z ∉ nuisSpace x n₀

/-- Dropping rows. -/
noncomputable def dropRows {n₀ n : ℕ} (h : n₀ ≤ n) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n₀) where
  toFun v := WithLp.toLp 2 fun i => v (Fin.castLE h i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma dropRows_firstRows {n₀ n : ℕ} (h : n₀ ≤ n) (y : ℕ → ℝ) :
    dropRows h (firstRows n y) = firstRows n₀ y := rfl

omit [Fintype ι] in
lemma dropRows_mem {n₀ n : ℕ} (h : n₀ ≤ n) (x : ι → ℕ → ℝ) {v : EuclideanSpace ℝ (Fin n)}
    (hv : v ∈ nuisSpace x n) : dropRows h v ∈ nuisSpace x n₀ := by
  have h1 := Submodule.mem_map_of_mem (f := dropRows h) hv
  rw [nuisSpace, Submodule.map_span, ← range_comp] at h1
  exact h1

omit [Fintype ι] in
/-- Full column rank persists as rows are added. -/
lemma FullRank.mono {x : ι → ℕ → ℝ} {z : ℕ → ℝ} {n₀ n : ℕ} (hfr : FullRank x z n₀) (h : n₀ ≤ n) :
    FullRank x z n := by
  refine ⟨LinearIndependent.of_comp (dropRows h) hfr.1, fun hz => hfr.2 ?_⟩
  exact dropRows_mem h x hz

omit [Fintype ι] in
lemma FullRank.resid_ne_zero {x : ι → ℕ → ℝ} {z : ℕ → ℝ} {n : ℕ} (h : FullRank x z n) :
    resid x n z ≠ 0 := by
  intro h0
  refine h.2 ?_
  have h1 := Submodule.sub_starProjection_mem_orthogonal (K := (nuisSpace x n)ᗮ) (firstRows n z)
  rw [Submodule.orthogonal_orthogonal, ← Submodule.coe_orthogonalProjectionOnto_apply] at h1
  change firstRows n z - ((resid x n z : (nuisSpace x n)ᗮ) : EuclideanSpace ℝ (Fin n)) ∈ _ at h1
  rwa [h0, Submodule.coe_zero, sub_zero] at h1

lemma FullRank.finrank {x : ι → ℕ → ℝ} {z : ℕ → ℝ} {n : ℕ} (h : FullRank x z n) :
    (Module.finrank ℝ (nuisSpace x n)ᗮ : ℝ) = ((n : ℝ) - Fintype.card ι - 1) + 1 := by
  have h1 := (nuisSpace x n).finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace_fin, nuisSpace, finrank_span_eq_card h.1] at h1
  have h2 : (Fintype.card ι : ℝ) + Module.finrank ℝ (nuisSpace x n)ᗮ = n := by
    exact_mod_cast h1
  linarith

/-! ### The invariant filtration -/

/-- The events that depend on the first `n₀ + k` outcomes and are invariant under
`y ↦ c y + X b`, `c > 0`. -/
def invFil (x : ι → ℕ → ℝ) (n₀ : ℕ) : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)) where
  seq k :=
    { MeasurableSet' := fun s => MeasurableSet[MeasurableSpace.comap (firstRows (n₀ + k))
          inferInstance] s ∧
        ∀ (c : ℝ), 0 < c → ∀ (b : ι → ℝ) (y : ℕ → ℝ), c • y + ∑ j, b j • x j ∈ s ↔ y ∈ s
      measurableSet_empty := ⟨@MeasurableSet.empty _
        (MeasurableSpace.comap (firstRows (n₀ + k)) inferInstance), fun _ _ _ _ => Iff.rfl⟩
      measurableSet_compl := fun s hs => ⟨@MeasurableSet.compl _ _
        (MeasurableSpace.comap (firstRows (n₀ + k)) inferInstance) hs.1,
        fun c hc b y => not_congr (hs.2 c hc b y)⟩
      measurableSet_iUnion := fun f hf => ⟨@MeasurableSet.iUnion _ _
          (MeasurableSpace.comap (firstRows (n₀ + k)) inferInstance) _ _
          fun i => (hf i).1,
        fun c hc b y => by simp only [mem_iUnion, (hf _).2 c hc b y]⟩ }
  mono' := by
    intro k l hkl s hs
    refine ⟨?_, hs.2⟩
    obtain ⟨B, hB, rfl⟩ := hs.1
    refine ⟨dropRows (Nat.add_le_add_left hkl n₀) ⁻¹' B, ?_, rfl⟩
    exact (LinearMap.continuous_of_finiteDimensional _).measurable hB
  le' := by
    intro k s hs
    obtain ⟨B, hB, rfl⟩ := hs.1
    exact measurable_firstRows _ hB

/-- An invariant event as a function of the residual. -/
lemma invFil_event {x : ι → ℕ → ℝ} {n₀ k : ℕ} {s : Set (ℕ → ℝ)}
    (hs : MeasurableSet[invFil x n₀ k] s) :
    ∃ h : (nuisSpace x (n₀ + k))ᗮ → ℝ≥0∞, Measurable h ∧
      (∀ c : ℝ, 0 < c → ∀ u, h (c • u) = h u) ∧
      ∀ y, s.indicator (fun _ => (1 : ℝ≥0∞)) y = h (resid x (n₀ + k) y) := by
  obtain ⟨⟨B, hB, rfl⟩, hinv⟩ := hs
  generalize n₀ + k = n at *
  -- a sequence with given first rows
  let ext : EuclideanSpace ℝ (Fin n) → ℕ → ℝ := fun v i => if hi : i < n then v ⟨i, hi⟩ else 0
  have hext : ∀ v, firstRows n (ext v) = v := by
    intro v
    ext i
    change (if hi : (i : ℕ) < n then v ⟨i, hi⟩ else 0) = v i
    simp
  have key : ∀ (c : ℝ), 0 < c → ∀ v, ∀ w ∈ nuisSpace x n, c • v + w ∈ B ↔ v ∈ B := by
    intro c hc v w hw
    obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hw
    have := hinv c hc b (ext v)
    simp only [mem_preimage, map_add, map_smul, map_sum, hext, hb] at this
    exact this
  refine ⟨fun u => B.indicator (fun _ => (1 : ℝ≥0∞)) (u : EuclideanSpace ℝ (Fin n)),
    (measurable_const.indicator hB).comp measurable_subtypeVal, fun c hc u => ?_, fun y => ?_⟩
  · have := key c hc u 0 (Submodule.zero_mem _)
    rw [add_zero] at this
    classical exact if_congr this rfl rfl
  · have hmem : firstRows n y - (resid x n y : EuclideanSpace ℝ (Fin n)) ∈ nuisSpace x n := by
      have h1 := Submodule.sub_starProjection_mem_orthogonal (K := (nuisSpace x n)ᗮ)
        (firstRows n y)
      rwa [Submodule.orthogonal_orthogonal, ← Submodule.coe_orthogonalProjectionOnto_apply] at h1
    have := key 1 one_pos (resid x n y : EuclideanSpace ℝ (Fin n)) _ hmem
    rw [one_smul, add_sub_cancel] at this
    classical exact if_congr this rfl rfl

/-! ### The Bayes factor is a likelihood ratio, hence a test martingale -/

lemma measurable_olsBF (φ : ℝ) (x : ι → ℕ → ℝ) (z : ℕ → ℝ) (n : ℕ) :
    Measurable (olsBF φ x z n) := by
  unfold olsBF
  exact (measurable_dirStat _ _ _).comp (measurable_resid x n)

/-- The statistic does not change under `y ↦ c y + X b`. -/
lemma olsBF_invariant (φ : ℝ) (x : ι → ℕ → ℝ) (z : ℕ → ℝ) (n : ℕ) {c : ℝ} (hc : 0 < c)
    (b : ι → ℝ) (y : ℕ → ℝ) : olsBF φ x z n (c • y + ∑ j, b j • x j) = olsBF φ x z n y := by
  rw [olsBF, resid_add, resid_nuis, add_zero, resid_smul, dirStat_smul _ _ _ hc, olsBF]

lemma olsBF_pos {φ : ℝ} (hφ : 0 < φ) {x : ι → ℕ → ℝ} {z : ℕ → ℝ} {n : ℕ} (hfr : FullRank x z n)
    (hn : Fintype.card ι + 1 < n) (y : ℕ → ℝ) : 0 < olsBF φ x z n y := by
  have hr := norm_pos_iff.2 hfr.resid_ne_zero
  have hν : (0 : ℝ) < (n : ℝ) - Fintype.card ι - 1 := by
    have : ((Fintype.card ι + 1 : ℕ) : ℝ) < n := by exact_mod_cast hn
    push_cast at this
    linarith
  exact bayesFactor_pos hφ (by positivity) hν _

/-- On every invariant event, the integral of the statistic under the null at `β = 0`, `σ = 1` is
the probability under the mixture alternative. -/
lemma setLIntegral_olsBF {φ : ℝ} (hφ : 0 < φ) {x : ι → ℕ → ℝ} {z : ℕ → ℝ} {n₀ : ℕ}
    (hfr : FullRank x z n₀) (hn : Fintype.card ι + 1 < n₀) (k : ℕ) {s : Set (ℕ → ℝ)}
    (hs : MeasurableSet[invFil x n₀ k] s) :
    ∫⁻ y in s, ENNReal.ofReal (olsBF φ x z (n₀ + k) y) ∂noiseLaw = altLaw φ z s := by
  have hs' : MeasurableSet s := (invFil x n₀).le k s hs
  obtain ⟨h, hh, hinv, hev⟩ := invFil_event hs
  have hfr' := hfr.mono (Nat.le_add_right n₀ k)
  have hν : (0 : ℝ) < ((n₀ + k : ℕ) : ℝ) - Fintype.card ι - 1 := by
    have : ((Fintype.card ι + 1 : ℕ) : ℝ) < ((n₀ + k : ℕ) : ℝ) := by
      exact_mod_cast hn.trans_le (Nat.le_add_right n₀ k)
    push_cast at this ⊢
    linarith
  have hmain := lintegral_mul_dirStat hφ hν hfr'.finrank hfr'.resid_ne_zero hh hinv
  have hl : ∫⁻ y in s, ENNReal.ofReal (olsBF φ x z (n₀ + k) y) ∂noiseLaw =
      ∫⁻ u, h u * ENNReal.ofReal (dirStat φ (((n₀ + k : ℕ) : ℝ) - Fintype.card ι - 1)
        (resid x (n₀ + k) z) u) ∂stdGaussian (nuisSpace x (n₀ + k))ᗮ := by
    rw [← noiseLaw_map_resid, lintegral_map (by fun_prop) (measurable_resid x _),
      ← lintegral_indicator hs']
    refine lintegral_congr fun y => ?_
    rw [← hev y]
    by_cases hy : y ∈ s <;> simp [hy, olsBF]
  have hr : altLaw φ z s = ∫⁻ δ, ∫⁻ u, h (δ • resid x (n₀ + k) z + u)
      ∂stdGaussian (nuisSpace x (n₀ + k))ᗮ ∂gaussianReal 0 (Real.toNNReal (1 / φ)) := by
    have hm : Measurable fun p : ℝ × (ℕ → ℝ) =>
        s.indicator (fun _ => (1 : ℝ≥0∞)) (p.1 • z + p.2) :=
      (measurable_const.indicator hs').comp (measurable_alt z)
    rw [← lintegral_indicator_one hs', altLaw]
    change ∫⁻ a, s.indicator (fun _ => (1 : ℝ≥0∞)) a ∂_ = _
    rw [lintegral_map (measurable_const.indicator hs') (measurable_alt z),
      lintegral_prod _ hm.aemeasurable]
    refine lintegral_congr fun δ => ?_
    rw [← noiseLaw_map_resid, lintegral_map (by fun_prop) (measurable_resid x _)]
    refine lintegral_congr fun ε => ?_
    rw [hev, resid_add, resid_smul]
  rw [hl, hr, hmain]

/-- `olsBF` is the likelihood ratio of the mixture alternative to the null at `β = 0`, `σ = 1`, on
the invariant filtration. -/
theorem isLRProcess_olsBF_std {φ : ℝ} (hφ : 0 < φ) {x : ι → ℕ → ℝ} {z : ℕ → ℝ} {n₀ : ℕ}
    (hfr : FullRank x z n₀) (hn : Fintype.card ι + 1 < n₀) :
    IsLRProcess (invFil x n₀) noiseLaw (altLaw φ z) fun k => olsBF φ x z (n₀ + k) := by
  have hpos : ∀ k y, 0 < olsBF φ x z (n₀ + k) y := fun k y =>
    olsBF_pos hφ (hfr.mono (Nat.le_add_right n₀ k)) (hn.trans_le (Nat.le_add_right n₀ k)) y
  refine ⟨fun k => ?_, fun k y => (hpos k y).le, fun k => ?_, fun k s hs => ?_⟩
  · suffices hm : Measurable[invFil x n₀ k] (olsBF φ x z (n₀ + k)) from hm.stronglyMeasurable
    intro B hB
    refine ⟨⟨(fun v => dirStat φ (((n₀ + k : ℕ) : ℝ) - Fintype.card ι - 1) (resid x (n₀ + k) z)
      ((nuisSpace x (n₀ + k))ᗮ.orthogonalProjectionOnto v)) ⁻¹' B, ?_, rfl⟩, ?_⟩
    · exact (((measurable_dirStat _ _ _).comp
        (ContinuousLinearMap.measurable _)) : Measurable _) hB
    · intro c hc b y
      simp only [mem_preimage, olsBF_invariant φ x z _ hc b y]
  · refine ⟨(measurable_olsBF φ x z _).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun y => (hpos k y).le),
      ← setLIntegral_univ, setLIntegral_olsBF hφ hfr hn k MeasurableSet.univ]
    exact measure_lt_top _ _
  · rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun y => (hpos k y).le)
      (measurable_olsBF φ x z _).aestronglyMeasurable, setLIntegral_olsBF hφ hfr hn k hs]
    rfl

/-- **Theorem 4.1, the likelihood-ratio form (`d = 1`).** Under every null distribution
`(β, δ = 0, σ)`, `olsBF` is the likelihood ratio of the mixture alternative on the invariant
filtration. -/
theorem isLRProcess_olsBF {φ : ℝ} (hφ : 0 < φ) {x : ι → ℕ → ℝ} {z : ℕ → ℝ} {n₀ : ℕ}
    (hfr : FullRank x z n₀) (hn : Fintype.card ι + 1 < n₀) (b : ι → ℝ) {σ : ℝ} (hσ : 0 < σ) :
    IsLRProcess (invFil x n₀) (lmLaw x z b 0 σ) (altLaw φ z) fun k => olsBF φ x z (n₀ + k) := by
  refine (isLRProcess_olsBF_std hφ hfr hn).of_agree fun k s hs => ?_
  rw [lmLaw, Measure.map_apply (measurable_lmOutcome x z b 0 σ) ((invFil x n₀).le k s hs)]
  congr 1
  ext y
  rw [mem_preimage, lmOutcome, zero_smul, add_zero, add_comm]
  exact hs.2 σ hσ b y

/-- **Theorem 4.1, the test martingale (`d = 1`).** Under every null distribution the Bayes factor
is a nonnegative martingale with mean one, and it crosses `1/α` with probability at most `α`. -/
theorem olsBF_testMartingale {φ : ℝ} (hφ : 0 < φ) {x : ι → ℕ → ℝ} {z : ℕ → ℝ} {n₀ : ℕ}
    (hfr : FullRank x z n₀) (hn : Fintype.card ι + 1 < n₀) (b : ι → ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Martingale (fun k => olsBF φ x z (n₀ + k)) (invFil x n₀) (lmLaw x z b 0 σ) ∧
      (∀ k, (lmLaw x z b 0 σ)[olsBF φ x z (n₀ + k)] = 1) ∧
      (∀ k y, 0 < olsBF φ x z (n₀ + k) y) ∧
      ∀ α, 0 < α →
        lmLaw x z b 0 σ {y | ∃ n, n₀ ≤ n ∧ 1 / α ≤ olsBF φ x z n y} ≤ ENNReal.ofReal α := by
  have h := isLRProcess_olsBF hφ hfr hn b hσ
  refine ⟨h.martingale, h.integral_eq_one, fun k y =>
    olsBF_pos hφ (hfr.mono (Nat.le_add_right n₀ k)) (hn.trans_le (Nat.le_add_right n₀ k)) y,
    fun α hα => (measure_mono ?_).trans (h.ville hα)⟩
  rintro y ⟨n, hle, hy⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  exact ⟨k, hy⟩

/-! ### Corollary 4.3: the confidence sequence -/

/-- Removing `δ z` from the outcomes gives the null model. -/
lemma lmLaw_shift (x : ι → ℕ → ℝ) (z : ℕ → ℝ) (b : ι → ℝ) (δ σ : ℝ) (s : Set (ℕ → ℝ))
    (hs : MeasurableSet s) :
    lmLaw x z b δ σ {y | y - δ • z ∈ s} = lmLaw x z b 0 σ s := by
  have hm : Measurable fun y : ℕ → ℝ => y - δ • z := measurable_id.sub_const _
  change lmLaw x z b δ σ ((fun y => y - δ • z) ⁻¹' s) = _
  rw [lmLaw, lmLaw, Measure.map_apply (measurable_lmOutcome x z b δ σ) (hm hs),
    Measure.map_apply (measurable_lmOutcome x z b 0 σ) hs]
  congr 1
  ext ε
  simp only [mem_preimage, lmOutcome]
  rw [zero_smul, add_zero, add_sub_right_comm, add_sub_cancel_right]

/-- **Corollary 4.3, coverage (`d = 1`).** The set of `d` whose shifted Bayes factor
`olsBF (y - d z)` has not exceeded `1/α` covers the true `δ` at every `n ≥ n₀` simultaneously
with probability at least `1 - α`, for every `(β, δ, σ)`. -/
theorem olsBF_cs_coverage {φ : ℝ} (hφ : 0 < φ) {x : ι → ℕ → ℝ} {z : ℕ → ℝ} {n₀ : ℕ}
    (hfr : FullRank x z n₀) (hn : Fintype.card ι + 1 < n₀) (b : ι → ℝ) (δ : ℝ) {σ : ℝ}
    (hσ : 0 < σ) {α : ℝ} (hα : 0 < α) :
    lmLaw x z b δ σ {y | ∃ n, n₀ ≤ n ∧ δ ∉ {d | olsBF φ x z n (y - d • z) ≤ 1 / α}} ≤
      ENNReal.ofReal α := by
  have hs : MeasurableSet {y : ℕ → ℝ | ∃ n, n₀ ≤ n ∧ 1 / α ≤ olsBF φ x z n y} := by
    have : {y : ℕ → ℝ | ∃ n, n₀ ≤ n ∧ 1 / α ≤ olsBF φ x z n y} =
        ⋃ n, ⋃ _ : n₀ ≤ n, {y | 1 / α ≤ olsBF φ x z n y} := by
      ext y
      simp
    rw [this]
    exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ =>
      measurableSet_le measurable_const (measurable_olsBF φ x z n)
  calc _ ≤ lmLaw x z b δ σ
        {y | y - δ • z ∈ {y : ℕ → ℝ | ∃ n, n₀ ≤ n ∧ 1 / α ≤ olsBF φ x z n y}} := by
        refine measure_mono ?_
        rintro y ⟨n, hle, hy⟩
        exact ⟨n, hle, (not_le.1 hy).le⟩
    _ = lmLaw x z b 0 σ {y : ℕ → ℝ | ∃ n, n₀ ≤ n ∧ 1 / α ≤ olsBF φ x z n y} :=
        lmLaw_shift x z b δ σ _ hs
    _ ≤ _ := (olsBF_testMartingale hφ hfr hn b hσ).2.2.2 α hα

/-! ### Corollary 4.4, corrected -/

/-- The column `Z a` of a combination of tested columns. -/
def comb {d : ℕ} (Z : Fin d → ℕ → ℝ) (a : Fin d → ℝ) : ℕ → ℝ := ∑ i, a i • Z i

/-- The nuisance design `[X, Z N]`, where the columns of `N` are the vectors `N l`. -/
def augDesign {κ : Type*} {d : ℕ} (x : ι → ℕ → ℝ) (Z : Fin d → ℕ → ℝ) (N : κ → Fin d → ℝ) :
    ι ⊕ κ → ℕ → ℝ :=
  Sum.elim x fun l => comb Z (N l)

/-- **Corollary 4.4, corrected (`k = 1`, any `d`).** Let the columns `N l` span the null space of
the contrast `e ≠ 0`. In the model `y = X b + Z δ + σ ε` with `e'δ = e₀`, shift the outcomes by
`(e₀/e'e) Z e` and apply eq. (9) to the column `Z e` with the nuisance design `[X, Z N]`. The
result is a nonnegative martingale with mean one under every `(b, δ, σ)` that satisfies the null,
with Ville's bound. -/
theorem contrast_testMartingale {κ : Type*} [Fintype κ] {d : ℕ} {φ : ℝ} (hφ : 0 < φ)
    {x : ι → ℕ → ℝ} {Z : Fin d → ℕ → ℝ} {e : Fin d → ℝ} (he : e ≠ 0) {N : κ → Fin d → ℝ}
    (hN : ∀ a : Fin d → ℝ, a ⬝ᵥ e = 0 → a ∈ Submodule.span ℝ (range N)) {n₀ : ℕ}
    (hfr : FullRank (augDesign x Z N) (comb Z e) n₀)
    (hn : Fintype.card (ι ⊕ κ) + 1 < n₀) (b : ι → ℝ) {δ : Fin d → ℝ} {e₀ : ℝ}
    (hδ : δ ⬝ᵥ e = e₀) {σ : ℝ} (hσ : 0 < σ) :
    let P := (lmLaw x (comb Z δ) b 1 σ).map fun y => y - (e₀ / (e ⬝ᵥ e)) • comb Z e
    Martingale (fun k => olsBF φ (augDesign x Z N) (comb Z e) (n₀ + k))
        (invFil (augDesign x Z N) n₀) P ∧
      (∀ k, P[olsBF φ (augDesign x Z N) (comb Z e) (n₀ + k)] = 1) ∧
      ∀ α, 0 < α →
        P {y | ∃ n, n₀ ≤ n ∧ 1 / α ≤ olsBF φ (augDesign x Z N) (comb Z e) n y} ≤
          ENNReal.ofReal α := by
  intro P
  have hee : e ⬝ᵥ e ≠ 0 := fun h => he (dotProduct_self_eq_zero.1 h)
  have hcomb : ∀ (a a' : Fin d → ℝ) (t : ℝ), comb Z (a - t • a') = comb Z a - t • comb Z a' := by
    intro a a' t
    simp only [comb, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_smul, Finset.sum_sub_distrib,
      Finset.smul_sum, smul_smul]
  have hmem : δ - (e₀ / (e ⬝ᵥ e)) • e ∈ Submodule.span ℝ (range N) := by
    refine hN _ ?_
    rw [sub_dotProduct, smul_dotProduct, hδ, smul_eq_mul, div_mul_cancel₀ _ hee, sub_self]
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hmem
  have hgz : ∑ l, g l • comb Z (N l) = comb Z δ - (e₀ / (e ⬝ᵥ e)) • comb Z e := by
    rw [← hcomb, ← hg]
    simp only [comb, Finset.smul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_smul, smul_smul]
    exact Finset.sum_comm
  have hP : P = lmLaw (augDesign x Z N) (comb Z e) (Sum.elim b g) 0 σ := by
    have hm : Measurable fun y : ℕ → ℝ => y - (e₀ / (e ⬝ᵥ e)) • comb Z e :=
      measurable_id.sub_const _
    simp only [P, lmLaw]
    rw [Measure.map_map hm (measurable_lmOutcome _ _ _ _ _)]
    congr 1
    funext ε
    simp only [Function.comp_apply, lmOutcome, Fintype.sum_sum_type, augDesign, Sum.elim_inl,
      Sum.elim_inr, hgz, one_smul, zero_smul, add_zero]
    abel
  rw [hP]
  have h := olsBF_testMartingale hφ hfr hn (Sum.elim b g) hσ
  exact ⟨h.1, h.2.1, h.2.2.2⟩

end LindonHamTingley
end ExperimentLib
