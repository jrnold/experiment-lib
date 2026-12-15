/-
Kojevnikov, Marmer & Song (2021), arXiv:1903.01059v6, Appendix A.2: the finite-`n` normal
approximation bound behind their CLT (Lemmas A.2–A.3).
-/
module

public import ExperimentLib.Papers.KojevnikovMarmerSong.Covariance
public import ExperimentLib.Papers.KojevnikovMarmerSong.SteinBound
import Mathlib.Probability.Moments.Variance

/-!
# A Kolmogorov bound for ψ-dependent sums

Fix a finite ψ-dependent array `Y` on a network with distance `d`, with `E Yᵢ = 0`,
`E|Yᵢ|^p ≤ M` (`p > 4`) and `σ² = E(∑ Yᵢ)² > 0`. For a radius `m > 0` let `N(i; m)` be the
ball `{j : d i j ≤ m}` (`ball`). Then (`kolmogorov_le`)

`sup_t |P(S/σ ≤ t) − Φ(t)| ≤ 2 √B`, with
`B = √(2/π) (σ⁻² √S₄ + σ⁻² n² ρ₂(θ_m)) + σ⁻³ S₃ + n σ⁻¹ ρ₁(θ_m)`,

where `S₃ = ∑ᵢ ∑_{j,k ∈ N(i;m)} ρ₃(d(k, {i,j}))` and
`S₄ = ∑_{j ∈ N(i;m)} ∑_{l ∈ N(k;m)} ρ₄(d({i,j},{k,l}))` sum the covariance bounds of
`Covariance.lean` (`ρ_r(s) ≍ θ_s^{1 − r/p}`, and a moment bound at `s = 0`). This is the
four-term decomposition of KMS Lemma A.2, fed into a Wasserstein–Stein bound and the smoothing
inequality `d_K ≤ 2√W₁` instead of the paper's ramp-function argument (Lemma A.3); the bound
is weaker in rate (every term is under a square root) but suffices for the CLT.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal

namespace ExperimentLib
namespace KMS

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The ball `N(i; m) = {j : d i j ≤ m}`. -/
def ball [Fintype ι] (d : ι → ι → ℕ) (m : ℕ) (i : ι) : Finset ι :=
  univ.filter fun j ↦ d i j ≤ m

/-- The distance `d(k, {i, j}) = min (d i k) (d j k)`. -/
def dist3 (d : ι → ι → ℕ) (i j k : ι) : ℕ := min (d i k) (d j k)

/-- The set distance `d({i, j}, {k, l})`. -/
def dist4 (d : ι → ι → ℕ) (i j k l : ι) : ℕ := min (min (d i k) (d i l)) (min (d j k) (d j l))

/-- Covariance bound for `Yᵢ` against a `[−1,1]`-valued function of the far coordinates. -/
def rho1 (C M p n σ θ : ℝ) : ℝ :=
  (2 * C * n * (1 + 1 / σ) * max 1 θ + 2 * M) * (min θ 1) ^ (1 - 1 / p)

/-- Pair covariance bound. -/
def rho2 (C M p θ : ℝ) : ℝ := (4 * C * max 1 θ + (3 * M + M * (1 + M))) * (min θ 1) ^ (1 - 2 / p)

/-- Triple bound at set distance `s` (a moment bound at `s = 0`). -/
def rho3 (C M p : ℝ) (θ : ℕ → ℝ) (s : ℕ) : ℝ :=
  if s = 0 then 1 + 3 * M
  else (12 * C * max 1 (θ s) + (4 * M + 2 * M * (1 + M))) * (min (θ s) 1) ^ (1 - 3 / p)

/-- Quadruple bound at set distance `s` (a moment bound at `s = 0`). -/
def rho4 (C M p : ℝ) (θ : ℕ → ℝ) (s : ℕ) : ℝ :=
  if s = 0 then (1 + 4 * M) + (1 + 2 * M) * (1 + 2 * M)
  else (36 * C * max 1 (θ s) + (6 * M + 2 * M * (1 + 2 * M))) * (min (θ s) 1) ^ (1 - 4 / p)

lemma abs_pcov_le_crude {F G : Ω → ℝ} {a b c : ℝ}
    (h1 : ∫ ω, |F ω * G ω| ∂P ≤ a) (h2 : ∫ ω, |F ω| ∂P ≤ b) (h3 : ∫ ω, |G ω| ∂P ≤ c) :
    |pcov P F G| ≤ a + b * c := by
  unfold pcov
  refine (abs_sub _ _).trans (add_le_add (abs_integral_le_integral_abs.trans h1) ?_)
  rw [abs_mul]
  exact mul_le_mul (abs_integral_le_integral_abs.trans h2) (abs_integral_le_integral_abs.trans h3)
    (abs_nonneg _) ((integral_nonneg fun _ ↦ abs_nonneg _).trans h2)

/-- Variance of a finite sum as the double sum of covariances. -/
lemma variance_sum_eq [IsProbabilityMeasure P] {κ : Type*} (S : Finset κ) {F : κ → Ω → ℝ}
    (hF : ∀ q, MemLp (F q) 2 P) :
    variance (fun ω ↦ ∑ q ∈ S, F q ω) P = ∑ q ∈ S, ∑ q' ∈ S, pcov P (F q) (F q') := by
  have hS : MemLp (fun ω ↦ ∑ q ∈ S, F q ω) 2 P := memLp_sum_apply' S fun q _ ↦ hF q
  rw [variance_eq_sub hS]
  have hint : ∀ q q', Integrable (fun ω ↦ F q ω * F q' ω) P := fun q q' ↦
    (hF q).integrable_mul (hF q')
  have hsq : (fun ω ↦ ∑ q ∈ S, F q ω) ^ 2 = fun ω ↦ ∑ q ∈ S, ∑ q' ∈ S, F q ω * F q' ω := by
    ext ω; simp only [Pi.pow_apply, sq, Finset.sum_mul_sum]
  rw [hsq, integral_finsetSum S fun q _ ↦ integrable_sum_apply' S fun q' _ ↦ hint q q',
    integral_finsetSum S fun q _ ↦ ((hF q).integrable one_le_two), sq, Finset.sum_mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [integral_finsetSum S fun q' _ ↦ hint q q', ← Finset.sum_sub_distrib]
  rfl

variable [IsProbabilityMeasure P] [Fintype ι] [DecidableEq ι] {Y : ι → Ω → ℝ}
  {d : ι → ι → ℕ} {θ : ℕ → ℝ} {C p M : ℝ}

omit [Fintype ι] [DecidableEq ι] in
lemma MomentBound.memLp (hY : MomentBound P Y p M) {q : ℝ} (hq1 : 1 ≤ q)
    (hq : q ≤ p) (i : ι) : MemLp (Y i) (ENNReal.ofReal q) P := by
  have hq0 : 0 < q := by linarith
  rw [← integrable_norm_rpow_iff (hY.meas i).aestronglyMeasurable
    (by simpa using hq0) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hq0.le]
  refine ((integrable_const 1).add (hY.int i)).mono'
    ((hY.meas i).norm.pow_const _).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
  rcases le_total |Y i ω| 1 with h | h
  · have := rpow_le_one (abs_nonneg (Y i ω)) h hq0.le
    simp only [Pi.add_apply]; linarith [rpow_nonneg (abs_nonneg (Y i ω)) p]
  · have := rpow_le_rpow_of_exponent_le h hq
    simp only [Pi.add_apply]; linarith

omit [Fintype ι] [DecidableEq ι] in
lemma MomentBound.memLp_four (hY : MomentBound P Y p M) (hp : 4 ≤ p) (i : ι) :
    MemLp (Y i) 4 P := by
  simpa using hY.memLp (q := 4) (by norm_num) hp i

omit [Fintype ι] [DecidableEq ι] in
lemma MomentBound.memLp_two (hY : MomentBound P Y p M) (hp : 4 ≤ p) (i : ι) :
    MemLp (Y i) 2 P := (hY.memLp_four hp i).mono_exponent (by norm_num)

omit [Fintype ι] in
/-- The quadruple term: `|Cov(YᵢYⱼ, Y_kY_l)| ≤ ρ₄(d({i,j},{k,l}))`. -/
lemma abs_pcov_quad_le_rho4 (hY : MomentBound P Y p M) (hp : 4 < p)
    (hψ : IsPsiDependent P Y d θ C) (hC : 0 ≤ C) (hθ : ∀ s, 0 ≤ θ s) (i j k l : ι) :
    |pcov P (fun ω ↦ Y i ω * Y j ω) (fun ω ↦ Y k ω * Y l ω)| ≤ rho4 C M p θ (dist4 d i j k l) := by
  unfold rho4
  split_ifs with h0
  · have ⟨h4, h4b⟩ := hY.mom4 hp.le i j k l
    have ⟨h2a, h2ab⟩ := hY.mom2 (by linarith) i j
    have ⟨h2b, h2bb⟩ := hY.mom2 (by linarith) k l
    refine abs_pcov_le_crude (F := fun ω ↦ Y i ω * Y j ω) (G := fun ω ↦ Y k ω * Y l ω)
      ?_ ?_ ?_
    · refine le_trans (le_of_eq ?_) h4b; congr 1; ext ω; simp only [abs_mul]; ring
    · refine le_trans (le_of_eq ?_) h2ab; congr 1; ext ω; simp only [abs_mul]
    · refine le_trans (le_of_eq ?_) h2bb; congr 1; ext ω; simp only [abs_mul]
  · have hs : 0 < dist4 d i j k l := Nat.pos_of_ne_zero h0
    unfold dist4 at hs ⊢
    exact abs_pcov_quad_le hY hp hψ hC hs (hθ _)
      (by omega) (by omega) (by omega) (by omega)

omit [Fintype ι] in
/-- The triple term: `|E[|Yᵢ|YⱼY_k]| ≤ ρ₃(d(k,{i,j}))` for centered `Y_k`. -/
lemma abs_integral_triple_le_rho3 (hY : MomentBound P Y p M) (hp : 4 < p)
    (hψ : IsPsiDependent P Y d θ C) (hC : 0 ≤ C) (hθ : ∀ s, 0 ≤ θ s)
    (hmean : ∀ i, ∫ ω, Y i ω ∂P = 0) (i j k : ι) :
    |∫ ω, |Y i ω| * Y j ω * Y k ω ∂P| ≤ rho3 C M p θ (dist3 d i j k) := by
  unfold rho3
  split_ifs with h0
  · have ⟨h3, h3b⟩ := hY.mom3 (by linarith) i j k
    refine abs_integral_le_integral_abs.trans (le_trans (le_of_eq ?_) h3b)
    congr 1; ext ω; simp only [abs_mul, abs_abs]
  · have hs : 0 < dist3 d i j k := Nat.pos_of_ne_zero h0
    unfold dist3 at hs ⊢
    have h := abs_pcov_triple_le hY (by linarith) hψ hC hs (hθ _) (i := i) (j := j) (k := k)
      (by omega) (by omega)
    unfold pcov at h
    rw [hmean k, mul_zero, sub_zero] at h
    exact h

omit [DecidableEq ι] in
/-- The `A_{n,3}` term: `|E[Yᵢ g(∑_{j ∉ N(i;m)} Yⱼ/σ)]| ≤ ρ₁(θ_m)` for `|g| ≤ 1`, `Lip g ≤ 1`. -/
lemma abs_integral_far_le_rho1 (hY : MomentBound P Y p M) (hp : 4 < p)
    (hψ : IsPsiDependent P Y d θ C) (hC : 0 ≤ C) (hθ : ∀ s, 0 ≤ θ s)
    (hmean : ∀ i, ∫ ω, Y i ω ∂P = 0) {σ : ℝ} (hσ : 0 < σ) {m : ℕ} (hm : 0 < m) (i : ι)
    (g : ℝ → ℝ) (hg1 : ∀ x, |g x| ≤ 1) (hgL : LipschitzWith 1 g) :
    |∫ ω, Y i ω * g (∑ j ∈ univ.filter (fun j ↦ ¬ d i j ≤ m), Y j ω / σ) ∂P| ≤
      rho1 C M p (Fintype.card ι) σ (θ m) := by
  set B := univ.filter (fun j ↦ ¬ d i j ≤ m)
  have hB : ∀ j ∈ B, m ≤ d i j := fun j hj ↦ by
    simp only [B, mem_filter, mem_univ, true_and, not_le] at hj; omega
  have hLip : LipOn B (1 / σ) (fun x ↦ g (∑ j ∈ B, x j / σ)) := fun x y ↦ by
    have := hgL.dist_le_mul (∑ j ∈ B, x j / σ) (∑ j ∈ B, y j / σ)
    simp only [Real.dist_eq, NNReal.coe_one, one_mul] at this
    refine this.trans ?_
    rw [← Finset.sum_sub_distrib]
    simp_rw [← sub_div]
    rw [← Finset.sum_div, abs_div, abs_of_pos hσ, div_eq_mul_inv, one_div, mul_comm]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
  have h := abs_pcov_far_le hY (by linarith) hψ hC hm (hθ m) i B hB
    (fun x ↦ g (∑ j ∈ B, x j / σ)) (Lg := 1 / σ) (by positivity) (fun x ↦ hg1 _) hLip
  unfold pcov at h
  rw [hmean i, zero_mul, sub_zero] at h
  refine h.trans ?_
  unfold rho1
  have hBc : (B.card : ℝ) ≤ Fintype.card ι := by exact_mod_cast Finset.card_le_univ B
  have hM := hY.M_nonneg i
  gcongr
  exact rpow_nonneg (le_min (hθ m) zero_le_one) _

/-- The quadruple sum `S₄ = ∑ᵢ ∑_{j ∈ N(i;m)} ∑_k ∑_{l ∈ N(k;m)} ρ₄(d({i,j},{k,l}))`. -/
def sumQuad (C M p : ℝ) (θ : ℕ → ℝ) (d : ι → ι → ℕ) (m : ℕ) : ℝ :=
  ∑ i, ∑ j ∈ ball d m i, ∑ k, ∑ l ∈ ball d m k, rho4 C M p θ (dist4 d i j k l)

/-- The triple bound for `E[|Yᵢ| Yⱼ Y_k]`: the better of singling out `k` or `j`. -/
def rho3' (C M p : ℝ) (θ : ℕ → ℝ) (d : ι → ι → ℕ) (i j k : ι) : ℝ :=
  min (rho3 C M p θ (dist3 d i j k)) (rho3 C M p θ (dist3 d i k j))

/-- The triple sum `S₃ = ∑ᵢ ∑_{j, k ∈ N(i;m)} ρ₃'(i,j,k)`. -/
def sumTriple (C M p : ℝ) (θ : ℕ → ℝ) (d : ι → ι → ℕ) (m : ℕ) : ℝ :=
  ∑ i, ∑ j ∈ ball d m i, ∑ k ∈ ball d m i, rho3' C M p θ d i j k

/-- The bound `B` of `wasserstein_le` and `kolmogorov_le`. -/
def keyBound (C M p : ℝ) (θ : ℕ → ℝ) (d : ι → ι → ℕ) (m : ℕ) (σ : ℝ) : ℝ :=
  sqrt (2 / π) * (sqrt (sumQuad C M p θ d m) / σ ^ 2 +
      (Fintype.card ι : ℝ) ^ 2 * rho2 C M p (θ m) / σ ^ 2) +
    sumTriple C M p θ d m / σ ^ 3 + Fintype.card ι * (rho1 C M p (Fintype.card ι) σ (θ m) / σ)

omit [Fintype ι] in
lemma abs_integral_triple_le_rho3' (hY : MomentBound P Y p M) (hp : 4 < p)
    (hψ : IsPsiDependent P Y d θ C) (hC : 0 ≤ C) (hθ : ∀ s, 0 ≤ θ s)
    (hmean : ∀ i, ∫ ω, Y i ω ∂P = 0) (i j k : ι) :
    |∫ ω, |Y i ω| * Y j ω * Y k ω ∂P| ≤ rho3' C M p θ d i j k := by
  refine le_min (abs_integral_triple_le_rho3 hY hp hψ hC hθ hmean i j k) ?_
  have := abs_integral_triple_le_rho3 hY hp hψ hC hθ hmean i k j
  refine le_of_eq_of_le ?_ this
  congr 2; ext ω; ring

/-- **Finite-`n` Wasserstein bound for ψ-dependent sums** (KMS Lemma A.2, in `W₁` form). -/
theorem wasserstein_le (hY : MomentBound P Y p M) (hp : 4 < p)
    (hψ : IsPsiDependent P Y d θ C) (hC : 0 ≤ C) (hθ : ∀ s, 0 ≤ θ s)
    (hmean : ∀ i, ∫ ω, Y i ω ∂P = 0) {σ : ℝ} (hσ : 0 < σ)
    (hσ2 : ∫ ω, (∑ i, Y i ω) ^ 2 ∂P = σ ^ 2) {m : ℕ} (hm : 0 < m) :
    TauCeti.wassersteinEDist 1 (P.map (fun ω ↦ (∑ i, Y i ω) / σ)) (gaussianReal 0 1) ≤
      ENNReal.ofReal (keyBound C M p θ d m σ) := by
  set ξ : ι → Ω → ℝ := fun i ω ↦ σ⁻¹ * Y i ω with hξ
  have hfun : (fun ω ↦ (∑ i, Y i ω) / σ) = fun ω ↦ ∑ i, ξ i ω := by
    ext ω; simp only [ξ, ← Finset.mul_sum]; ring
  have hξm : ∀ i, Measurable (ξ i) := fun i ↦ (hY.meas i).const_mul _
  have hξ4 : ∀ i, MemLp (ξ i) 4 P := fun i ↦ (hY.memLp_four hp.le i).const_mul _
  have hη : ∀ i ω, localDepNeighborhoodSum (ball d m) ξ i ω = ∑ j ∈ ball d m i, σ⁻¹ * Y j ω :=
    fun i ω ↦ rfl
  have hR : ∀ i (g : ℝ → ℝ), (∀ x, |g x| ≤ 1) → LipschitzWith 1 g →
      |∫ ω, ξ i ω * g ((∑ j, ξ j ω) - localDepNeighborhoodSum (ball d m) ξ i ω) ∂P| ≤
        rho1 C M p (Fintype.card ι) σ (θ m) / σ := by
    intro i g hg1 hgL
    have hsplit : ∀ ω, (∑ j, ξ j ω) - localDepNeighborhoodSum (ball d m) ξ i ω =
        ∑ j ∈ univ.filter (fun j ↦ ¬ d i j ≤ m), Y j ω / σ := fun ω ↦ by
      rw [hη, ← Finset.sum_filter_add_sum_filter_not univ (fun j ↦ d i j ≤ m)]
      simp only [ξ, ball, div_eq_inv_mul]; ring
    simp_rw [hsplit]
    have := abs_integral_far_le_rho1 hY hp hψ hC hθ hmean hσ hm i g hg1 hgL
    have e : ∫ ω, ξ i ω * g (∑ j ∈ univ.filter (fun j ↦ ¬ d i j ≤ m), Y j ω / σ) ∂P =
        σ⁻¹ * ∫ ω, Y i ω * g (∑ j ∈ univ.filter (fun j ↦ ¬ d i j ≤ m), Y j ω / σ) ∂P := by
      rw [← integral_const_mul]; congr 1; ext ω; simp only [ξ]; ring
    rw [e, abs_mul, abs_of_pos (inv_pos.mpr hσ), inv_mul_eq_div]
    exact div_le_div_of_nonneg_right this hσ.le
  have hW := wasserstein_le_of_approxLocalDep (ball d m) hξm hξ4 _ hR
  rw [hfun]
  refine hW.trans (ENNReal.ofReal_le_ofReal ?_)
  have hint2 : ∀ i j, Integrable (fun ω ↦ Y i ω * Y j ω) P := fun i j ↦
    (hY.memLp_two hp.le i).integrable_mul (hY.memLp_two hp.le j)
  -- Variance term.
  let S : Finset (Σ _ : ι, ι) := univ.sigma (ball d m)
  let F : (Σ _ : ι, ι) → Ω → ℝ := fun x ω ↦ Y x.1 ω * Y x.2 ω
  have hF2 : ∀ x, MemLp (F x) 2 P := fun x ↦
    memLp_two_mul_of_memLp_four' (hY.memLp_four hp.le x.1) (hY.memLp_four hp.le x.2)
  have hZ : (fun ω ↦ ∑ i, ξ i ω * localDepNeighborhoodSum (ball d m) ξ i ω) =
      fun ω ↦ (σ ^ 2)⁻¹ * ∑ x ∈ S, F x ω := by
    ext ω
    simp only [S, F, Finset.sum_sigma, Finset.mul_sum, hη, ξ]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    field_simp
  have hvar : variance (fun ω ↦ ∑ i, ξ i ω * localDepNeighborhoodSum (ball d m) ξ i ω) P ≤
      ((σ ^ 2)⁻¹) ^ 2 * sumQuad C M p θ d m := by
    rw [hZ, variance_const_mul, variance_sum_eq S hF2]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ∑ x ∈ S, ∑ y ∈ S, pcov P (F x) (F y)
        ≤ ∑ x ∈ S, ∑ y ∈ S, rho4 C M p θ (dist4 d x.1 x.2 y.1 y.2) :=
          Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ (le_abs_self _).trans
            (abs_pcov_quad_le_rho4 hY hp hψ hC hθ x.1 x.2 y.1 y.2)
      _ = sumQuad C M p θ d m := by
          unfold sumQuad
          simp only [S]
          rw [Finset.sum_sigma]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_sigma]
  have hsqrt : sqrt (variance (fun ω ↦ ∑ i, ξ i ω * localDepNeighborhoodSum (ball d m) ξ i ω) P)
      ≤ sqrt (sumQuad C M p θ d m) / σ ^ 2 := by
    refine (sqrt_le_sqrt hvar).trans (le_of_eq ?_)
    rw [mul_comm, sqrt_mul' _ (by positivity), sqrt_sq (by positivity), div_eq_mul_inv]
  -- The `1 − ∑ E ξη` term.
  have hone : |1 - ∑ i, ∫ ω, ξ i ω * localDepNeighborhoodSum (ball d m) ξ i ω ∂P| ≤
      (Fintype.card ι : ℝ) ^ 2 * rho2 C M p (θ m) / σ ^ 2 := by
    have h1 : (1 : ℝ) = (σ ^ 2)⁻¹ * ∑ i, ∑ j, ∫ ω, Y i ω * Y j ω ∂P := by
      have : ∫ ω, (∑ i, Y i ω) ^ 2 ∂P = ∑ i, ∑ j, ∫ ω, Y i ω * Y j ω ∂P := by
        simp_rw [sq, Finset.sum_mul_sum]
        rw [integral_finsetSum _ fun i _ ↦ integrable_sum_apply' _ fun j _ ↦ hint2 i j]
        exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hint2 i j
      rw [← this, hσ2]; field_simp
    have h2 : ∀ i, ∫ ω, ξ i ω * localDepNeighborhoodSum (ball d m) ξ i ω ∂P =
        (σ ^ 2)⁻¹ * ∑ j ∈ ball d m i, ∫ ω, Y i ω * Y j ω ∂P := by
      intro i
      have e : (fun ω ↦ ξ i ω * localDepNeighborhoodSum (ball d m) ξ i ω) =
          fun ω ↦ (σ ^ 2)⁻¹ * ∑ j ∈ ball d m i, Y i ω * Y j ω := by
        ext ω; simp only [hη, ξ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_; field_simp
      rw [e, integral_const_mul, integral_finsetSum _ fun j _ ↦ hint2 i j]
    have h3 : 1 - ∑ i, ∫ ω, ξ i ω * localDepNeighborhoodSum (ball d m) ξ i ω ∂P =
        (σ ^ 2)⁻¹ * ∑ i, ∑ j ∈ univ.filter (fun j ↦ ¬ d i j ≤ m), ∫ ω, Y i ω * Y j ω ∂P := by
      simp_rw [h2]
      rw [h1, ← Finset.mul_sum, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_filter_add_sum_filter_not univ (fun j ↦ d i j ≤ m)]
      simp only [ball]; ring
    rw [h3, abs_mul, abs_of_pos (by positivity), div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |∑ j ∈ univ.filter (fun j ↦ ¬ d i j ≤ m), ∫ ω, Y i ω * Y j ω ∂P|
        ≤ ∑ i : ι, ∑ _j : ι, rho2 C M p (θ m) := by
          refine Finset.sum_le_sum fun i _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans ?_
          have hρ : 0 ≤ rho2 C M p (θ m) := by
            unfold rho2
            have := hY.M_nonneg i
            exact mul_nonneg (by positivity) (rpow_nonneg (le_min (hθ m) zero_le_one) _)
          refine (Finset.sum_le_sum fun j hj ↦ ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ ↦ hρ)
          simp only [mem_filter, mem_univ, true_and, not_le] at hj
          have h := abs_pcov_pair_le hY (by linarith) hψ hC hm (hθ m) (i := i) (j := j)
            (by omega)
          unfold pcov at h
          rwa [hmean i, zero_mul, sub_zero] at h
      _ = (Fintype.card ι : ℝ) ^ 2 * rho2 C M p (θ m) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  -- The triple term.
  have hthree : ∑ i, ∫ ω, |ξ i ω * localDepNeighborhoodSum (ball d m) ξ i ω ^ 2| ∂P ≤
      sumTriple C M p θ d m / σ ^ 3 := by
    rw [sumTriple, Finset.sum_div]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hint3 : ∀ j k, Integrable (fun ω ↦ |Y i ω| * Y j ω * Y k ω) P := fun j k ↦
      (hY.mom3 (by linarith) i j k).1.mono'
        (((hY.meas i).abs.mul (hY.meas j)).mul (hY.meas k)).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by simp)
    have e : (fun ω ↦ |ξ i ω * localDepNeighborhoodSum (ball d m) ξ i ω ^ 2|) =
        fun ω ↦ (σ ^ 3)⁻¹ * ∑ j ∈ ball d m i, ∑ k ∈ ball d m i, |Y i ω| * Y j ω * Y k ω := by
      ext ω
      rw [abs_mul, abs_of_nonneg (sq_nonneg (localDepNeighborhoodSum (ball d m) ξ i ω)), hη,
        ← Finset.mul_sum, sq, mul_mul_mul_comm, Finset.sum_mul_sum]
      simp only [ξ, abs_mul, abs_inv, abs_of_pos hσ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      field_simp
    rw [e, integral_const_mul, integral_finsetSum _ fun j _ ↦ integrable_sum_apply' _
      fun k _ ↦ hint3 j k, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [integral_finsetSum _ fun k _ ↦ hint3 j k]
    exact Finset.sum_le_sum fun k _ ↦ (le_abs_self _).trans
      (abs_integral_triple_le_rho3' hY hp hψ hC hθ hmean i j k)
  have hRsum : ∑ _i : ι, rho1 C M p (Fintype.card ι) σ (θ m) / σ =
      Fintype.card ι * (rho1 C M p (Fintype.card ι) σ (θ m) / σ) := by
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  unfold keyBound
  rw [hRsum]
  have hπ : 0 ≤ sqrt (2 / π) := sqrt_nonneg _
  have := mul_le_mul_of_nonneg_left (add_le_add hsqrt hone) hπ
  linarith

/-- **Finite-`n` Kolmogorov bound for ψ-dependent sums** (KMS Lemmas A.2–A.3, `d_K ≤ 2√W₁`). -/
theorem kolmogorov_le (hY : MomentBound P Y p M) (hp : 4 < p)
    (hψ : IsPsiDependent P Y d θ C) (hC : 0 ≤ C) (hθ : ∀ s, 0 ≤ θ s)
    (hmean : ∀ i, ∫ ω, Y i ω ∂P = 0) {σ : ℝ} (hσ : 0 < σ)
    (hσ2 : ∫ ω, (∑ i, Y i ω) ^ 2 ∂P = σ ^ 2) {m : ℕ} (hm : 0 < m) (t : ℝ) :
    |P.real {ω | (∑ i, Y i ω) / σ ≤ t} - cdf (gaussianReal 0 1) t| ≤
      2 * sqrt (keyBound C M p θ d m σ) := by
  have hW := wasserstein_le hY hp hψ hC hθ hmean hσ hσ2 hm
  have hfm : Measurable (fun ω ↦ (∑ i, Y i ω) / σ) :=
    (Finset.measurable_sum _ fun i _ ↦ hY.meas i).div_const σ
  have hne := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hW
  have h := abs_cdf_sub_gaussianReal_zero_one_le_two_mul_sqrt_wasserstein hne t
  rw [cdf_eq_real, map_measureReal_apply hfm measurableSet_Iic] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  rcases le_or_gt (keyBound C M p θ d m σ) 0 with hδ | hδ
  · have hw0 := nonpos_iff_eq_zero.mp (hW.trans_eq (ENNReal.ofReal_eq_zero.mpr hδ))
    rw [hw0, ENNReal.toReal_zero, sqrt_zero]; exact sqrt_nonneg _
  · exact sqrt_le_sqrt (ENNReal.toReal_le_of_le_ofReal hδ.le hW)

end KMS
end ExperimentLib
