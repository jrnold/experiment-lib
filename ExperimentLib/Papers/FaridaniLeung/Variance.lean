/-
Faridani & Leung (arXiv 2609.08335 v1): the exact conditional variance of `θ̂*` (Lemma B.4, eq.
`s2e`) and the mean of the variance estimator (Theorem 4, finite form).

Conditional on the proto-sites, with the design of `Design.lean`:

* `E_wStar_mul_sub` (Lemma B.4): the exact covariance of two summands of `θ̂*`. On the
  diagonal it is `Nᵢ((1 − p)μ¹ᵢ + pμ⁰ᵢ)²/(p(1 − p)) + (Nᵢ − 1)τᵢ²`; within `r` it is `−τᵢτⱼ`;
  for `r < ‖Xᵢ − Xⱼ‖ ≤ 2r` it is `mᵢⱼ/(Nᵢ + Nⱼ − mᵢⱼ)·τᵢτⱼ`; beyond `2r` it is zero.
* `var_sum_zStar` (eq. `s2e`): `Var(∑ Zᵢ* | 𝒳ₙ)` equals
  `(p(1−p))⁻¹ ∑ Nᵢ((1−p)μ¹ᵢ + pμ⁰ᵢ)² + ∑_{i<j, d ≤ r}(τᵢ − τⱼ)² +
  ∑_{i≠j, r<d≤2r} mᵢⱼ/(Nᵢ + Nⱼ − mᵢⱼ)·τᵢτⱼ` (the `i < j` sum is written as half the sum over
  ordered pairs). The paper's formula is exact.
* `E_sigmaOracle` (Theorem 4, Steps 1 and 2 without the remainders): the variance estimator with
  the oracle summands `Wᵢ` centred at the oracle `τ̄` has `E σ̃² = Var(θ̂* | 𝒳ₙ) + B̃` exactly,
  with `B̃ = n⁻² ∑ᵢⱼ 1{‖Xᵢ − Xⱼ‖ ≤ 2r}(τᵢ − τ̄)(τⱼ − τ̄)`.
* `bTilde_eq` : `B̃ = ℬₙ + n⁻² ∑ᵢ (τᵢ − τ̄)²`, where `ℬₙ` (`bPaper`) is the paper's off-diagonal
  sum. `ℬₙ` and `B̃` can be negative (`Witness.bTilde_neg`), so the estimator is not conservative
  at finite `n`; the paper claims only asymptotic conservativeness.

See `docs/notes/faridani-leung-proof-check.md`.
-/
module

public import ExperimentLib.Papers.FaridaniLeung.Design
@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib.FaridaniLeung

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Type*} [PseudoMetricSpace E]
variable {X : ι → E} {r p : ℝ}

omit [DecidableEq ι] in
lemma sum_ite_dist_le (i : ι) (a : ℝ) :
    ∑ j, (if dist (X i) (X j) ≤ r then a else 0) = (nCount X r i : ℝ) * a := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  rfl

omit [DecidableEq ι] in
lemma mInd_mul_self (i : ι) (θ : Ranking ι) : mInd X r i θ * mInd X r i θ = mInd X r i θ := by
  unfold mInd FiniteDesign.ind
  split_ifs <;> norm_num

omit [DecidableEq ι] in
lemma mInd_mul_mInd (i j : ι) (θ : Ranking ι) :
    mInd X r i θ * mInd X r j θ
      = FiniteDesign.ind (fun θ => IsPotential X r θ i ∧ IsPotential X r θ j) θ := by
  unfold mInd FiniteDesign.ind
  by_cases hi : IsPotential X r θ i <;> by_cases hj : IsPotential X r θ j <;> simp [hi, hj]

/-- **Second moment of a summand.** For [`r ≥ 0`](hyp:hr) and [`0 < p < 1`](hyp:hp0,hp1),
[`E[wᵢ²] = Nᵢ(μ¹ᵢ²/p + μ⁰ᵢ²/(1 − p))`](goal). -/
lemma E_wStar_sq (hr : 0 ≤ r) (hp0 : 0 < p) (hp1 : p < 1) (μ1 μ0 : ι → ℝ) (i : ι) :
    (flDesign ι p hp0.le hp1.le).E (fun ω => wStar X r p μ1 μ0 i ω * wStar X r p μ1 μ0 i ω)
      = nCount X r i * (μ1 i ^ 2 / p + μ0 i ^ 2 / (1 - p)) := by
  have hpt : ∀ ω : Ranking ι × (ι → Bool), wStar X r p μ1 μ0 i ω * wStar X r p μ1 μ0 i ω
      = (mInd X r i ω.1 * (nCount X r i : ℝ) ^ 2) * (armW p (μ1 i) (μ0 i) (ω.2 i)) ^ 2 := by
    intro ω
    unfold wStar
    have hm : mInd X r i ω.1 ^ 2 = mInd X r i ω.1 := by rw [sq]; exact mInd_mul_self i ω.1
    calc _ = mInd X r i ω.1 ^ 2 * (nCount X r i : ℝ) ^ 2 * armW p (μ1 i) (μ0 i) (ω.2 i) ^ 2 := by
          ring
      _ = _ := by rw [hm]
  rw [FiniteDesign.E_congr _ hpt, E_flDesign_coin p hp0.le hp1.le
    (fun θ => mInd X r i θ * (nCount X r i : ℝ) ^ 2) (fun d => armW p (μ1 i) (μ0 i) d ^ 2) i,
    FiniteDesign.E_mul_const, E_mInd hr]
  have hN : (nCount X r i : ℝ) ≠ 0 := by exact_mod_cast (nCount_pos hr i).ne'
  have h1 : 1 - p ≠ 0 := by linarith
  have h0 : p ≠ 0 := hp0.ne'
  simp only [armW, ↓reduceIte, Bool.false_eq_true]
  field_simp

/-- **Cross moment.** For [`0 < p < 1`](hyp:hp0,hp1) and [distinct proto-sites](hyp:hij),
[`E[wᵢwⱼ] = P(i, j ∈ ℳ_r)·NᵢNⱼ·τᵢτⱼ`](goal). -/
lemma E_wStar_mul_of_ne (hp0 : 0 < p) (hp1 : p < 1) (μ1 μ0 : ι → ℝ) {i j : ι} (hij : i ≠ j) :
    (flDesign ι p hp0.le hp1.le).E (fun ω => wStar X r p μ1 μ0 i ω * wStar X r p μ1 μ0 j ω)
      = (rankDesign ι).Pr (fun θ => IsPotential X r θ i ∧ IsPotential X r θ j) *
          (nCount X r i * nCount X r j) * ((μ1 i - μ0 i) * (μ1 j - μ0 j)) := by
  have hpt : ∀ ω : Ranking ι × (ι → Bool), wStar X r p μ1 μ0 i ω * wStar X r p μ1 μ0 j ω
      = (mInd X r i ω.1 * mInd X r j ω.1 * ((nCount X r i : ℝ) * nCount X r j)) *
          (armW p (μ1 i) (μ0 i) (ω.2 i) * armW p (μ1 j) (μ0 j) (ω.2 j)) := by
    intro ω
    unfold wStar
    ring
  rw [FiniteDesign.E_congr _ hpt, E_flDesign_coin₂ p hp0.le hp1.le
    (fun θ => mInd X r i θ * mInd X r j θ * ((nCount X r i : ℝ) * nCount X r j))
    (armW p (μ1 i) (μ0 i)) (armW p (μ1 j) (μ0 j)) hij, FiniteDesign.E_mul_const]
  have h1 : 1 - p ≠ 0 := by linarith
  have h0 : p ≠ 0 := hp0.ne'
  have hind : (rankDesign ι).E (fun θ => mInd X r i θ * mInd X r j θ)
      = (rankDesign ι).Pr (fun θ => IsPotential X r θ i ∧ IsPotential X r θ j) := by
    unfold FiniteDesign.Pr
    exact FiniteDesign.E_congr _ (mInd_mul_mInd i j)
  rw [hind]
  simp only [armW, ↓reduceIte, Bool.false_eq_true]
  field_simp
  ring

/-- **Lemma `lovar`, pairwise.** For [`r ≥ 0`](hyp:hr) and [`0 < p < 1`](hyp:hp0,hp1),
[`Cov(wᵢ, wⱼ) = E[wᵢwⱼ] − τᵢτⱼ`](goal) is the sum of a diagonal term
`Nᵢ((1 − p)μ¹ᵢ + pμ⁰ᵢ)²/(p(1 − p)) + Nᵢτᵢ²`, minus `τᵢτⱼ` within `r` (the diagonal included),
plus `mᵢⱼ/(Nᵢ + Nⱼ − mᵢⱼ)·τᵢτⱼ` for `r < ‖Xᵢ − Xⱼ‖ ≤ 2r`. -/
theorem E_wStar_mul_sub (hr : 0 ≤ r) (hp0 : 0 < p) (hp1 : p < 1) (μ1 μ0 : ι → ℝ) (i j : ι) :
    (flDesign ι p hp0.le hp1.le).E (fun ω => wStar X r p μ1 μ0 i ω * wStar X r p μ1 μ0 j ω)
        - (μ1 i - μ0 i) * (μ1 j - μ0 j)
      = (if i = j then nCount X r i * ((1 - p) * μ1 i + p * μ0 i) ^ 2 / (p * (1 - p))
            + nCount X r i * (μ1 i - μ0 i) ^ 2 else 0)
        - (if dist (X i) (X j) ≤ r then (μ1 i - μ0 i) * (μ1 j - μ0 j) else 0)
        + (if r < dist (X i) (X j) ∧ dist (X i) (X j) ≤ 2 * r then
            (mCount X r i j : ℝ) / (nCount X r i + nCount X r j - mCount X r i j) *
              ((μ1 i - μ0 i) * (μ1 j - μ0 j)) else 0) := by
  have h1 : 1 - p ≠ 0 := by linarith
  have h0 : p ≠ 0 := hp0.ne'
  by_cases hij : i = j
  · subst hij
    rw [E_wStar_sq hr hp0 hp1]
    have hd : dist (X i) (X i) ≤ r := by simpa using hr
    have hnd : ¬ (r < dist (X i) (X i) ∧ dist (X i) (X i) ≤ 2 * r) := by
      rw [dist_self]; intro h; linarith [h.1]
    rw [if_pos rfl, if_pos hd, if_neg hnd]
    field_simp
    ring
  · rw [E_wStar_mul_of_ne hp0 hp1 μ1 μ0 hij, if_neg hij]
    by_cases hd : dist (X i) (X j) ≤ r
    · rw [Pr_isPotential_pair_of_le hij hd, if_pos hd, if_neg (by intro h; linarith [h.1])]
      ring
    · have hd' : r < dist (X i) (X j) := lt_of_not_ge hd
      have hS := mul_Pr_isPotential_pair hr hd'
      have hC := union_card_pos (X := X) hr i j
      rw [if_neg hd]
      set P := (rankDesign ι).Pr (fun θ => IsPotential X r θ i ∧ IsPotential X r θ j)
      have hE : P * ((nCount X r i : ℝ) * nCount X r j) * ((μ1 i - μ0 i) * (μ1 j - μ0 j))
          = ((nCount X r i : ℝ) + nCount X r j) / (nCount X r i + nCount X r j - mCount X r i j)
            * ((μ1 i - μ0 i) * (μ1 j - μ0 j)) := by
        rw [← hS]; ring
      rw [hE]
      by_cases hd2 : dist (X i) (X j) ≤ 2 * r
      · rw [if_pos ⟨hd', hd2⟩]
        field_simp
        ring
      · rw [if_neg (fun h => hd2 h.2), mCount_eq_zero (lt_of_not_ge hd2)]
        have hN : (0 : ℝ) < nCount X r i + nCount X r j := by
          have := nCount_pos (X := X) hr i; positivity
        simp only [Nat.cast_zero, sub_zero]
        rw [div_self hN.ne']
        ring

/-- The variance of `∑ wᵢ` is the sum of the pairwise covariances. -/
lemma var_sum_wStar_eq (hr : 0 ≤ r) (hp0 : 0 < p) (hp1 : p < 1) (μ1 μ0 : ι → ℝ) :
    (flDesign ι p hp0.le hp1.le).Var (fun ω => ∑ i, wStar X r p μ1 μ0 i ω)
      = ∑ i, ∑ j, ((flDesign ι p hp0.le hp1.le).E
          (fun ω => wStar X r p μ1 μ0 i ω * wStar X r p μ1 μ0 j ω)
            - (μ1 i - μ0 i) * (μ1 j - μ0 j)) := by
  rw [FiniteDesign.Var_eq]
  have hsq : ∀ ω : Ranking ι × (ι → Bool), (∑ i, wStar X r p μ1 μ0 i ω) ^ 2
      = ∑ i, ∑ j, wStar X r p μ1 μ0 i ω * wStar X r p μ1 μ0 j ω := by
    intro ω
    rw [sq, Finset.sum_mul_sum]
  rw [FiniteDesign.E_congr _ hsq, FiniteDesign.E_sum]
  simp only [FiniteDesign.E_sum]
  simp only [E_wStar p hr hp0 hp1]
  rw [sq, Finset.sum_mul_sum]
  simp only [← Finset.sum_sub_distrib]

omit [DecidableEq ι] in
/-- `∑_{i<j, d ≤ r}(τᵢ − τⱼ)² = ∑ᵢ Nᵢτᵢ² − ∑_{d ≤ r} τᵢτⱼ` (half the ordered-pair sum). -/
lemma half_sum_sq_eq (τ : ι → ℝ) :
    (1 / 2) * ∑ i, ∑ j, (if dist (X i) (X j) ≤ r then (τ i - τ j) ^ 2 else 0)
      = ∑ i, (nCount X r i : ℝ) * τ i ^ 2
          - ∑ i, ∑ j, (if dist (X i) (X j) ≤ r then τ i * τ j else 0) := by
  have hsplit : ∀ i j, (if dist (X i) (X j) ≤ r then (τ i - τ j) ^ 2 else 0)
      = (if dist (X i) (X j) ≤ r then τ i ^ 2 else 0)
      + (if dist (X j) (X i) ≤ r then τ j ^ 2 else 0)
        - 2 * (if dist (X i) (X j) ≤ r then τ i * τ j else 0) := by
    intro i j
    rw [dist_comm (X j) (X i)]
    split_ifs <;> ring
  simp only [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm (f := fun i j => if dist (X j) (X i) ≤ r then τ j ^ 2 else 0)]
  simp only [sum_ite_dist_le]
  ring

/-- **Eq. `s2e`** (Lemma `lovar`). For [`r ≥ 0`](hyp:hr) and [`0 < p < 1`](hyp:hp0,hp1), with
`Zᵢ* = wᵢ − τᵢ`, [`Var(∑ᵢ Zᵢ* | 𝒳ₙ)` equals
`(p(1 − p))⁻¹ ∑ᵢ Nᵢ((1 − p)μ¹ᵢ + pμ⁰ᵢ)² + ∑_{i<j, d ≤ r}(τᵢ − τⱼ)² +
∑_{i≠j, r<d≤2r} mᵢⱼ/(Nᵢ + Nⱼ − mᵢⱼ)·τᵢτⱼ`](goal), with `d = ‖Xᵢ − Xⱼ‖` and the `i < j` sum
written as half the sum over ordered pairs. -/
theorem var_sum_zStar (hr : 0 ≤ r) (hp0 : 0 < p) (hp1 : p < 1) (μ1 μ0 : ι → ℝ) :
    (flDesign ι p hp0.le hp1.le).Var
        (fun ω => ∑ i, (wStar X r p μ1 μ0 i ω - (μ1 i - μ0 i)))
      = 1 / (p * (1 - p)) * ∑ i, (nCount X r i : ℝ) * ((1 - p) * μ1 i + p * μ0 i) ^ 2
        + (1 / 2) * ∑ i, ∑ j,
            (if dist (X i) (X j) ≤ r then ((μ1 i - μ0 i) - (μ1 j - μ0 j)) ^ 2 else 0)
        + ∑ i, ∑ j, (if r < dist (X i) (X j) ∧ dist (X i) (X j) ≤ 2 * r then
            (mCount X r i j : ℝ) / (nCount X r i + nCount X r j - mCount X r i j) *
              ((μ1 i - μ0 i) * (μ1 j - μ0 j)) else 0) := by
  have hshift : (flDesign ι p hp0.le hp1.le).Var
      (fun ω => ∑ i, (wStar X r p μ1 μ0 i ω - (μ1 i - μ0 i)))
      = (flDesign ι p hp0.le hp1.le).Var (fun ω => ∑ i, wStar X r p μ1 μ0 i ω) := by
    unfold FiniteDesign.Var
    simp only [Finset.sum_sub_distrib]
    rw [FiniteDesign.E_sub, FiniteDesign.E_const]
    congr 1
    funext ω
    ring
  rw [hshift, var_sum_wStar_eq hr hp0 hp1]
  simp only [E_wStar_mul_sub hr hp0 hp1]
  rw [half_sum_sq_eq]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, Finset.mul_sum]
  have h1 : 1 - p ≠ 0 := by linarith
  have h0 : p ≠ 0 := hp0.ne'
  have : ∀ i, (nCount X r i : ℝ) * ((1 - p) * μ1 i + p * μ0 i) ^ 2 / (p * (1 - p))
      = 1 / (p * (1 - p)) * ((nCount X r i : ℝ) * ((1 - p) * μ1 i + p * μ0 i) ^ 2) := by
    intro i; ring
  simp only [this]
  ring

/-! ### The variance estimator -/

/-- The [kernel `1{‖Xᵢ − Xⱼ‖ ≤ 2r}`](goal) of the variance estimator, for [positions](hyp:X),
[the radius](hyp:r) and [two proto-sites](hyp:i,j). -/
noncomputable def kern (X : ι → E) (r : ℝ) (i j : ι) : ℝ :=
  if dist (X i) (X j) ≤ 2 * r then 1 else 0

/-- The [oracle mean effect `τ̄ = n⁻¹ ∑ (μ¹ᵢ − μ⁰ᵢ)`](goal) for [site means](hyp:μ1,μ0). -/
noncomputable def tauBar (μ1 μ0 : ι → ℝ) : ℝ := (1 / (Fintype.card ι : ℝ)) * ∑ i, (μ1 i - μ0 i)

/-- The [oracle variance estimator](goal) `n⁻² ∑ᵢⱼ 1{‖Xᵢ − Xⱼ‖ ≤ 2r}(wᵢ − τ̄)(wⱼ − τ̄)`: the paper's
`σ̂²` with the uncontaminated summands `wᵢ` (the `n` summands of `θ̂*`) and centred at the
oracle `τ̄ = E[θ̂* | 𝒳ₙ]` in place of `θ̂`, for [positions](hyp:X),
[the radius](hyp:r), [the treatment probability](hyp:p) and [site means](hyp:μ1,μ0). -/
noncomputable def sigmaOracle (X : ι → E) (r p : ℝ) (μ1 μ0 : ι → ℝ)
    (ω : Ranking ι × (ι → Bool)) : ℝ :=
  (1 / (Fintype.card ι : ℝ)) ^ 2 * ∑ i, ∑ j, kern X r i j *
    ((wStar X r p μ1 μ0 i ω - tauBar μ1 μ0) * (wStar X r p μ1 μ0 j ω - tauBar μ1 μ0))

/-- The [bias term `B̃ = n⁻² ∑ᵢⱼ 1{‖Xᵢ − Xⱼ‖ ≤ 2r}(τᵢ − τ̄)(τⱼ − τ̄)`](goal) for [positions](hyp:X),
[the radius](hyp:r) and [site means](hyp:μ1,μ0). It is the paper's `ℬₙ` plus the diagonal
`n⁻² ∑ (τᵢ − τ̄)²`. -/
noncomputable def bTilde (X : ι → E) (r : ℝ) (μ1 μ0 : ι → ℝ) : ℝ :=
  (1 / (Fintype.card ι : ℝ)) ^ 2 * ∑ i, ∑ j, kern X r i j *
    ((μ1 i - μ0 i - tauBar μ1 μ0) * (μ1 j - μ0 j - tauBar μ1 μ0))

/-- **Exact mean of the variance estimator** (Theorem 4, finite form). For [`r ≥ 0`](hyp:hr) and
[`0 < p < 1`](hyp:hp0,hp1), [`E σ̃² = Var(θ̂* | 𝒳ₙ) + B̃`](goal) exactly: the kernel keeps every
nonzero covariance, and the centring at `τ̄` adds the kernel-weighted products of `τᵢ − τ̄`. -/
theorem E_sigmaOracle (hr : 0 ≤ r) (hp0 : 0 < p) (hp1 : p < 1) (μ1 μ0 : ι → ℝ) :
    (flDesign ι p hp0.le hp1.le).E (sigmaOracle X r p μ1 μ0)
      = (flDesign ι p hp0.le hp1.le).Var (thetaStar X r p μ1 μ0) + bTilde X r μ1 μ0 := by
  have hpair : ∀ i j, (flDesign ι p hp0.le hp1.le).E (fun ω => kern X r i j *
      ((wStar X r p μ1 μ0 i ω - tauBar μ1 μ0) * (wStar X r p μ1 μ0 j ω - tauBar μ1 μ0)))
      = ((flDesign ι p hp0.le hp1.le).E
            (fun ω => wStar X r p μ1 μ0 i ω * wStar X r p μ1 μ0 j ω)
          - (μ1 i - μ0 i) * (μ1 j - μ0 j))
        + kern X r i j * ((μ1 i - μ0 i - tauBar μ1 μ0) * (μ1 j - μ0 j - tauBar μ1 μ0)) := by
    intro i j
    have hexp : ∀ ω : Ranking ι × (ι → Bool), kern X r i j *
        ((wStar X r p μ1 μ0 i ω - tauBar μ1 μ0) * (wStar X r p μ1 μ0 j ω - tauBar μ1 μ0))
        = kern X r i j * (wStar X r p μ1 μ0 i ω * wStar X r p μ1 μ0 j ω)
          + (-(kern X r i j * tauBar μ1 μ0)) * wStar X r p μ1 μ0 j ω
          + (-(kern X r i j * tauBar μ1 μ0)) * wStar X r p μ1 μ0 i ω
          + kern X r i j * tauBar μ1 μ0 ^ 2 := by
      intro ω; ring
    rw [FiniteDesign.E_congr _ hexp, FiniteDesign.E_add, FiniteDesign.E_add, FiniteDesign.E_add,
      FiniteDesign.E_const_mul, FiniteDesign.E_const_mul, FiniteDesign.E_const_mul,
      FiniteDesign.E_const, E_wStar p hr hp0 hp1, E_wStar p hr hp0 hp1]
    -- the kernel is one wherever the covariance is nonzero
    have hK : kern X r i j * ((flDesign ι p hp0.le hp1.le).E
            (fun ω => wStar X r p μ1 μ0 i ω * wStar X r p μ1 μ0 j ω)
          - (μ1 i - μ0 i) * (μ1 j - μ0 j))
        = (flDesign ι p hp0.le hp1.le).E
            (fun ω => wStar X r p μ1 μ0 i ω * wStar X r p μ1 μ0 j ω)
          - (μ1 i - μ0 i) * (μ1 j - μ0 j) := by
      unfold kern
      by_cases hd : dist (X i) (X j) ≤ 2 * r
      · rw [if_pos hd, one_mul]
      · rw [if_neg hd, zero_mul]
        have hij : i ≠ j := by
          rintro rfl; apply hd; rw [dist_self (X i)]; linarith
        have hG := E_wStar_mul_sub (X := X) hr hp0 hp1 μ1 μ0 i j
        rw [if_neg hij, if_neg (show ¬ dist (X i) (X j) ≤ r by intro h; linarith),
          if_neg (fun h => hd h.2)] at hG
        rw [hG]; ring
    linear_combination hK
  have hvar : (flDesign ι p hp0.le hp1.le).Var (thetaStar X r p μ1 μ0)
      = (1 / (Fintype.card ι : ℝ)) ^ 2 * ∑ i, ∑ j, ((flDesign ι p hp0.le hp1.le).E
            (fun ω => wStar X r p μ1 μ0 i ω * wStar X r p μ1 μ0 j ω)
          - (μ1 i - μ0 i) * (μ1 j - μ0 j)) := by
    unfold thetaStar
    rw [FiniteDesign.Var_const_mul, var_sum_wStar_eq hr hp0 hp1]
  unfold sigmaOracle bTilde
  rw [FiniteDesign.E_const_mul, FiniteDesign.E_sum]
  simp only [FiniteDesign.E_sum, hpair]
  rw [hvar]
  simp only [Finset.sum_add_distrib]
  ring

/-- [The paper's bias term `ℬₙ = n⁻² ∑ᵢ ∑_{j≠i} 1{‖Xᵢ − Xⱼ‖ ≤ 2r}(τᵢ − τ̄)(τⱼ − τ̄)`](goal) of
Theorem 4, for [positions](hyp:X), [the radius](hyp:r) and [site means](hyp:μ1,μ0). -/
noncomputable def bPaper (X : ι → E) (r : ℝ) (μ1 μ0 : ι → ℝ) : ℝ :=
  (1 / (Fintype.card ι : ℝ)) ^ 2 * ∑ i, ∑ j, (if j = i then 0 else kern X r i j *
    ((μ1 i - μ0 i - tauBar μ1 μ0) * (μ1 j - μ0 j - tauBar μ1 μ0)))

/-- **`B̃ = ℬₙ + diagonal`.** For [`r ≥ 0`](hyp:hr), [the oracle bias term is the paper's `ℬₙ`
plus `n⁻² ∑ᵢ (τᵢ − τ̄)²`](goal), the first term of `[II]` in the proof of Theorem 4. -/
theorem bTilde_eq (hr : 0 ≤ r) (μ1 μ0 : ι → ℝ) :
    bTilde X r μ1 μ0 = bPaper X r μ1 μ0
      + (1 / (Fintype.card ι : ℝ)) ^ 2 * ∑ i, (μ1 i - μ0 i - tauBar μ1 μ0) ^ 2 := by
  unfold bTilde bPaper
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hk : kern X r i i = 1 := by
    unfold kern; rw [if_pos (by rw [dist_self]; linarith)]
  rw [if_pos rfl, hk]
  have : ∑ x ∈ univ.erase i, (if x = i then (0 : ℝ) else kern X r i x *
      ((μ1 i - μ0 i - tauBar μ1 μ0) * (μ1 x - μ0 x - tauBar μ1 μ0)))
      = ∑ x ∈ univ.erase i, kern X r i x *
      ((μ1 i - μ0 i - tauBar μ1 μ0) * (μ1 x - μ0 x - tauBar μ1 μ0)) :=
    Finset.sum_congr rfl fun x hx => if_neg (Finset.ne_of_mem_erase hx)
  rw [this]
  ring

end ExperimentLib.FaridaniLeung
