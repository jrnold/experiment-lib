/-
Cortez, Eichhorn & Yu (arXiv:2205.14552v4), Appendix A: Lemma `lem:crazy_bound` with explicit
constants.

Write `q k n b = C(k, b)/C(n, b)`, the paper's bracket `[k/n]^b = ∏_{i<b} (k − i)/(n − i)`
(`q_eq_bracket`). It is the probability that a fixed `b`-set is treated under complete
randomization with `k` of `n` treated.

* `q_succ`: `q k n (b + 1) = q k n b · (k − b)/(n − b)`, the recursion behind both bounds.
* `crazy_bound_sum`, `crazy_bound`, `crazy_bound_O` (**Lemma `lem:crazy_bound`**): for
  `a + b ≤ k ≤ n`,
  `0 ≤ 1 − [(k − a)/(n − a)]^b/[k/n]^b ≤ Σ_{i<b} a/(k − i) ≤ ab/(k − b + 1)`,
  and `≤ 2ab/k` once `2b ≤ k + 2`. This is the paper's `O(ab/(pn))` with `k = pn` and
  constant 2. The proof is by induction on `b`; each new factor changes the ratio by at most
  `a/(k − b)`. It does not use the paper's binomial expansion, which needs `ab/(pn)` small.
* `scaled_crazy_bound` (the form the covariance needs): for `a ≤ k ≤ n` and `a + b ≤ n`,
  `0 ≤ [k/n]^b − [(k − a)/(n − a)]^b ≤ Σ_{i<b} a/(n − i) ≤ ab/(n − b + 1)`.
  This is the lemma multiplied by `[k/n]^b ≤ 1`, but proved directly, so it needs no
  `a + b ≤ k` and its denominator is `n`, not `k`.
-/
module

public import ExperimentLib.Papers.CortezEichhornYu.CRD

@[expose] public section

open scoped BigOperators
open Finset

namespace CortezEichhornYu

/-- The [complete-randomization inclusion probability](goal) `C(k, b)/C(n, b)` of [a `b`-set
with `k` of `n` units treated](hyp:k,n,b). -/
noncomputable def q (k n b : ℕ) : ℝ := (k.choose b : ℝ) / (n.choose b : ℝ)

/-- [`q k n b` is the paper's bracket `[k/n]^b = ∏_{i<b} (k − i)/(n − i)`](goal). -/
lemma q_eq_bracket (k n b : ℕ) : q k n b = desc k b / desc n b := choose_div_choose k n b

@[simp] lemma q_zero (k n : ℕ) : q k n 0 = 1 := by simp [q]

lemma q_nonneg (k n b : ℕ) : 0 ≤ q k n b := by unfold q; positivity

lemma q_le_one {k n : ℕ} (hkn : k ≤ n) (b : ℕ) : q k n b ≤ 1 :=
  div_le_one_of_le₀ (by exact_mod_cast Nat.choose_le_choose b hkn) (by positivity)

lemma q_eq_zero {k n b : ℕ} (h : k < b) : q k n b = 0 := by
  simp [q, Nat.choose_eq_zero_of_lt h]

lemma q_pos {k n b : ℕ} (hbk : b ≤ k) (hkn : k ≤ n) : 0 < q k n b :=
  div_pos (by exact_mod_cast Nat.choose_pos hbk) (by exact_mod_cast Nat.choose_pos (hbk.trans hkn))

/-- [`q k n (b + 1) = q k n b · (k − b)/(n − b)`](goal) for [`b < n`](hyp:hb). -/
lemma q_succ (k : ℕ) {n b : ℕ} (hb : b < n) :
    q k n (b + 1) = q k n b * (((k - b : ℕ) : ℝ) / ((n - b : ℕ) : ℝ)) := by
  have hk : ((k.choose (b + 1) : ℕ) : ℝ) * ((b : ℝ) + 1) = (k.choose b : ℝ)
    * ((k - b : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq k b
  have hn : ((n.choose (b + 1) : ℕ) : ℝ) * ((b : ℝ) + 1) = (n.choose b : ℝ)
    * ((n - b : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq n b
  have h1 : (n.choose b : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hb.le).ne'
  have h2 : ((n - b : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - b ≠ 0)
  have h3 : (n.choose (b + 1) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hb).ne'
  unfold q
  rw [div_mul_div_comm, div_eq_div_iff h3 (mul_ne_zero h1 h2)]
  have hb1 : (b : ℝ) + 1 ≠ 0 := by positivity
  apply mul_right_cancel₀ hb1
  calc (k.choose (b + 1) : ℝ) * ((n.choose b : ℝ) * ((n - b : ℕ) : ℝ)) * ((b : ℝ) + 1)
      = ((k.choose (b + 1) : ℕ) : ℝ) * ((b : ℝ) + 1) * ((n.choose b : ℝ) * ((n - b : ℕ) : ℝ)) := by
        ring
    _ = (k.choose b : ℝ) * ((k - b : ℕ) : ℝ) * (((n.choose (b + 1) : ℕ) : ℝ) * ((b : ℝ) + 1)) := by
        rw [hk, hn]
    _ = _ := by ring

/-- **Lemma `lem:crazy_bound`, sum form.** For [`a + b ≤ k ≤ n`](hyp:hab,hkn), [`[k/n]^b > 0`
and `0 ≤ 1 − [(k − a)/(n − a)]^b/[k/n]^b ≤ Σ_{i<b} a/(k − i)`](goal). -/
theorem crazy_bound_sum {k n a : ℕ} (hkn : k ≤ n) :
    ∀ b, a + b ≤ k → 0 < q k n b ∧ 0 ≤ 1 - q (k - a) (n - a) b / q k n b ∧
      1 - q (k - a) (n - a) b / q k n b ≤ ∑ i ∈ range b, (a : ℝ) / ((k : ℝ) - i) := by
  intro b
  induction b with
  | zero => intro _; simp
  | succ b ih =>
    intro hb
    obtain ⟨hu, ih0, ih1⟩ := ih (by omega)
    have hbn : b < n := by omega
    have hbna : b < n - a := by omega
    refine ⟨q_pos (by omega) hkn, ?_⟩
    rw [q_succ k hbn, q_succ (k - a) hbna, Finset.sum_range_succ, mul_div_mul_comm]
    set u := q k n b
    set v := q (k - a) (n - a) b
    have ek : ((k - b : ℕ) : ℝ) = (k : ℝ) - b := by rw [Nat.cast_sub (by omega)]
    have en : ((n - b : ℕ) : ℝ) = (n : ℝ) - b := by rw [Nat.cast_sub (by omega)]
    have eka : ((k - a - b : ℕ) : ℝ) = (k : ℝ) - a - b := by
      rw [show k - a - b = k - (a + b) by omega, Nat.cast_sub (by omega)]; push_cast; ring
    have ena : ((n - a - b : ℕ) : ℝ) = (n : ℝ) - a - b := by
      rw [show n - a - b = n - (a + b) by omega, Nat.cast_sub (by omega)]; push_cast; ring
    rw [ek, en, eka, ena]
    have hkb : (0 : ℝ) < (k : ℝ) - b := by
      have : ((b + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : b + 1 ≤ k)
      push_cast at this; linarith
    have hnab : (0 : ℝ) < (n : ℝ) - a - b := by
      have : ((a + b + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : a + b + 1 ≤ n)
      push_cast at this; linarith
    have hnb : (0 : ℝ) < (n : ℝ) - b := by
      have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
      linarith
    have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
    have hab' : (a : ℝ) + b + 1 ≤ k := by exact_mod_cast hb
    have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    set R := v / u
    set ρ := ((k : ℝ) - a - b) / ((n : ℝ) - a - b) / (((k : ℝ) - b) / ((n : ℝ) - b))
    have hρ : 1 - ρ = a * (n - k) / ((k - b) * (n - a - b)) := by
      simp only [ρ]
      field_simp
      ring
    have hρ0 : 0 ≤ 1 - ρ := by rw [hρ]; apply div_nonneg <;> nlinarith
    have hρ1 : 1 - ρ ≤ a / ((k : ℝ) - b) := by
      rw [hρ, div_le_div_iff₀ (by positivity) hkb]
      have : (n : ℝ) - k ≤ n - a - b := by linarith
      nlinarith [mul_le_mul_of_nonneg_left this ha, mul_pos hkb hkb]
    have hR0 : 0 ≤ R := div_nonneg (q_nonneg _ _ _) hu.le
    have hR1 : R ≤ 1 := by linarith
    have e : 1 - R * ρ = (1 - R) + R * (1 - ρ) := by ring
    rw [e]
    constructor
    · nlinarith [mul_nonneg hR0 hρ0]
    · nlinarith [mul_le_mul hR1 hρ1 hρ0 zero_le_one]

/-- **Lemma `lem:crazy_bound`, explicit constant.** For [`a + b ≤ k ≤ n`](hyp:hab,hkn),
[`|[(k − a)/(n − a)]^b/[k/n]^b − 1| ≤ ab/(k − b + 1)`](goal). -/
theorem crazy_bound {k n a b : ℕ} (hkn : k ≤ n) (hab : a + b ≤ k) :
    |q (k - a) (n - a) b / q k n b - 1| ≤ (a * b : ℝ) / ((k : ℝ) - b + 1) := by
  obtain ⟨_, h0, h1⟩ := crazy_bound_sum hkn b hab
  rw [abs_sub_comm, abs_of_nonneg h0]
  refine h1.trans ?_
  have hkb : (0 : ℝ) < (k : ℝ) - b + 1 := by
    have : (b : ℝ) ≤ k := by exact_mod_cast (by omega : b ≤ k)
    linarith
  calc ∑ i ∈ range b, (a : ℝ) / ((k : ℝ) - i) ≤ ∑ _i ∈ range b, (a : ℝ) / ((k : ℝ) - b + 1) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i + 1 ≤ b := Finset.mem_range.mp hi
        have : (i : ℝ) + 1 ≤ b := by exact_mod_cast hi'
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg a) hkb (by linarith)
    _ = (a * b : ℝ) / ((k : ℝ) - b + 1) := by
        rw [Finset.sum_const, card_range, nsmul_eq_mul]; ring

/-- **Lemma `lem:crazy_bound`, the paper's `O(ab/(pn))`.** For [`a + b ≤ k ≤ n`](hyp:hab,hkn)
with [`k > 0`](hyp:hk) and [`2b ≤ k + 2`](hyp:h2b),
[`|[(k − a)/(n − a)]^b/[k/n]^b − 1| ≤ 2ab/k`](goal). With `k = pn` this is `O(ab/(pn))` with
constant 2. -/
theorem crazy_bound_O {k n a b : ℕ} (hkn : k ≤ n) (hab : a + b ≤ k) (hk : 0 < k)
    (h2b : 2 * b ≤ k + 2) :
    |q (k - a) (n - a) b / q k n b - 1| ≤ 2 * (a * b : ℝ) / k := by
  refine (crazy_bound hkn hab).trans ?_
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h2b' : 2 * (b : ℝ) ≤ k + 2 := by exact_mod_cast h2b
  have hkb : (0 : ℝ) < (k : ℝ) - b + 1 := by
    have : (b : ℝ) ≤ k := by exact_mod_cast (by omega : b ≤ k)
    linarith
  rw [div_le_div_iff₀ hkb hk']
  have hab0 : (0 : ℝ) ≤ a * b := by positivity
  nlinarith

/-- **Lemma `lem:crazy_bound`, bracket form.** In the paper's notation, with `k = pn` and
[`a + b ≤ k ≤ n`](hyp:hab,hkn), [`|[(k − a)/(n − a)]^b/[k/n]^b − 1| ≤ ab/(k − b + 1)`](goal),
where `[x/y]^b = ∏_{i<b} (x − i)/(y − i)`. -/
theorem crazy_bound_bracket {k n a b : ℕ} (hkn : k ≤ n) (hab : a + b ≤ k) :
    |(desc ((k : ℝ) - a) b / desc ((n : ℝ) - a) b) / (desc k b / desc n b) - 1|
      ≤ (a * b : ℝ) / ((k : ℝ) - b + 1) := by
  have h := crazy_bound (a := a) (b := b) hkn hab
  rw [q_eq_bracket, q_eq_bracket, Nat.cast_sub (by omega : a ≤ k),
    Nat.cast_sub (by omega : a ≤ n)] at h
  exact h

/-- **Scaled Lemma `lem:crazy_bound`, sum form.** For [`a ≤ k ≤ n`](hyp:hak,hkn) and
[`a + b ≤ n`](hyp), [`0 ≤ [k/n]^b − [(k − a)/(n − a)]^b ≤ Σ_{i<b} a/(n − i)`](goal). -/
theorem scaled_crazy_bound_sum {k n a : ℕ} (hak : a ≤ k) (hkn : k ≤ n) :
    ∀ b, a + b ≤ n → 0 ≤ q k n b - q (k - a) (n - a) b ∧
      q k n b - q (k - a) (n - a) b ≤ ∑ i ∈ range b, (a : ℝ) / ((n : ℝ) - i) := by
  intro b
  induction b with
  | zero => intro _; simp
  | succ b ih =>
    intro hb
    obtain ⟨ih0, ih1⟩ := ih (by omega)
    have hbn : b < n := by omega
    have hbna : b < n - a := by omega
    rw [q_succ k hbn, q_succ (k - a) hbna, Finset.sum_range_succ]
    set u := q k n b
    set v := q (k - a) (n - a) b
    set x := ((k - b : ℕ) : ℝ) / ((n - b : ℕ) : ℝ) with hx
    set y := ((k - a - b : ℕ) : ℝ) / ((n - a - b : ℕ) : ℝ) with hy
    have hx0 : 0 ≤ x := by positivity
    have hx1 : x ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast (by omega : k - b ≤ n - b)) (by positivity)
    have hv0 : 0 ≤ v := q_nonneg _ _ _
    have hv1 : v ≤ 1 := q_le_one (by omega) _
    have hnb : (0 : ℝ) < (n : ℝ) - b := by
      have : (b : ℝ) < n := by exact_mod_cast hbn
      linarith
    have hterm0 : (0 : ℝ) ≤ a / ((n : ℝ) - b) := div_nonneg (Nat.cast_nonneg a) hnb.le
    by_cases hk : a + b ≤ k
    · have ek : ((k - b : ℕ) : ℝ) = (k : ℝ) - b := by rw [Nat.cast_sub (by omega)]
      have en : ((n - b : ℕ) : ℝ) = (n : ℝ) - b := by rw [Nat.cast_sub (by omega)]
      have eka : ((k - a - b : ℕ) : ℝ) = (k : ℝ) - a - b := by
        rw [show k - a - b = k - (a + b) by omega, Nat.cast_sub hk]; push_cast; ring
      have ena : ((n - a - b : ℕ) : ℝ) = (n : ℝ) - a - b := by
        rw [show n - a - b = n - (a + b) by omega, Nat.cast_sub (by omega)]; push_cast; ring
      have hnab : (0 : ℝ) < (n : ℝ) - a - b := by
        have : ((a + b + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hb
        push_cast at this; linarith
      have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
      have hk' : (a : ℝ) + b ≤ k := by exact_mod_cast hk
      have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
      have hxy : x - y = a * (n - k) / ((n - b) * (n - a - b)) := by
        rw [hx, hy, ek, en, eka, ena]
        field_simp
        ring
      have hxy0 : 0 ≤ x - y := by rw [hxy]; apply div_nonneg <;> nlinarith
      have hxy1 : x - y ≤ a / ((n : ℝ) - b) := by
        rw [hxy, div_le_div_iff₀ (by positivity) hnb]
        have : (n : ℝ) - k ≤ n - a - b := by linarith
        nlinarith [mul_le_mul_of_nonneg_left this ha, mul_pos hnb hnb]
      have e : u * x - v * y = (u - v) * x + v * (x - y) := by ring
      rw [e]
      constructor
      · nlinarith [mul_nonneg ih0 hx0, mul_nonneg hv0 hxy0]
      · nlinarith [mul_le_mul_of_nonneg_left hx1 ih0, mul_le_mul hv1 hxy1 hxy0 zero_le_one]
    · have hv : v = 0 := q_eq_zero (by omega)
      rw [hv] at ih0 ih1 ⊢
      simp only [zero_mul, sub_zero] at ih0 ih1 ⊢
      constructor
      · positivity
      · nlinarith [mul_le_mul_of_nonneg_left hx1 ih0]

/-- **Scaled Lemma `lem:crazy_bound`.** For [`a ≤ k ≤ n`](hyp:hak,hkn) and [`a + b ≤ n`](hyp:hab),
[`0 ≤ [k/n]^b − [(k − a)/(n − a)]^b ≤ ab/(n − b + 1)`](goal). -/
theorem scaled_crazy_bound {k n a b : ℕ} (hak : a ≤ k) (hkn : k ≤ n) (hab : a + b ≤ n) :
    0 ≤ q k n b - q (k - a) (n - a) b ∧
      q k n b - q (k - a) (n - a) b ≤ (a * b : ℝ) / ((n : ℝ) - b + 1) := by
  obtain ⟨h0, h1⟩ := scaled_crazy_bound_sum hak hkn b hab
  refine ⟨h0, h1.trans ?_⟩
  have hnb : (0 : ℝ) < (n : ℝ) - b + 1 := by
    have : (b : ℝ) ≤ n := by exact_mod_cast (by omega : b ≤ n)
    linarith
  calc ∑ i ∈ range b, (a : ℝ) / ((n : ℝ) - i) ≤ ∑ _i ∈ range b, (a : ℝ) / ((n : ℝ) - b + 1) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i + 1 ≤ b := Finset.mem_range.mp hi
        have : (i : ℝ) + 1 ≤ b := by exact_mod_cast hi'
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg a) hnb (by linarith)
    _ = (a * b : ℝ) / ((n : ℝ) - b + 1) := by
        rw [Finset.sum_const, card_range, nsmul_eq_mul]; ring

end CortezEichhornYu
