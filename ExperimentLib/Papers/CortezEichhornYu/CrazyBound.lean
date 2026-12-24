/-
Cortez, Eichhorn & Yu (arXiv:2205.14552v4), Appendix A: Lemma `lem:crazy_bound` with constant 1.

Write `q k n b = C(k, b)/C(n, b)`, the paper's bracket `[k/n]^b = ∏_{i<b} (k − i)/(n − i)`
(`q_eq_bracket`). It is the probability that a fixed `b`-set is treated under complete
randomization with `k` of `n` treated.

* `choose_le_choose_sub_add`: `C(k, b + 1) ≤ C(k − a, b + 1) + a C(k − 1, b)`. Among the
  `(b + 1)`-subsets of `k` points, those that meet a fixed `a`-set number at most
  `a C(k − 1, b)`. This union bound replaces the paper's binomial expansion.
* `q_sub_le`: `[(k − a)/(n − a)]^b ≤ [k/n]^b`, by induction on `b`.
* `crazy_bound` (**Lemma `lem:crazy_bound`**): for `a, b ≤ k ≤ n` and `a + b ≤ n`, with `k > 0`,
  `|[(k − a)/(n − a)]^b/[k/n]^b − 1| ≤ ab/k`. With `k = pn` this is the paper's `O(ab/(pn))`,
  with constant 1 and uniformly in `a` and `b`. `crazy_bound_bracket` is the same bound in the
  paper's bracket notation.
* `scaled_crazy_bound` (the form the covariance needs): for `a ≤ k ≤ n` and `a + b ≤ n`,
  `0 ≤ [k/n]^b − [(k − a)/(n − a)]^b ≤ ab/n`. The denominator is `n`, not `k`.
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

/-- **The union bound.** [`C(k, b + 1) ≤ C(k − a, b + 1) + a C(k − 1, b)`](goal): at most
`a C(k − 1, b)` of the `(b + 1)`-subsets of `k` points meet a given `a`-set. -/
lemma choose_le_choose_sub_add (k b : ℕ) :
    ∀ a, k.choose (b + 1) ≤ (k - a).choose (b + 1) + a * (k - 1).choose b := by
  intro a
  induction a with
  | zero => simp
  | succ a ih =>
    refine ih.trans ?_
    have hstep : (k - a).choose (b + 1) ≤ (k - (a + 1)).choose (b + 1) + (k - 1).choose b := by
      rcases Nat.eq_zero_or_pos (k - a) with h | h
      · rw [h]; simp
      · obtain ⟨m, hm⟩ : ∃ m, k - a = m + 1 := ⟨k - a - 1, by omega⟩
        rw [hm, show k - (a + 1) = m by omega, Nat.choose_succ_succ']
        have := Nat.choose_le_choose b (show m ≤ k - 1 by omega)
        omega
    calc (k - a).choose (b + 1) + a * (k - 1).choose b
        ≤ (k - (a + 1)).choose (b + 1) + (k - 1).choose b + a * (k - 1).choose b := by omega
      _ = _ := by ring

/-- [`k C(k − 1, b) = (b + 1) C(k, b + 1)`](goal) for [`k > 0`](hyp:hk), over the reals. -/
lemma cast_mul_choose_pred {k : ℕ} (hk : 0 < k) (b : ℕ) :
    (k : ℝ) * ((k - 1).choose b : ℝ) = ((b : ℝ) + 1) * (k.choose (b + 1) : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have h : (m + 1) * m.choose b = (m + 1).choose (b + 1) * (b + 1) :=
    Nat.add_one_mul_choose_eq m b
  rw [Nat.add_sub_cancel]
  have h' : ((m + 1 : ℕ) : ℝ) * (m.choose b : ℝ)
      = ((m + 1).choose (b + 1) : ℝ) * ((b : ℝ) + 1) := by
    exact_mod_cast h
  rw [h', mul_comm]

/-- [`[(k − a)/(n − a)]^b ≤ [k/n]^b`](goal) for [`a ≤ k ≤ n`](hyp:hak,hkn) and `a + b ≤ n`:
treating the units of one set makes a disjoint set less likely to be treated. -/
lemma q_sub_le {k n a : ℕ} (hak : a ≤ k) (hkn : k ≤ n) :
    ∀ b, a + b ≤ n → q (k - a) (n - a) b ≤ q k n b := by
  intro b
  induction b with
  | zero => intro _; simp
  | succ b ih =>
    intro hb
    rw [q_succ k (show b < n by omega), q_succ (k - a) (show b < n - a by omega)]
    refine mul_le_mul (ih (by omega)) ?_ (by positivity) (q_nonneg _ _ _)
    have hd1 : (0 : ℝ) < ((n - a - b : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - a - b)
    have hd2 : (0 : ℝ) < ((n - b : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - b)
    rw [div_le_div_iff₀ hd1 hd2]
    by_cases h : a + b ≤ k
    · obtain ⟨u, rfl⟩ : ∃ u, k = a + b + u := ⟨k - (a + b), by omega⟩
      obtain ⟨w, rfl⟩ : ∃ w, n = a + b + u + w := ⟨n - (a + b + u), by omega⟩
      rw [show a + b + u - a - b = u by omega, show a + b + u + w - b = a + u + w by omega,
        show a + b + u - b = a + u by omega, show a + b + u + w - a - b = u + w by omega]
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) a) (Nat.cast_nonneg (α := ℝ) w)]
    · rw [show k - a - b = 0 by omega]
      simp only [Nat.cast_zero, zero_mul]
      positivity

/-- **Lemma `lem:crazy_bound`, with constant 1.** For [`a ≤ k`, `b ≤ k ≤ n`](hyp:hak,hbk,hkn),
[`a + b ≤ n`](hyp:hab) and [`k > 0`](hyp:hk), [`|[(k − a)/(n − a)]^b/[k/n]^b − 1| ≤ ab/k`](goal).
With `k = pn` this is the paper's `O(ab/(pn))`, uniformly in `a` and `b`. -/
theorem crazy_bound {k n a b : ℕ} (hk : 0 < k) (hak : a ≤ k) (hbk : b ≤ k) (hkn : k ≤ n)
    (hab : a + b ≤ n) :
    |q (k - a) (n - a) b / q k n b - 1| ≤ (a * b : ℝ) / k := by
  have hq := q_pos hbk hkn
  have h0 : q (k - a) (n - a) b / q k n b ≤ 1 := (div_le_one hq).mpr (q_sub_le hak hkn b hab)
  rw [abs_sub_comm, abs_of_nonneg (by linarith)]
  rcases b with _ | b
  · simp
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hCk : (0 : ℝ) < k.choose (b + 1) := by exact_mod_cast Nat.choose_pos hbk
  have hCn : (0 : ℝ) < n.choose (b + 1) := by exact_mod_cast Nat.choose_pos (hbk.trans hkn)
  have hCnab : (0 : ℝ) < (n - a).choose (b + 1) := by
    exact_mod_cast Nat.choose_pos (show b + 1 ≤ n - a by omega)
  have hmono : ((n - a).choose (b + 1) : ℝ) ≤ n.choose (b + 1) := by
    exact_mod_cast Nat.choose_le_choose (b + 1) (Nat.sub_le n a)
  -- the ratio is at least `C(k − a, b)/C(k, b)`
  have h1 : ((k - a).choose (b + 1) : ℝ) / k.choose (b + 1)
      ≤ q (k - a) (n - a) (b + 1) / q k n (b + 1) := by
    unfold q
    rw [div_div_div_eq, div_le_div_iff₀ hCk (mul_pos hCnab hCk)]
    have hnn : (0 : ℝ) ≤ ((k - a).choose (b + 1) : ℝ) * k.choose (b + 1) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hmono hnn]
  have hU : (k.choose (b + 1) : ℝ) ≤ (k - a).choose (b + 1) + a * (k - 1).choose b := by
    exact_mod_cast choose_le_choose_sub_add k b a
  have hP := cast_mul_choose_pred hk b
  have h2 : 1 - ((k - a).choose (b + 1) : ℝ) / k.choose (b + 1)
      ≤ (a : ℝ) * ((b + 1 : ℕ) : ℝ) / k := by
    rw [one_sub_div hCk.ne', div_le_div_iff₀ hCk hk']
    push_cast
    have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    calc ((k.choose (b + 1) : ℝ) - (k - a).choose (b + 1)) * k
        ≤ (a * (k - 1).choose b) * k := by
          refine mul_le_mul_of_nonneg_right ?_ hk'.le
          linarith
      _ = a * (k * (k - 1).choose b) := by ring
      _ = a * ((b : ℝ) + 1) * k.choose (b + 1) := by rw [hP]; ring
  linarith

/-- **Lemma `lem:crazy_bound`, bracket form.** In the paper's notation, with `k = pn`,
[`a ≤ k`, `b ≤ k ≤ n`](hyp:hak,hbk,hkn), [`a + b ≤ n`](hyp:hab) and [`k > 0`](hyp:hk),
[`|[(k − a)/(n − a)]^b/[k/n]^b − 1| ≤ ab/k`](goal), where `[x/y]^b = ∏_{i<b} (x − i)/(y − i)`. -/
theorem crazy_bound_bracket {k n a b : ℕ} (hk : 0 < k) (hak : a ≤ k) (hbk : b ≤ k) (hkn : k ≤ n)
    (hab : a + b ≤ n) :
    |(desc ((k : ℝ) - a) b / desc ((n : ℝ) - a) b) / (desc k b / desc n b) - 1|
      ≤ (a * b : ℝ) / k := by
  have h := crazy_bound hk hak hbk hkn hab
  rw [q_eq_bracket, q_eq_bracket, Nat.cast_sub hak, Nat.cast_sub (hak.trans hkn)] at h
  exact h

/-- **Scaled Lemma `lem:crazy_bound`.** For [`a ≤ k ≤ n`](hyp:hak,hkn) and [`a + b ≤ n`](hyp:hab),
[`0 ≤ [k/n]^b − [(k − a)/(n − a)]^b ≤ ab/n`](goal). -/
theorem scaled_crazy_bound {k n a b : ℕ} (hak : a ≤ k) (hkn : k ≤ n) (hab : a + b ≤ n) :
    0 ≤ q k n b - q (k - a) (n - a) b ∧
      q k n b - q (k - a) (n - a) b ≤ (a * b : ℝ) / n := by
  refine ⟨sub_nonneg.mpr (q_sub_le hak hkn b hab), ?_⟩
  rcases b with _ | b
  · simp
  have hn : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hCn : (0 : ℝ) < n.choose (b + 1) := by
    exact_mod_cast Nat.choose_pos (show b + 1 ≤ n by omega)
  have hCnab : (0 : ℝ) < (n - a).choose (b + 1) := by
    exact_mod_cast Nat.choose_pos (show b + 1 ≤ n - a by omega)
  have hmono : ((n - a).choose (b + 1) : ℝ) ≤ n.choose (b + 1) := by
    exact_mod_cast Nat.choose_le_choose (b + 1) (Nat.sub_le n a)
  have h1 : ((k - a).choose (b + 1) : ℝ) / n.choose (b + 1) ≤ q (k - a) (n - a) (b + 1) :=
    div_le_div_of_nonneg_left (by positivity) hCnab hmono
  have hU : (k.choose (b + 1) : ℝ) ≤ (k - a).choose (b + 1) + a * (k - 1).choose b := by
    exact_mod_cast choose_le_choose_sub_add k b a
  have hkn1 : ((k - 1).choose b : ℝ) ≤ (n - 1).choose b := by
    exact_mod_cast Nat.choose_le_choose b (show k - 1 ≤ n - 1 by omega)
  have hP := cast_mul_choose_pred hn b
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have h2 : (k.choose (b + 1) : ℝ) / n.choose (b + 1)
      - ((k - a).choose (b + 1) : ℝ) / n.choose (b + 1) ≤ (a : ℝ) * ((b + 1 : ℕ) : ℝ) / n := by
    rw [← sub_div, div_le_div_iff₀ hCn hn']
    push_cast
    calc ((k.choose (b + 1) : ℝ) - (k - a).choose (b + 1)) * n
        ≤ (a * (n - 1).choose b) * n := by
          refine mul_le_mul_of_nonneg_right ?_ hn'.le
          linarith [mul_le_mul_of_nonneg_left hkn1 ha]
      _ = a * (n * (n - 1).choose b) := by ring
      _ = a * ((b : ℝ) + 1) * n.choose (b + 1) := by rw [hP]; ring
  have h3 : q k n (b + 1) = (k.choose (b + 1) : ℝ) / n.choose (b + 1) := rfl
  linarith

end CortezEichhornYu
